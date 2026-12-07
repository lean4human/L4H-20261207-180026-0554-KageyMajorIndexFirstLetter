-- trureturing-ref: 2a18e828bc7b15ae071a647b3d99409b5c09c921
import Target
import D5.S1.Words.Permutations.KageyMajorIndexFirstLetter

private theorem mean_pos {n k : ℕ} (hn : 0 < n) (hcount : KageyMaj.count n k ≠ 0) :
    0 < KageyMaj.mean n k := by
  have hcount_pos : 0 < KageyMaj.count n k := Nat.pos_of_ne_zero hcount
  have hnonempty :
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => KageyMaj.majorIndex π = k)).Nonempty :=
    Finset.card_pos.mp hcount_pos
  unfold KageyMaj.mean
  apply div_pos _ (by exact_mod_cast hcount_pos)
  apply Finset.sum_pos _ hnonempty
  intro π _
  rw [dite_eq_left hn]
  positivity

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  obtain ⟨P, Q, hP, hQ, hdegP, hdegQ, hmean⟩ :=
    D5.S1.Words.Permutations.KageyMajorIndexFirstLetter.result k hk
  refine ⟨P, Q, hP, hQ, hdegP, hdegQ, ?_⟩
  intro n hkn hcount
  have heq :
      KageyMaj.mean n k = P.eval (n : ℚ) / ((k + 1 : ℚ) * Q.eval (n : ℚ)) :=
    hmean n hkn hcount
  refine ⟨?_, heq⟩
  intro hzero
  have hpos := mean_pos (hk.trans_le hkn) hcount
  rw [heq, hzero, mul_zero, div_zero] at hpos
  exact (lt_irrefl 0) hpos
