-- trureturing-ref: 8ff18b5bb20073454eec2875d51f97adc16e5973
import Target
import D5.S3.Zeros.NegativeIndexFibonacciStrictAmplitude

private theorem maneBackwardPolynomial_eq (k m : ℕ) :
    maneBackwardPolynomial k m =
      D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.a k m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [maneBackwardPolynomial, D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.a]
    by_cases hm : m = 0
    · simp only [if_pos hm]
    · by_cases hmk : k = 0 ∨ m < k
      · simp only [if_neg hm, if_pos hmk]
      · simp only [if_neg hm, if_neg hmk]
        refine congrArg₂ (fun a b : Polynomial ℤ => a - b) (ih (m - k) (by omega)) ?_
        refine Finset.sum_congr rfl ?_
        intro j _
        have hj := Fin.isLt j
        rw [ih (m - k + (j.val + 1)) (by omega)]

theorem wishpool_solution : wishpool_target_prop := by
  intro k q r n hk _ hr hrk hqr hq
  have hn : n = 1 - (q : ℤ) * (k : ℤ) - (r : ℤ) := by
    linarith only [hqr]
  unfold manePolynomial
  rw [maneBackwardPolynomial_eq, hn]
  change D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound.amplitude k
    (D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.F k
      (1 - (q : ℤ) * (k : ℤ) - (r : ℤ))) < (q : ℝ) / (r : ℝ)
  exact D5.S3.Zeros.NegativeIndexFibonacciStrictAmplitude.conjecture_8_8 hk hr hrk hq
