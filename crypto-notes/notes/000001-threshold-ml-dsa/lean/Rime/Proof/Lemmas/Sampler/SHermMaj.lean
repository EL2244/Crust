import Rime.Proof.Lemmas.Sampler.SDefs

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S

noncomputable def aC (A l : ℝ) (n : ℕ) : ℝ := PowerSeries.coeff n (gS A * eS l)

noncomputable def alM (A l : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => alM A l n * (|l| + √(A * ((n : ℝ) + 1))) / ((n : ℝ) + 1)

noncomputable def beM (W X : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => beM W X n * (|X| + √(W * ((n : ℝ) + 1))) / W

end Rime.Lemmas.Sampler.S
