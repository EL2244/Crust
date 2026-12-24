import Rime.Proof.Lemmas.Sampler.SDefs

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S.Orth
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

noncomputable def Bk (w θ : ℝ) (n : ℕ) : ℝ := ∑' g : ℤ, gN w (θ + g) * psi w (θ + g) n

def PoissonK : Prop := ∀ (w θ : ℝ) (n : ℕ), 0 < w →
  Summable (fun g : ℤ => gN w (θ + g) * psi w (θ + g) n) ∧
  HasSum (fun ω : ℤ => (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) ^ n *
      ((Real.exp (-(2 * Real.pi ^ 2 * w * (ω : ℝ) ^ 2)) : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (θ : ℂ)))
    ((Bk w θ n : ℝ) : ℂ)

end Rime.Lemmas.Sampler.S.Orth
