import Sylvanite.Spec.Lemmas.Math.Projection.Front
import Sylvanite.Proof.Math.Projection.Main
import Sylvanite.Proof.Math.Nizk.Prob
import Sylvanite.Spec.Nizk.Inst
import Sylvanite.Proof.Math.Sampler.Uniform
/-!
# The honest message of the projection round

The message of `Front.ofProj` is `R₀ s₀ + y₀` followed by `R₁ s₁ + y₁`.
-/

namespace Sylvanite.Nizk
open Sampler Math.Projection ENNReal Privacy

variable {q B lam m k : ℕ} [Fact q.Prime] {St : Type}

variable {J₀ c₀ J₁ c₁ B₀ B₁ : ℕ} (p₀ : Proj q St m k J₀ c₀) (p₁ : Proj q St m k J₁ c₁)

/-- The honest message: `R₀ s₀ + y₀` followed by `R₁ s₁ + y₁`. -/
theorem Front.ofProj_proj (st : St) (x : Raw B) (W : Fin m → Fin k → ZMod q) :
    (Front.ofProj p₀ p₁).proj st x W = Fin.addCases
      (fun r => ∑ j : Fin c₀, x.bin q c₀ 0 r j * p₀.s st W j + W (p₀.mask r).1 (p₀.mask r).2)
      (fun r => ∑ j : Fin c₁, x.bin q c₁ 1 r j * p₁.s st W j + W (p₁.mask r).1 (p₁.mask r).2) := by
  funext r
  induction r using Fin.addCases <;>
    simp only [Front.ofProj, Front.proj, Fin.addCases_left, Fin.addCases_right, Proj.row]

end Sylvanite.Nizk
