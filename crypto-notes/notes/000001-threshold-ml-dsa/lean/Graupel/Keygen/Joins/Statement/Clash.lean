import Graupel.Keygen.Joins.Statement.Resharing
/-! # Graupel with no dealer, across resharing: the calls of the solver that clash names

The solver plays the ideal key generation and all steps of signing and resharing. Its work, and the sampler that the adversary names, are
not counted. -/
namespace Graupel.Reshare.Joins
open Common Graupel.Keygen.Joins
/-- **For qH calls of oracles and M messages, the run of the solver makes at most qH + 8,960 M + 3 calls.** -/
def ClashCalls : Prop := ∀ (c : Count) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C Λ (α : Type) win (out : α → α)
  (B : Ideal.Adversary (later F C Λ c win out)) qH M, Ideal.Counted B qH M →
  Law.Calls (fun _ => true) (Ideal.play (L.t 0) (L.n 0) (bad C 0) _ call seeds B) (qH + 8960 * M + 3)
end Graupel.Reshare.Joins
