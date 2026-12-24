import Sylvanite.Spec.Math.Uc.QMixPassCopy
import Sylvanite.Proof.Math.Uc.QMixPass
import Sylvanite.Proof.Math.Quantum.PrfTrans
/-!
The typed reading of the outer function, and evaluating a lifted program through the second copy of the keyed hashes
`ask₂` as evaluating it under that reading.
-/
namespace Sylvanite.Final
open Quantum Sylvanite.Comp Bridge
variable {Bq A Qt Q' : Type} {Rt : Qt → Type} {R' : Q' → Type} {M : Reg Bq} {Leak α : Type}
  {N : Reg (Q' ⊕ Triple)}

variable [DecidableEq Qt] [DecidableEq Bq] {β : Bridge Bq A Qt Rt} {X : QSim (RB Bq A) R' M Leak}
  {pass rd a c} (h : X.Passes β pass rd a c)

namespace QPrf
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes) {QR : Type} (RR : QR → Type)

/-- The typed reading of the outer function. -/
noncomputable def reading (H : ∀ q, R₂ C N q) : ∀ q, (C.seeding N).R q
  | .inl (.inl q) => H (.inl q)
  | .inl (.inr (.inl q)) => Classical.arbitrary ((C.suite N).cl.R q)
  | .inl (.inr (.inr q)) => H (.inr (.inl q))
  | .inr q => H (.inr (.inr q))

theorem eval_ask₂ (H) (c : Comp (C.seeding N).Q (C.seeding N).R α) :
    ((liftR c : Comp (TQ C N) (TR C N) α).subst (ask₂ C N)).eval H = c.eval (reading C N H) := by
  rw [liftR, subst_subst]
  exact eval_subst_of _ _ _ (by rintro ((q | q | q) | q) <;> rfl) c

end QPrf
end Sylvanite.Final
