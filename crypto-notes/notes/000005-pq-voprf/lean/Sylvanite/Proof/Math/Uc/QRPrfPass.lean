import Sylvanite.Proof.Math.Uc.QRunsDefs
import Sylvanite.Proof.Math.Uc.QMixPeel
import Sylvanite.Proof.Math.Quantum.O2hLaw
import Sylvanite.Proof.Math.Quantum.OmuExtIdeal
import Sylvanite.Spec.Math.Uc.QDevRenDefs
import Sylvanite.Proof.Math.Quantum.PrfGate
import Sylvanite.Proof.Math.Uc.QFreeIdeal
/-! A criterion for `Comp.Within` by a cost, and the outer query `to₂` of a typed query. -/
namespace Sylvanite
open Sylvanite.Comp hiding pure

open Classical in
theorem Comp.Within.of_cost {X K α : Type} {RX : X → Type} {t : Tariff X K} {s} {c : Comp X RX α}
    (h : c.Cost (fun x => if t.idle x ∨ (s ≠ none ∧ t.cls x = s) then 0 else 1) 0) : Within t s c := by
  induction c with
  | pure a => exact .pure _
  | sample p k ih => exact .sample _ _ fun b => ih b (h.of_sample b)
  | query q k ih =>
    obtain ⟨h0, hk⟩ := h.of_query
    exact .query _ _ (by by_contra e; simp [e] at h0) fun r => ih r ((hk r).mono (by omega))

namespace Final
open Quantum Suite Model Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

namespace QPrf
open Suite.QPrf

/-- The outer query for a typed one. -/
def to₂ : (C.seeding N).Q → Option (Q₂ C N)
  | .inl (.inl q) => some (.inl q)
  | .inl (.inr (.inl _)) => none
  | .inl (.inr (.inr q)) => some (.inr (.inl q))
  | .inr q => some (.inr (.inr q))

end QPrf

end Final
end Sylvanite
