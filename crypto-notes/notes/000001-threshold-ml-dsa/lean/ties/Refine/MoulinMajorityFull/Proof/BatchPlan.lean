import Refine.MoulinMajorityFull.Proof.StreamKept
import MoulinMajority.Proof.FlowStBasic
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup}

def batchShows (t : MoulinMajority.Task G) (i : Party G) : PreCommit G (Outputs Affine × List OpenedRelation × ℕ × Broadcast G) := do
  let P := t.plan
  let _ ← exchange { body := fun o => { deal := fun b => P.entry t i o b } }
  let a (n : ℕ) := cell false n
  let (r, _) ← exchange { echo := t.parties, body := fun o =>
    { sum := o.padded t i 3 P.signs fun n => P.eval t i o (a n) ^ 2, toCoordinator := P.roundingMessage t i o } }
  require ((∀ n < P.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ #r.audited = t.attempts ∧ r.audited ⊆ range (2 * t.attempts))
  let (out, seen, n) ← P.openings t i (P.program (fun n => (sqrtLow (r.sum n).1)⁻¹ • a n) (candidateOf t r)) (if · then P.firstKeptMask else P.signs)
    ((List.range P.signs).map fun n => (([(a n, a n)], 0), (r.sum n).1)) 4 fun o => if t.attempts = 0 then {} else P.audit t i o r
  pure (out, seen, n, r)

def keptOf (t : MoulinMajority.Task G) (out : Outputs Affine) (r : Broadcast G) : PrepResult G :=
  ⟨out.revealed, fun i o x k => (t.plan.eval t i o (out.shared x k), match x with
    | .tieMask => if t.attempts = 0 ∧ k < 1301 then (t.plan.points t i o true k).2 else 0
    | .nonce τ => if (out.revealed τ).isSome ∧ k < 2816 then (t.plan.points t i o true (2816 * candidateOf t r τ + k)).2 else 0
    | _ => 0)⟩

theorem party_eq (t : MoulinMajority.Task G) (i : Party G) (h : t.receivers = ∅) (hk : t.slots = 0) : t.plan.party t i =
    (do let _ ← exchange {}
        let (out, seen, n, r) ← batchShows t i
        t.plan.check t i seen n
        let _ ← exchange { echo := t.parties, step := .commit }
        pure (keptOf t out r)) := by
  simp only [Plan.party, h, hk, ne_eq, not_true_eq_false, if_false, if_true, Plan.engine, batchShows, keptOf, PartySteps.st_bind_assoc, st_pure_bind]
  rfl
end Refine.MoulinMajorityFull.Batch
