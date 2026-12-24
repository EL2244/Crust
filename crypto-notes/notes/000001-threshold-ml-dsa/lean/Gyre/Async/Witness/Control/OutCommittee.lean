import Gyre.Async.Witness.Control.OutBase
import Gyre.Async.Witness.Model.Chain

namespace Gyre.Async

namespace Wit

theorem keygen_oldCommittee : keygenCheck (Faults.only .endorseOldCommittee) (fun _ => true) = true := by decide +kernel

def moveFour : Sd := ⟨⟨0, .reshare, committee4, 6, 1, [some 3, some 4, some 5, none]⟩, blankOut.chain⟩

def moveFourPhases : List (St → List Ac) := lift 3 (
  rejoining moveFour blankOut committee1 [.committee committee1, .committee committee4, .task .reshare 6 (some blankOut) committee1 committee4] ++
  dealing (fun _ => moveFour) ++ giving (fun _ => moveFour) 3 ++
  deciding (fun _ => moveFour) .fix (fun σ => .fix moveFour (acksOf σ moveFour)) ++ opening (fun _ => moveFour) .coms ++
  opening (fun _ => moveFour) .rho ++ opening (fun _ => moveFour) .pub ++ showing (fun _ => moveFour) committee1)

def oldCommittee (τ : St) : Bool :=
  (madeOut τ moveFour).any fun o => outHeld τ o &&
    decide (o.body.committee ≠ o.sid.hd.target ∧ o.body.slots.length = o.body.committee.n)

theorem reshare_oldCommittee : afterKeygen (Faults.only .endorseOldCommittee) moveFourPhases oldCommittee = true := by decide +kernel

theorem heldShown_needs_target : ctx.Fails (Faults.only .endorseOldCommittee) ctx.HeldShown := by
  refine fails_of_stage good preFree (keygenStage keygen_oldCommittee) reshare_oldCommittee fun σ τ _ k hI hS => ?_
  simp only [oldCommittee, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨o, -, h1, h2, -⟩ := k
  exact h2 (hS o (had_graft_right hI (outHeld_sound h1))).2.1

end Wit

end Gyre.Async
