import Gyre.Async.Witness.Model.Chain

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def pointsAgain (σ : St) : Bool := σ.procs.any fun x => decide (1 < x.mem.countP (Fact.usedIn signSid (.w 0)))

theorem not_planUse {σ τ : St} (hi : Idle σ.procs.length τ) (h : pointsAgain τ = true) :
    ¬ ctx.PlanUse Faults.none (graft σ τ) := by
  intro k
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  have h := of_decide_eq_true h
  obtain ⟨y, hy, -⟩ := List.countP_pos_iff.1 (Nat.lt_trans Nat.one_pos h)
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 (mem_graft hi hx hy)
  exact absurd (k.2 a a x x ha ha rfl signSid (.w 0) (by decide)).1 (Nat.not_le.2 h)

theorem again_keygen : keygenCheck (Faults.only .pointsTwice) (fun _ => true) = true := by
  decide +kernel

theorem again_reshare : reshareCheck (Faults.only .pointsTwice) (fun _ => true) = true := by
  decide +kernel

theorem again_sign : afterReshare (Faults.only .pointsTwice) (signStart ++ lift 6
    [fun _ => [ar 1 (.showPts signSid (.w 0))],
      fun _ => [ar 1 (.showPts signSid (.w 0)), .read 1 0 (.msg signSid 2 6), .loc 1 (.echo signSid (.msg 2)),
        .loc 1 (.send signSid 1 (.echo (.msg signSid 2 6)))]]) pointsAgain = true := by
  decide +kernel

theorem planUse_needs_once : ctx.Fails (Faults.only .pointsTwice) (ctx.PlanUse Faults.none) :=
  fails_of_stage good preFree (reshareStage again_keygen again_reshare) again_sign fun _ _ _ h hi => not_planUse hi h

end Fallback

end Gyre.Async
