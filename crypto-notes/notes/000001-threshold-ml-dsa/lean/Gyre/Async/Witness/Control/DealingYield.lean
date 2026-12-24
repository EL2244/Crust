import Gyre.Async.Witness.Control.DealingTrue

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def committee6 : Committee ℕ := ⟨[0, 1, 2, 3, 4, 5], 2, 5⟩

def earlyGiveB (σ : St) : Bool :=
  σ.net.any (fun y => match y.x.2 with
    | .give s .. => decide (s = reshareTo committee6 σ)
    | _ => false) &&
  σ.procs.all fun x => x.mem.all fun z => match z with
    | .held (.deal s b D) => decide (s = reshareTo committee6 σ ∧ b = 1 → (ctx.shape Faults.none s 1 D).eta < s.d')
    | _ => true

theorem pointsTrue_needs_yield : ctx.Fails (Faults.only .yieldMore) (ctx.PointsTrue Faults.none) := by
  refine fails_of_run good preFree (ps := reshareDeals ctx committee6 0 [1, 2, 4] ++
    [fun σ => [.loc 0 (.out (.give (reshareTo committee6 σ) 2))]]) (t := earlyGiveB) (by decide +kernel) fun σ h hP => ?_
  rw [earlyGiveB, Bool.and_eq_true] at h
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.1 h.1
  split at h1
  · next s j v e =>
    obtain rfl := of_decide_eq_true h1
    refine (hP _).1 (Or.inr ⟨y, hy, j, v, e, fun ⟨_, _, pub, _, hp, _⟩ => ?_⟩)
    obtain ⟨x, hx, hD⟩ := Output.presc_held hp
    have h2 := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h.2 x hx) _ hD) ⟨rfl, rfl⟩
    have h3 := hp.2.2.2.2.2
    rw [Ctx.runsOn, Output.presc_shape hp] at h3
    exact absurd (of_decide_eq_true h3) (Nat.not_le.2 h2)
  · cases h1

end BoxD

end Gyre.Async
