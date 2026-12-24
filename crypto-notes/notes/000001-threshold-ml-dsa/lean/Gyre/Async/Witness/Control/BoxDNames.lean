import Gyre.Async.Witness.Control.BoxD

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

theorem pass_complains : playK ctxD (Faults.only .complainOnPass) (lagStart ++ lagAsk ++ lagRebuild) State.init
    (fun σ => noLuckIn ctxD σ && (someB σ (complaintOn 1) && (partShownB σ 3 fourSid 1 3 1 &&
      partShownB σ 3 fourSid 1 3 2))) = true := by
  decide +kernel

theorem neverFails_needs_failedRebuild : ctxD.Fails (Faults.only .complainOnPass) ctxD.NeverFails :=
  fails_from pass_complains fun σ h hN => by
    obtain ⟨l, lvs, hm⟩ := complaintOn_sound (Bool.and_eq_true_iff.1 h).1
    exact absurd (hN.2 _ _ _ _ (Or.inl ⟨lvs, hm⟩)) (by decide)

theorem dealingsHidden_needs_failedRebuild :
    ctxD.Fails (Faults.only .complainOnPass) (ctxD.DealingsHidden Faults.none) :=
  fails_from pass_complains fun σ h =>
    have h2 := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2
    not_hidden (by decide) (partShown_sound rfl h2.1) (partShown_sound rfl h2.2)

def complains (g : List (Leaf ℕ Z) → List (Leaf ℕ Z)) : List (St → List Ac) :=
  badDeal ++ [fun σ => [sentBy fourSid 4 1 (.complaint 1 1 (g (Ctx.rootOf (hdOf σ fourSid 1 0) 4))), dl 1 (.confirm fourSid 1 1 4)]]

theorem neverFails_needs_failedTest : ctxD.Fails (Faults.only .helpUntested) ctxD.NeverFails :=
  fails_from (ps := badDeal ++ [fun _ => [dl 1 (.help fourSid 1 1)]]) (p := fun σ => someB σ (helpOn 1))
    (by decide +kernel) fun σ h hN => by
    obtain ⟨l, k, lf, hm⟩ := helpOn_sound h
    exact absurd (hN.2 _ _ _ _ (Or.inr (Or.inl ⟨k, lf, hm⟩))) (by decide)

theorem neverFails_needs_path : ctxD.Fails (Faults.only .leafAnyPath) ctxD.NeverFails :=
  fails_from (ps := complains fun r => (r.take 2).modify 0 fun lf => { lf with part := lf.part + 1 })
    (p := failedB 1) (by decide +kernel) not_neverFails

theorem neverFails_needs_places : ctxD.Fails (Faults.only .leavesRepeat) ctxD.NeverFails :=
  fails_from (ps := complains fun r => r.take 1 ++ r.take 1) (p := failedB 1) (by decide +kernel) not_neverFails

def rebuildOn (hs : List ℕ) : List (St → List Ac) :=
  lagStart ++ lagAsk ++ holding4 (calmSays true) ++ [fun _ => [dl 2 (.rebuild fourSid 1 1 hs)]]

theorem neverFails_needs_rebuildCount : ctxD.Fails (Faults.only .leavesFew) ctxD.NeverFails :=
  fails_from (ps := rebuildOn [1]) (p := failedB 1) (by decide +kernel) not_neverFails

theorem neverFails_needs_rebuildPlaces : ctxD.Fails (Faults.only .leavesRepeat) ctxD.NeverFails :=
  fails_from (ps := rebuildOn [1, 1]) (p := failedB 1) (by decide +kernel) not_neverFails

end BoxD

end Gyre.Async
