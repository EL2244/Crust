import Gyre.Async.Witness.Control.BoxDNames
import Gyre.Async.Witness.Control.BoxDRepair

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def splitDeal (H : Header ℕ Z) : List (St → List Ac) :=
  opening4 [fourDeals fourSid H 0, fourDeals fourSid H 1] ++
  [fun σ => each fun a => sentBy fourSid 4 a (.stmt (allSays H σ)) :: testBy σ fourSid 1 a ([1, 2, 3, 4].erase (a + 1)),
    fun _ => [0, 1].flatMap fun a => [dl a (.ask fourSid 1 4),
      sentBy fourSid 4 a (.answer 1 [] (Ctx.leafAt fourSid H 3 (a + 1)).toList), dl a (.forward fourSid 1 4 3),
      dl a (.state fourSid 1)]] ++
  holding4 (allSays H)

def otherDeals (k a : ℕ) : Ac :=
  sentBy fourSid 4 a (.deal (ctxD.mkHeader fourSid 4 [] [1] (keys k) []) (Ctx.keyOf (keys k) (a + 1))
    (ctxD.mkItem fourSid 4 [] [1] (keys k) [] (a + 1)))

theorem oneFamily_needs_countedPoints : ctxD.Fails (Faults.only .ptsOwnHeader) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := splitDeal (fourHd fourSid) ++ [fun _ => [otherDeals 4 2, dl 2 (.good fourSid 4 (fourHd fourSid))]])
    (p := offPtsB ctxD fourSid 4 (fourHd fourSid) 2) (by decide +kernel) not_oneFamily

def followHd : Header ℕ Z := hdOn ctxD fourSid 4 [1] (keys 3) (bentItem 1) (ctxD.dealPt fourSid 4 [] [1] (keys 3) [])
  (fourHd fourSid).masked ((fourHd fourSid).shown.take 3)

def movedHd : Header ℕ Z := { followHd with shown := followHd.shown.modify 3 (·.modify 1 (· + 34)) }

theorem oneFamily_needs_countedRebuild : ctxD.Fails (Faults.only .rebuildOwnHeader) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := splitDeal followHd ++
      [fun _ => [sentBy fourSid 4 2 (.deal movedHd [0, 0] (zeroItem ctxD fourSid 4 movedHd 3)),
        dl 2 (.rebuild fourSid 1 4 [1, 2])]])
    (p := offPtsB ctxD fourSid 4 followHd 2) (by decide +kernel) not_oneFamily

theorem neverFails_needs_leafCount : ctxD.Fails (Faults.only .leavesFew) ctxD.NeverFails :=
  fails_from (ps := complains (·.take 1)) (p := failedB 1) (by decide +kernel) not_neverFails

theorem oneFamily_needs_distinctHelpers : ctxD.Fails (Faults.only .helpRepeat) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := badDeal ++ badRepair ++ relayOnPositions [1, 1])
    (p := offPtsB ctxD fourSid 4 badHd 2) (by decide +kernel) not_oneFamily

def helpSentB (σ : St) : Bool :=
  σ.net.any fun y => decide (y.x.1 = 3) && match y.x.2 with
    | .frame ⟨s, h, _, _, _, .help i b _ _⟩ => decide (s = fourSid ∧ h = 2 ∧ i = 1 ∧ b = 1)
    | _ => false

theorem dealingsHidden_needs_failedTest : ctxD.Fails (Faults.only .helpUntested) (ctxD.DealingsHidden Faults.none) := by
  refine fails_from (ps := badDeal ++ [fun _ => [dl 1 (.help fourSid 1 1)]]) (p := helpSentB) (by decide +kernel) fun σ h hD => ?_
  obtain ⟨⟨pid, p, q, m⟩, hy, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  split at h
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := of_decide_eq_true h
    exact (hD fourSid 1 1 2 (by decide) (by decide) (by decide)).2
      (Ctx.Knows.helpShown (c := ctxD) (F := Faults.none) ⟨_, hy, rfl⟩ rfl rfl)
  · cases h

end BoxD

end Gyre.Async
