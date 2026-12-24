import Gyre.Async.Witness.Control.BoxD

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def bentItem (k l : ℕ) : List Z :=
  (ctxD.mkItem fourSid 4 [] [1] (keys 3) [] l).modify k fun v => if l = 3 then v + 1 else v

def allTest (H : Header ℕ Z) (k : ℕ) : List (St → List Ac) :=
  opening4 ([0, 1, 2].map fun a => sentBy fourSid 4 a (.deal H (Ctx.keyOf (keys 3) (a + 1)) (bentItem k (a + 1)))) ++
  [fun σ => each fun a => testBy σ fourSid 1 a ([1, 2, 3, 4].erase (a + 1))] ++ (holding4 (allSays H)).take 1

def evenItem (l : ℕ) : List Z := (bentItem 1 l).modify 3 fun v => if l = 3 then v - 1 else v

theorem oneFamily_needs_root : ctxD.Fails (Faults.only .goodAnyRoot) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := opening4 ([0, 1, 2].map fun a => sentBy fourSid 4 a
      (.deal (fourHd fourSid) (Ctx.keyOf (keys 3) (a + 1)) (evenItem (a + 1)))) ++
    [fun σ => each fun a => testBy σ fourSid 1 a ([1, 2, 3, 4].erase (a + 1))] ++
      (holding4 (allSays (fourHd fourSid))).take 1)
    (p := offPtsB ctxD fourSid 4 (fourHd fourSid) 2) (by decide +kernel) not_oneFamily

def bentHd : Header ℕ Z :=
  { fourHd fourSid with
    roots := (fourHd fourSid).roots.set 2 (ctxD.mkRoot fourSid 4 [] [1] 3 (Ctx.keyOf (keys 3) 3) (bentItem 1 3)) }

theorem oneFamily_needs_total : ctxD.Fails (Faults.only .goodAnyTotal) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := allTest bentHd 1) (p := offPtsB ctxD fourSid 4 bentHd 2) (by decide +kernel) not_oneFamily

theorem dealingsHidden_needs_ownLeaf : ctxD.Fails (Faults.only .leavesAllPlaces) (ctxD.DealingsHidden Faults.none) :=
  fails_from (ps := lagStart ++ [fun σ => [sentBy fourSid 4 0 (.ask (hdOf σ fourSid 1 0) [3]),
      dl 0 (.answer fourSid 1 4)]])
    (p := fun σ => partShownB σ 3 fourSid 1 3 1 && partShownB σ 3 fourSid 1 3 2) (by decide +kernel) fun σ h =>
    not_hidden (by decide) (partShown_sound rfl (Bool.and_eq_true_iff.1 h).1)
      (partShown_sound rfl (Bool.and_eq_true_iff.1 h).2)

theorem dealingsHidden_needs_forwardTo : ctxD.Fails (Faults.only .forwardToAll) (ctxD.DealingsHidden Faults.none) :=
  fails_from (ps := lagStart ++ lagAsk) (p := fun σ => partShownB σ 3 fourSid 1 3 2) (by decide +kernel) fun σ h =>
    not_hidden (h' := 4) (by decide) (partShown_sound rfl h) (.partPosition (by decide) (by decide))

theorem oneFamily_needs_rebuildTest : ctxD.Fails (Faults.only .rebuildUntested) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := badDeal ++ badRepair.take 1) (p := offPtsB ctxD fourSid 4 badHd 2) (by decide +kernel)
    not_oneFamily

def relayOnPositions (hs : List ℕ) : List (St → List Ac) :=
  [fun _ => each fun a => [dl a (.relay fourSid 1 4 3 hs)], fun _ => [dl 2 (.helped fourSid 1 4 [1, 2, 3])]]

theorem oneFamily_needs_helpers : ctxD.Fails (Faults.only .helpFew) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := badDeal ++ badRepair ++ relayOnPositions [1]) (p := offPtsB ctxD fourSid 4 badHd 2)
    (by decide +kernel) not_oneFamily

theorem oneFamily_needs_helpTest : ctxD.Fails (Faults.only .helpAnyItem) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := badDeal ++ badRepair ++ [fun _ => each fun a =>
      [sentBy fourSid 4 a (.help 4 1 0 (zeroLeaf ctxD fourSid 4 4 (a + 1)))]] ++ relayOnPositions [1, 4])
    (p := offPtsB ctxD fourSid 4 badHd 2) (by decide +kernel) not_oneFamily

end BoxD

end Gyre.Async
