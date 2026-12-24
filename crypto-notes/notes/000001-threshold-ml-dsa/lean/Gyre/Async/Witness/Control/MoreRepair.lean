import Gyre.Async.Witness.Control.BoxDNames
import Gyre.Async.Witness.Control.BoxDRepair

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

abbrev bentSays : St → Stmt ℕ Z := allSays bentHd

def slicePhases : List (St → List Ac) :=
  opening4 [fourDeals fourSid bentHd 0, fourDeals fourSid bentHd 1] ++
  [fun σ => each fun a => sentBy fourSid 4 a (.stmt (bentSays σ)) :: testBy σ fourSid 1 a ([1, 2, 3, 4].erase (a + 1)),
    fun _ => [0, 1].flatMap fun a => [dl a (.ask fourSid 1 4),
      sentBy fourSid 4 a (.answer 1 [] (Ctx.leafAt fourSid bentHd 3 (a + 1)).toList), dl a (.forward fourSid 1 4 3),
      dl a (.state fourSid 1)]] ++ holding4 bentSays ++ [fun _ => [dl 2 (.rebuild fourSid 1 4 [1, 2])]]

theorem oneFamily_needs_sliceTest : ctxD.Fails (Faults.only .leafAnyTotal) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := slicePhases) (p := offPtsB ctxD fourSid 4 bentHd 2) (by decide +kernel) not_oneFamily

theorem neverFails_needs_stubs : ctxD.Fails (Faults.only .complaintAnyStubs) ctxD.NeverFails :=
  fails_from (ps := complains fun _ => []) (p := failedB 1) (by decide +kernel) not_neverFails

theorem oneFamily_needs_relayPlace : ctxD.Fails (Faults.only .relayAtZero) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := badDeal ++ badRepair ++ relayOnPositions [1, 2]) (p := offPtsB ctxD fourSid 4 badHd 2)
    (by decide +kernel) not_oneFamily

theorem oneFamily_needs_relayCount : ctxD.Fails (Faults.only .relayFew) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := badDeal ++ badRepair ++ badRelay ++ [fun _ =>
      [sentBy fourSid 4 2 (.relay 4 1 (zeroLeaf ctxD fourSid 4 3 4).frag), dl 2 (.helped fourSid 1 4 [1, 4])]])
    (p := offPtsB ctxD fourSid 4 badHd 2) (by decide +kernel) not_oneFamily

def bothUnconvicted : Faults := fun g => decide (g = .helpUntested ∨ g = .relayUnconvicted)

def looseHelp : List (St → List Ac) :=
  badDeal ++ [fun σ => [dl 1 (.help fourSid 1 1), dl 2 (.help fourSid 1 1),
    sentBy fourSid 4 1 (.complaint 1 1 ((Ctx.rootOf (hdOf σ fourSid 1 0) 4).take 2))]]

theorem relay_needs_conviction : ctxD.Fails bothUnconvicted
    fun σ => ∀ l xs, ¬ σ.Had (.made fourSid l (.relay 1 1 xs)) :=
  fails_from (ps := looseHelp ++ [fun _ : St => [dl 1 (.relay fourSid 1 1 4 [2, 3])]])
    (p := fun σ => someB σ (relayOn 1))
    (by decide +kernel) fun σ h hN => let ⟨l, xs, hm⟩ := relayOn_sound h; hN l xs hm

end BoxD

end Gyre.Async
