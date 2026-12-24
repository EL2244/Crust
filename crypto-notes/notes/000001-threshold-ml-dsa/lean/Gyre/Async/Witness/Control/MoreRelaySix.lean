import Gyre.Async.Witness.Control.BoxDSix

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def threeRelays : List (St → List Ac) :=
  helpedSix ++ [fun _ => ([0, 1].map fun a => dl a (.relay sixSid 1 6 4 [1, 2, 3])) ++
    [sentBy sixSid 5 3 (.relay 6 1 (zeroLeaf ctxSix sixSid 6 4 5).frag)]]

theorem oneFamily_needs_relayCountSix : ctxSix.Fails (Faults.only .relayFew) (ctxSix.OneFamily Faults.none) :=
  fails_from (ps := threeRelays ++ [fun _ => [dl 3 (.helped sixSid 1 6 [1, 2, 5])]])
    (p := offPtsB ctxSix sixSid 6 badSix 3) (by rw [playK_steps]; decide +kernel) not_oneFamily

end BoxD

end Gyre.Async
