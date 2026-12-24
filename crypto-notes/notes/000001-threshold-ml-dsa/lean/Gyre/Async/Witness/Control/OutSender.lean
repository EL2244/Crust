import Gyre.Async.Witness.Control.OutDecode

namespace Gyre.Async

namespace Wit

open Gyre.Async.ControlBase

def oneGiver : List Ac :=
  [.inject 0 3 (.give g4 1 [(1, 0), (1, 0), (1, 0)]), .loc 0 (.out (.decode g4 [4, 2, 3]))]

def loneGive : List (St → List Ac) :=
  upToStates g4 [0, 1, 2] ++ deciding (fun _ => g4) (.deal 1) (fun σ => dealA σ g4 [0, 1, 2] [4]) ++
  [fun _ => oneGiver ++ [0, 1, 2].flatMap fun a => gives g4 a [1, 2, 3],
    fun _ => ([1, 2].map fun a => .loc a (.out (.decode g4 [1, 2, 3]))) ++
      [0, 1, 2].map fun a => .loc a (.out (.ack g4))] ++
  deciding (fun _ => g4) .fix (fun σ => .fix g4 (acksOf σ g4)) ++ opens g4 .coms [0, 1, 2] ++
  [shows g4 [0, 1], keeps g4 0 [1, 2]]

theorem outputsTrue_needs_sender : one3.Fails (Faults.only .giveAnySender) (one3.OutputsTrue Faults.none) :=
  fails (ps := loneGive) (t := falseShareB) (by decide +kernel) not_outputsTrue_of_falseShare

end Wit

end Gyre.Async
