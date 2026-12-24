import Gyre.Async.Witness.Control.BoxD

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def dealOne (σ : St) (k : ℕ) : Entry ℕ Z :=
  .deal fourSid 1 (lastOf σ fourSid 1 [1, 2, 3] ++ [(4, { calmSays false σ with count := k })])

def prevTwo (σ : St) : List Shape :=
  ((σ.procs[0]?).bind fun x => ctxD.prevFor (Faults.only .noDealGate) x fourSid 2).getD []

def fourTwo (σ : St) : Header ℕ Z := ctxD.mkHeader fourSid 4 (prevTwo σ) [1] (keys 3) []

def saysTwo (σ : St) : Stmt ℕ Z :=
  saidBy fourSid 2 4 1 [some ⟨hdOf σ fourSid 2 0, true, true⟩, some ⟨hdOf σ fourSid 2 1, true, true⟩, none,
    some ⟨fourTwo σ, true, true⟩]

def forkPhases : List (St → List Ac) :=
  opening4 [] ++
  [fun σ => each fun a => testBy σ fourSid 1 a ([1, 2, 3].erase (a + 1)),
    fun σ => [.read 0 0 (dealOne σ 1), .read 1 0 (dealOne σ 1), .read 2 0 (dealOne σ 2)],
    fun σ => [0, 1].flatMap fun a => [ar a (.fallback fourSid), dealBy fourSid 2 a,
      sentBy fourSid 4 a (.deal (fourTwo σ) (Ctx.keyOf (keys 3) (a + 1))
        (ctxD.mkItem fourSid 4 (prevTwo σ) [1] (keys 3) [] (a + 1)))],
    fun σ => [0, 1].flatMap fun a => sentBy fourSid 4 a (.stmt (saysTwo σ)) :: testBy σ fourSid 2 a [2 - a, 4],
    fun _ => [0, 1].flatMap fun a => [1, 2, 4].map fun i => dl a (.ask fourSid 2 i),
    fun σ => [0, 1].flatMap fun a => [dl a (.answer fourSid 2 1), dl a (.answer fourSid 2 2),
      sentBy fourSid 4 a (.answer 2 [] (Ctx.leafAt fourSid (fourTwo σ) 3 (a + 1)).toList)],
    fun _ => [0, 1].flatMap fun a => ([1, 2, 4].map fun i => dl a (.forward fourSid 2 i 3)) ++ [dl a (.state fourSid 2)],
    fun σ => [.read 2 0 (.deal fourSid 2 (lastOf σ fourSid 2 [1, 2] ++ [(4, saysTwo σ)])),
      dl 2 (.rebuild fourSid 2 1 [1, 2])]]

theorem neverFails_needs_dealGate : ctxD.Fails (Faults.only .noDealGate) ctxD.NeverFails :=
  fails_from (ps := forkPhases) (p := failedB 2) (by decide +kernel) not_neverFails

end BoxD

end Gyre.Async
