import Gyre.Async.Witness.Control.BoxDSix

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def calmSix (σ : St) (j : ℕ) : Stmt ℕ Z :=
  saidBy sixSid 1 j 1 (([0, 1, 2, 3].map fun a => some ⟨hdOf σ sixSid 1 a, true, true⟩) ++
    [none, some ⟨sixHd, true, true⟩])

def otherPositionPhases : List (St → List Ac) :=
  openingSix sixHd [0, 1, 2, 3] ++
  [fun σ => [0, 1, 2, 3].flatMap fun a => ([5, 6].map fun j => sentBy sixSid j a (.stmt (calmSix σ j))) ++
      testBy σ sixSid 1 a ([1, 2, 3, 4].erase (a + 1) ++ [6]),
    fun _ => [0, 1, 2, 3].map fun a => dl a (.state sixSid 1),
    fun σ =>
      let e : Entry ℕ Z := .deal sixSid 1 (lastOf σ sixSid 1 [1, 2, 3, 4] ++ [(6, calmSix σ 6)])
      ([0, 1, 2].flatMap fun a => [.read a 0 e, .loc a (.echo sixSid (.deal 1))]) ++
        [sentBy sixSid 5 1 (.echo e), sentBy sixSid 6 1 (.echo e)],
    fun σ => [.loc 1 (.hold sixSid (.deal 1)),
      sentBy sixSid 5 1 (.complaint 1 1 ((Ctx.rootOf (hdOf σ sixSid 1 0) 6).take 3)), dl 1 (.confirm sixSid 1 1 5)]]

theorem neverFails_needs_senderLeaves : ctxSix.Fails (Faults.only .complaintAnyPosition) ctxSix.NeverFails :=
  fails_from (ps := otherPositionPhases) (p := fun σ => someB σ (· = .failed sixSid 1 1 0))
    (by rw [playK_steps]; decide +kernel) fun σ h hN => by
      obtain ⟨y, hy, e⟩ := someB_sound h
      exact absurd (hN.1 _ _ _ _ (of_decide_eq_true e ▸ hy)).1 (by decide)

def bentFive : List Z := ((ctxSix.mkItem sixSid 6 [] [1, 2] (keysSix 5) [] 5).modify 1 (· + 1)).modify 4 (· - 1)

def ownSix : Header ℕ Z :=
  { badSix with roots := badSix.roots.set 4 (ctxSix.mkRoot sixSid 6 [] [1, 2] 5 (Ctx.keyOf (keysSix 5) 5) bentFive) }

theorem oneFamily_needs_countedHelp : ctxSix.Fails (Faults.only .helpOwnHeader) (ctxSix.OneFamily Faults.none) :=
  fails_from (ps := helpedSix ++ [fun _ => [
      sentBy sixSid 6 3 (.deal ownSix [0, 0, 0] (zeroItem ctxSix sixSid 6 ownSix 4)),
      sentBy sixSid 5 3 (.help 6 1 ((Ctx.keyOf (keysSix 5) 5).headD 0)
        (ctxSix.mkLeaf sixSid 6 [] [1, 2] 5 (Ctx.keyOf (keysSix 5) 5) bentFive 4)),
      dl 0 (.relay sixSid 1 6 4 [1, 2, 3]), dl 1 (.relay sixSid 1 6 4 [1, 2, 3]), dl 3 (.relay sixSid 1 6 4 [1, 2, 5])],
    fun σ => [fitRelay σ [1, 2, 4] 5, fitRelay σ [1, 2, 4] 6, dl 3 (.helped sixSid 1 6 [1, 2, 4, 5, 6])]])
    (p := offPtsB ctxSix sixSid 6 badSix 3) (by rw [playK_steps]; decide +kernel) not_oneFamily

end BoxD

end Gyre.Async
