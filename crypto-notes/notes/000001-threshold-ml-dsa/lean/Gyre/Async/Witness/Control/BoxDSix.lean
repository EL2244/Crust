import Gyre.Async.Witness.Control.BoxD

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

abbrev ctxSix : Ctx Z Z ℕ := ctxFrom 4

def sixSid : Sd :=
  ⟨⟨0, .keygen, ⟨[0, 1, 2, 3, 4, 5], 2, 5⟩, 5, 1, [some 0, some 1, some 2, some 3, some 10, some 11]⟩, []⟩

def keysSix (a : ℕ) : List (List Z) :=
  [1, 2, 3, 4, 5, 6].map fun l : ℕ => [((7 * a + l + 1 : ℕ) : Z), ((a + 3 * l : ℕ) : Z), ((2 * a + 5 * l : ℕ) : Z)]

def sixHd : Header ℕ Z := ctxSix.mkHeader sixSid 6 [] [1, 2] (keysSix 5) []

def openingSix (H : Header ℕ Z) (as : List ℕ) : List (St → List Ac) :=
  [joinBy sixSid [0, 1, 2, 3], fun _ => ([0, 1, 2, 3].flatMap fun a =>
    [sentBy sixSid 5 a .hello, dl a (.deal sixSid 1 (keysSix a) [5, 6])]) ++ as.map fun a =>
      sentBy sixSid 6 a (.deal H (Ctx.keyOf (keysSix 5) (a + 1)) (ctxSix.mkItem sixSid 6 [] [1, 2] (keysSix 5) [] (a + 1)))]

def namedHd : Header ℕ Z := { sixHd with roots := sixHd.roots.modify 4 (·.map fun lf => { lf with i := 1, l := 2 }) }

def namedPhases : List (St → List Ac) :=
  openingSix namedHd [0, 1, 2, 3] ++
  [fun σ => sentBy sixSid 6 0 (.stmt (saidBy sixSid 1 6 1 (List.replicate 5 none ++ [some ⟨namedHd, true, false⟩]))) ::
      [0, 1, 2, 3].flatMap fun a => testBy σ sixSid 1 a [6],
    fun _ => [dl 0 (.ask sixSid 1 6), sentBy sixSid 6 0 (.answer 1 [] (Ctx.leafAt sixSid namedHd 5 1).toList),
      dl 0 (.forward sixSid 1 6 5)]]

theorem dealingsHidden_needs_leafNames :
    ctxSix.Fails (Faults.only .leafAnyName) (ctxSix.DealingsHidden Faults.none) :=
  fails_from (ps := namedPhases) (p := fun σ => partShownB σ 4 sixSid 1 2 1) (by decide +kernel) fun σ h hD =>
    (hD sixSid 1 1 2 (by decide) (by decide) (by decide)).2 (.keyOfParts (hs := [1, 5, 6]) (by decide) (by decide)
      (List.forall_mem_cons.2 ⟨partShown_sound rfl h, List.forall_mem_cons.2 ⟨.partPosition (by decide) (by decide),
        List.forall_mem_singleton.2 (.partPosition (by decide) (by decide))⟩⟩))

def badSix : Header ℕ Z := bend sixHd 4

def saysSix (σ : St) (j : ℕ) : Stmt ℕ Z :=
  saidBy sixSid 1 j 1 (([0, 1, 2, 3].map fun a => some ⟨hdOf σ sixSid 1 a, true, false⟩) ++
    [none, some ⟨badSix, true, true⟩])

def helpedSix : List (St → List Ac) :=
  openingSix badSix [0, 1, 2] ++
  [fun σ => [0, 1, 2, 3].flatMap fun a =>
      (if a < 3 then [5, 6].map fun j => sentBy sixSid j a (.stmt (saysSix σ j)) else []) ++
        testBy σ sixSid 1 a (([1, 2, 3, 4].erase (a + 1)) ++ [6]),
    fun _ => [0, 1, 2].flatMap fun a => [dl a (.ask sixSid 1 6),
      sentBy sixSid 6 a (.answer 1 [] (Ctx.leafAt sixSid badSix 4 (a + 1)).toList), dl a (.forward sixSid 1 6 4),
      dl a (.state sixSid 1)],
    fun σ => [0, 1, 2, 3].flatMap fun a =>
      let e : Entry ℕ Z := .deal sixSid 1 (lastOf σ sixSid 1 [1, 2, 3, 4] ++ [(5, saysSix σ 5), (6, saysSix σ 6)])
      [.read a 0 e, .loc a (.echo sixSid (.deal 1)), sentBy sixSid 5 a (.echo e), sentBy sixSid 6 a (.echo e)],
    fun _ => ([0, 1, 2, 3].map fun a => .loc a (.hold sixSid (.deal 1))) ++ [dl 3 (.rebuild sixSid 1 6 [1, 2, 3])],
    fun _ => [0, 1, 2].flatMap fun a => [dl a (.confirm sixSid 1 6 4), dl a (.help sixSid 1 6)]]

def fitRelay (σ : St) (hs : List ℕ) (j : ℕ) : Ac :=
  sentBy sixSid j 3 (.relay 6 1 (ctxSix.atPosition 2 (ctxSix.cols sixSid []).length hs
    (fun r => ((σ.procs[3]?).bind fun x => Ctx.relayFrom x sixSid 1 6 r).getD []) j))

def junkPhases : List (St → List Ac) :=
  helpedSix ++ [fun _ => [0, 1, 2, 3].flatMap fun a =>
      [sentBy sixSid 5 a (.help 6 1 0 (zeroLeaf ctxSix sixSid 6 5 (a + 1))), dl a (.relay sixSid 1 6 4 [1, 2, 5])],
    fun σ => [fitRelay σ [1, 2, 3] 5, dl 3 (.helped sixSid 1 6 [1, 2, 3, 4, 5])]]

theorem oneFamily_needs_helpPass : ctxSix.Fails (Faults.only .helpAnyItem) (ctxSix.OneFamily Faults.none) :=
  fails_from (ps := junkPhases) (p := offPtsB ctxSix sixSid 6 badSix 3) (by rw [playK_steps]; decide +kernel) not_oneFamily

end BoxD

end Gyre.Async
