import Gyre.Async.Witness.Control.EndsTarget
import Gyre.Async.Witness.Model.Stage

namespace Gyre.Async

namespace Wit

namespace Seven

abbrev cE : Ctx Z Z ℕ := ctxE false plan0

def shareAt (s : Sd) (x : Wire → Z) (j : ℕ) : Share Z := cE.newShare s ⟨2, true, 3⟩ [] x j

def outOn (s : Sd) (x : Wire → Z) (k : ℕ) (more : Acks Z) : Out ℕ Z :=
  let acks : Acks Z := ((List.range k).map fun a =>
    (a + 1, a, cE.encryptShare ((s.party' (a + 1)).getD 0) s (a + 1) a (shareAt s x (a + 1)))) ++ more
  let rho := padded 1 (cE.omegaOn fun c => x (.key c))
  cE.mkOut Faults.none s acks (cE.comsVals Faults.none s ⟨2, true, 3⟩ [] acks x) rho
    (padded 1 (cE.teeOn rho fun c => x (.key c)))

def toSeven : Sd := reshareE (outOn keygenE (wiresAt keygenE fun _ => 0) 3 []) committee7

def sevenWires : Wire → Z := wiresAt toSeven (cE.newVal keygenE ⟨2, true, 3⟩ [] (wiresAt keygenE fun _ => 0))

def out7 : Out ℕ Z := outOn toSeven sevenWires 4 [(5, 0, [(0, 0)]), (6, 0, [(0, 0)]), (7, 0, [(0, 0)])]

theorem first_run : playK cE (Faults.only .decodeTargetF) (keygenPhasesE ++ sevenPhases) State.init
    (fun σ => noLuckIn cE σ && (endsWith 4 (showsOf out7 0) σ && true)) = true := by
  decide +kernel

def sid : Sd := ⟨⟨0, .reshare, committee2, 10, 1, [some 4, some 5, some 6, some 7, some 20, some 21, some 22]⟩, out7.chain⟩

def four (g : ℕ → List Ac) : List Ac := [4, 5, 6, 7].flatMap g

def fromThree (a : ℕ) (pay : ℕ → Pay ℕ Z) : List Ac :=
  [5, 6, 7].map fun j => .inject a ((committee7.party j).getD 0) (.frame ⟨sid, j, j + 15, a - 3, a, pay j⟩)

def keysOf (i : ℕ) : List (List Z) :=
  (List.range 7).map fun l => (List.range 4).map fun g => ((7 * i + 3 * l + g * g + 1 : ℕ) : Z)

def nOf (i : ℕ) : List ℕ := after 7 i 3

def hdBy (i : ℕ) : Header ℕ Z := cE.mkHeader sid i [] (nOf i) (keysOf i) (shareAt toSeven sevenWires i)

def ptAt (x i : ℕ) (_ : Header ℕ Z) (v : Val) : Z :=
  cE.dealPt sid i [] (nOf i) (keysOf i) (shareAt toSeven sevenWires i) v x

def sts (σ : St) : Stmts ℕ Z :=
  ([4, 5, 6, 7].filterMap fun a => ((σ.procs[a]?).bind (·.lastSaid sid 1)).map fun st => (a - 3, st)) ++
    [5, 6, 7].map fun j => (j, ⟨sid, 1, j, j + 15, 1, (List.range' 1 7).map fun i => some ⟨hdBy i, true, false⟩⟩)

def decided (k : Dec) (e : St → Entry ℕ Z) : List (St → List Ac) :=
  [fun σ => four fun a => [.read a 0 (e σ), .loc a (.echo sid k)] ++ fromThree a fun _ => .echo (e σ),
    fun _ => four fun a => [.loc a (.hold sid k)]]

def given (zeros : Bool) : List (St → List Ac) :=
  [fun _ => [.start 0 0, .start 1 0, .start 2 0, .start 4 0] ++ four fun a =>
      [.approve a (.committee committee2), .approve a (.committee committee7), .approve a (.task .reshare 10 (some out7) committee7 committee2),
        .loc a (.out (.holdOut out7 committee2 [1, 2])), .read a 0 (.opn sid), .loc a (.join sid)],
    fun _ => four fun a => fromThree a (fun j => .deal (hdBy j) (Ctx.keyOf (keysOf j) (a - 3))
        (cE.mkItem sid j [] (nOf j) (keysOf j) (shareAt toSeven sevenWires j) (a - 3))) ++
      [.loc a (.deal (.deal sid 1 (keysOf (a - 3)) (nOf (a - 3))))],
    fun _ => four fun a => (((List.range' 1 7).erase (a - 3)).map fun i => .loc a (.deal (.good sid i (hdBy i)))) ++
      [.loc a (.deal (.state sid 1))]] ++
  decided (.deal 1) (fun σ => .deal sid 1 (sts σ)) ++
  [fun σ => (four fun a => [1, 2, 3].map fun j => .loc a (.out (.give sid j))) ++
    [1, 2, 3].flatMap fun j => [5, 6, 7].map fun i => .inject (j + 3) ((committee7.party i).getD 0) (.give sid j
      (if zeros ∧ j = 1 then [(0, 0)] else cE.giveVals Faults.none sid ⟨[sts σ], [], none, []⟩ j (ptAt i)))]

def comsAt (σ : St) (x : ℕ) : List Z :=
  cE.stepVals Faults.none sid ⟨[sts σ], [], some (acksOf σ sid), []⟩ .coms (ptAt x)

def carded (js : List ℕ) : List (St → List Ac) :=
  [fun _ => [.loc 4 (.out (.decode sid js)), .loc 5 (.out (.decode sid (List.range' 1 7))),
      .loc 6 (.out (.decode sid (List.range' 1 7)))] ++ [4, 5, 6].map fun a => .loc a (.out (.ack sid))] ++
  decided .fix (fun σ => .fix sid (acksOf σ sid)) ++
  [fun σ => four fun a => ar a (.toKings sid .coms) :: fromThree a fun j => .toKing .coms (kingVec 3 (comsAt σ j) (a - 3)),
    fun σ => (four fun a => [ar a (.king sid .coms (List.range' 1 7) 2)]) ++
      fromThree 5 fun j => .fromKing .coms 1 (kingVec 3 (comsAt σ 0) j),
    fun σ => [ar 5 (.opened sid .coms (List.range' 1 7) (colsOf 3 (comsAt σ 0))), .loc 5 (.out (.endorse sid))],
    fun σ => ((madeOut σ sid).map fun o => [.loc 5 (.out (.holdOut o committee7 [2, 5, 6, 7]))]).getD []]

end Seven

end Wit

end Gyre.Async
