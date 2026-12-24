import Moulin.Refines
import Model.RO.RGame
/-! What the reduction knows of a process, the commands of the model for a call, and the entries of the log. -/
namespace Threshold.Moulin
open E2E E2E.RO Fields MM Spec Classical
noncomputable section

/-- The process takes no further step. -/
def Stuck (P : SP) : Prop := P.dead = true ∨ (P.cs = none ∧ P.t.dead P.i = true)
structure Face where
  hd : E2E.Head
  name : Option Y
  i : Place
  keyed : List Place
  up : Bool := false
  round : Nat := 1
  tr : Nat := 0
  cs : Option Nat := none
  phases : List (List Nat × Nat × Bool) := []
def face (P : SP) : Face :=
  ⟨P.hd, P.name, P.i, P.cts.map (·.1), P.rid.isSome, P.round, if P.cs = none then (P.t.tr P.i).length else 0, P.cs.map (·.length),
    P.phases.map fun φ => (φ.I, φ.r, φ.over)⟩
/-- A process with this face and without secrets. -/
def Face.sp (f : Face) : SP :=
  { p := (0, 0), hd := f.hd, name := f.name, i := f.i, nonce := default, dk := [], cts := f.keyed.map (·, [], []), sv := [], share := .nil
    pk := fun _ => [], rid := if f.up then some default else none, round := f.round
    t := { RunSt.init with tr := fun _ => List.replicate f.tr .nil }, cs := f.cs.map (List.replicate · .nil)
    phases := f.phases.map fun x => { I := x.1, ms := [], M := [], μ := default, th1 := default, th := default, r := x.2.1, over := x.2.2 } }

variable (U : Setup)
/-- The command for step r of the phase φ at place t. -/
def stepCmds (P : SP) (h : Nat) (φ : RPhase) (t r : Nat) (b : Bytes) : List (RCmd K) :=
  let G := mates U P.hd P.i
  if r = 0 then (if b.length = 64 * G.length then [.unseal h t fun j => cut b (64 * G.idxOf j) 64] else [])
  else if r = 3 then match valsRead (11 * G.length) b.tail with
    | some ys => [.check h t (b.headD 255) ys]
    | none => []
  else if r ≠ φ.r ∨ r = 2 ∧ 4 ^ (nonces φ.I).length ≤ b.headD 255 then []
  else match (phasePlan U P φ).read (b.drop (r - 1)) with
    | some y => [.phase h t y.1 y.2.1 (b.headD 255)]
    | none => []
/-- The commands for a call on process number h. -/
def cmds (f : Face) (_ : Party) (h : Nat) (e : Entry) (inp msg : Bytes) : List (RCmd K) :=
  let pl := (U.par f.hd).places; let n := pl.length; let c := f.keyed.length
  match e with
  | .first => if f.up then [] else if inp.length ≠ 128 * n + 1568 * c then [.drop h] else
      [.first h (fun j => yAt inp (64 * pl.idxOf j)) (fun j => cut inp (64 * n + 1568 * f.keyed.idxOf j) 1568)
        (tab n fun k => yAt inp (64 * n + 1568 * c + 64 * k))]
  | .step => match (stepPlan U f.sp).bind (·.read inp) with
    | some y => [.reply h y.1 y.2.1 y.2.2]
    | none => []
  | .begin | .assist => if (inp.length % 2 = 0 ∧ msg ≠ []) ∧ msg.head? ≠ some 255 ∧ (e = .begin ↔ f.i ∈ inMask (inp.take 32) 16) then
      [.request h (inp.take 32) (codesOf (inp.drop 32)) msg] else []
  | .phase => match phaseAt f.sp (inp.headD 255) with
    | some x => stepCmds U f.sp h x.1 x.2 (inp.getD 1 255) (inp.drop 2)
    | none => []
  | .free => match phaseAt f.sp (inp.headD 255), valsRead 10 (inp.drop 3) with
    | some y, some x => if inp.getD 2 0 ≤ 1 ∧ (2 * (nonces y.1.I).length ≤ inp.getD 1 0 ∨ y.1.r = 3) then
        [.free h y.2 (inp.getD 1 0) (inp.getD 2 0 = 1) x] else []
    | _, _ => []
  | .close => if inp = [] then [.fin h] else []
  | .handed => let G := peers U f.hd f.i f.round
    if inp.length = 64 * G.length then [.handed h fun j => cut inp (64 * G.idxOf j) 64] else []
  | _ => []
/-- The phase number p moves on by n steps, or ends. -/
def Face.mark (f : Face) (p n : Nat) (over : Bool) : Face :=
  match phaseAt f.sp p with
  | some x => { f with phases := f.phases.set x.2 (x.1.I, x.1.r + n, over) }
  | none => f
/-- The face after a call with the answer a, if the process lives on. went: a command was given. -/
def advance (f : Face) (e : Entry) (inp : Bytes) (went : Bool) (a : RAns K) : Face :=
  let R := U.par f.hd
  match e, a with
  | .first, .msg .. => { f with up := true, round := 2 }
  | .step, .sealed .. => match f.cs with
    | some c => { f with round := f.round + 1, cs := some (c + 1) }
    | none => if f.tr + 1 = R.stop f.i ∧ R.keeps f.i then { f with round := f.round + 1, tr := 0, cs := some (f.tr + 1) }
        else { f with round := f.round + 1, tr := f.tr + 1 }
  | .step, .quiet => if went ∧ f.hd.kind = .batch ∧ f.cs = some (R.k + 8) then { f with cs := some (R.k + 9) } else f
  | .begin, .sealed .. | .assist, .sealed .. => { f with phases := f.phases ++ [(codesOf (inp.drop 32), 1, false)] }
  | .phase, .msg m .. => if m.ent.p = [] then f else f.mark (inp.headD 255) 1 false
  | .free, _ => if went then f.mark (inp.headD 255) 0 true else f
  | _, _ => f
/-- The answer a to a step writes a stored share. -/
def writes (f : Face) (e : Entry) : RAns K → Bool
  | .sealed .. => decide (e = .step ∧ (f.hd.kind = .keygen ∧ f.cs = some 25 ∨ f.hd.kind = .reshare ∧ f.cs = none ∧ f.tr = 4))
  | _ => false
/-- What the model logs when P takes a call with the result r. -/
def logOf (o : Ops) (P : SP) (e : Entry) (inp msg : Bytes) (r : Res) : List REv :=
  let rid := P.rid.getD default
  match r.1 with
  | .sealed .. => if e = .close then [.failed P.hd rid P.i]
      else if e = .begin ∨ e = .assist then .begun P.hd rid P.i P.th (codesOf (inp.drop 32)) (inp.take 32 ++ msg) ::
        (codesOf (inp.drop 32)).map fun a => .started rid P.i a (pubH o (.sign P.th (codesOf (inp.drop 32)) (inp.take 32 ++ msg)))
      else .tagged P.hd rid P.i r.2.1.round r.2.1.th :: (r.2.2.map fun x => .wrote P.hd P.p x.key).toList
  | _ => []

/-- What holds of each process. -/
structure SInv (P : SP) : Prop where
  ok : (U.par P.hd).Ok
  me : P.i ∈ (U.par P.hd).places ∧ partyAt P.hd P.i = P.p ∧ (U.par P.hd).C P.i = false
  keyed : P.cts.map (·.1) = keyPlaces (U.par P.hd) P.i
  task : (P.hd.kind ≠ .keygen → P.hd.kh.isSome ∧ P.name.isSome) ∧ (P.hd.kind = .reshare → P.hd.desc < P.hd.newDesc) ∧
    (P.hd.kind ≠ .reshare → P.hd.newDesc = P.hd.desc) ∧ (P.hd.kind = .keygen → P.hd.S = (U.com P.hd.desc).parties)
  fresh : P.rid = none → P.t = .init ∧ P.cs = none ∧ P.round = 1
  run : P.rid.isSome → (P.t.join P.i).isSome ∧ (P.cs = none → P.round = (P.t.tr P.i).length + 2 ∧
    (P.t.tr P.i).length ≤ (U.par P.hd).stop P.i ∧ ((U.par P.hd).keeps P.i → (P.t.tr P.i).length < (U.par P.hd).stop P.i))
  seeds : P.rid.isSome → P.seeds.length = if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then nPairs (U.par P.hd) else 0
  post : ∀ cs, P.cs = some cs → (U.par P.hd).keeps P.i ∧ (U.par P.hd).stop P.i ≤ cs.length ∧
    (P.round = cs.length + 2 ∨ P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 9 ∧ P.round = cs.length + 1) ∧
    (P.hd.kind = .batch → cs.length ≤ (U.par P.hd).k + 9) ∧ (P.hd.kind = .keygen → cs.length ≤ 26) ∧
    (P.hd.kind = .reshare ∨ P.hd.kind = .keygen ∧ cs.length = 26 → P.key.isSome)
  idle : (¬ ∃ cs, P.cs = some cs ∧ P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 9) → P.unused = [] ∧ P.phases = []
  spent : ∀ φ ∈ P.phases, Shape φ.I ∧ ∀ a ∈ φ.I, a ∉ P.unused
  sums : P.psk.length = P.phases.length

/-- The public part of a process. -/
def blankPh (φ : RPhase) : RPhase := { φ with th := default, sent := .nil, picks := [] }
def pubOf (P : SP) :=
  (P.p, P.hd, P.i, P.name, P.nonce, P.cts.map (·.1), P.rid, P.rc, P.th, P.round, (P.t.tr P.i).map (·.com), P.cs, P.key, (P.st, P.wh), P.unused,
    P.phases.map blankPh)
variable (o : Ops)
def after (P : SP) (l : List Call) : SP := l.foldl (fun P c => (call o U P c.e c.inp c.msg).2.1) P
def logged (P : SP) : List Call → List REv
  | [] => []
  | c :: l => logOf o P c.e c.inp c.msg (call o U P c.e c.inp c.msg) ++ logged (call o U P c.e c.inp c.msg).2.1 l
/-- All calls count. -/
def Loud (P : SP) : List Call → Prop
  | [] => True
  | c :: l => c.Counts (outOf (call o U P c.e c.inp c.msg).1 ≠ []) ∧ Loud (call o U P c.e c.inp c.msg).2.1 l
/-- The three clauses of OneLine on a list of entries. -/
def Line (l : List REv) : Prop :=
  (∀ hd hd' rid rid' i i' r th th', .tagged hd rid i r th ∈ l → .tagged hd' rid' i' r th' ∈ l → th = th') ∧
  (∀ hd hd' rid rid' i i' th, .failed hd rid i ∈ l → .tagged hd' rid' i' ((U.par hd').k + 8) th ∉ l) ∧
  ∀ rid rid' i i' a th th', .started rid i a th ∈ l → .started rid' i' a th' ∈ l → th = th'
end
end Threshold.Moulin
