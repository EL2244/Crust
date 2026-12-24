import NistP.Small.Check.ExtraUnits
import NistP.Small.Check.SettleA64
/-! # Further units for the programs of fastp_extend on AArch64 (a search) -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.A64

def checkAny : Fn :=
  ⟨19, (List.range 9).map (fun i => .op (.borrow 64) (.n (1 + i)) (.n (10 + i)) (if i = 0 then .c 0 else .n (18 + i))) ++
    (List.range 8).map (fun i => .op .or (.n (if i = 0 then 1 else 27 + i)) (.n (2 + i)) (.c 0)) ++
    [.op .eqz (.n 35) (.c 0) (.c 0), .op .mux (.n 27) (.n 36) (.c 1), .op .ltu (.n 37) (.c 1) (.c 0), .op .mux (.n 38) (.n 0) (.c 0)], [.n 39]⟩

/-- The test of the other units, or that for CHECK and REDUCE with a bound that is an input -/
def orBound (U : Setup) : Judge ⊕ Bool → Trie Fn → Fn → Option (List Lane × Fn)
  | .inl j, t, f => U.test j t f
  | .inr k, t, f => if f.outs.length == (boundFn k).outs.length && alike t 8 f (if k then checkAny else reduceAny) then some ([boundLane k], f) else none

def boundJob (p : Program) (check : Bool) : Job :=
  let nD := p.data.length
  let label (n : String) := (p.labels.lookup ("Lm_" ++ n)).getD 0
  let cells (b first : Nat) : List (Place × Val) := (List.range 9).map fun k => (.cell b k, .inp (first + k))
  let j : Job := if check then
    { entry := label "CHECK", regions := [⟨nD, 0, 72, false⟩, ⟨nD + 1, 0, 72, false⟩, ⟨nD + 2, 384, 392, false⟩], aligns := [(nD + 2, 16, 0)], nArg := 19, pub := [], outs := [.reg (xLoc 0)], steps := 0, uses := []
      pre := [(.reg (xLoc 1), .ptr nD 0), (.reg (xLoc 2), .ptr (nD + 1) 0), (.reg spLoc, .ptr (nD + 2) 0), (.cell (nD + 2) 48, .inp 0)] ++ cells nD 1 ++ cells (nD + 1) 10 } else
    { entry := label "reduce", regions := [⟨nD, 0, 72, false⟩], aligns := [], nArg := 18, pub := [], outs := [15, 16, 17, 19, 20, 21, 22, 23, 24].map (.reg <| xLoc ·), steps := 0, uses := []
      pre := (.reg (xLoc 2), .ptr nD 0) :: (List.range 9).map (fun k => (.reg (xLoc (5 + k)), .inp k)) ++ cells nD 9 }
  { j with steps := label (if check then "check_st" else "reduce_st") - j.entry }

/-- The units that the runs l need beside those of the runs first: those for any bound, then what is found (a search). -/
def moreUnits (p : Program) (U : Setup) (rs : List Ready) (D : Dump) (ms : List Mode) (first : Run → Bool) (l : Dump → List Run) : Units :=
  let go (known) (l : List (W × Run)) := match l.foldlM (fun known x => (·.2) <$> find p U.F x.1 x.2 known rs) known with | .ok k => k | .error e => panic! e
  let old := go #[] ((allRuns D ms).filter (first ·.2))
  let both := [true, false].foldl (fun a k => let j := boundJob p k; let r := (check p j).getD default; a.push (j, [], .nothing, ⟨bases.length + rs.length + a.size, r.1, r.2.nIn, r.2.outs.length⟩)) old
  ((go both (ms.flatMap fun m => (l (forMode D m.1)).map (m.2, ·))).toList.drop old.size).map fun u => (u.1, u.2.1, u.2.2.1)
def bounded (l : Units) : List (Job × List Nat × (Judge ⊕ Bool)) := l.zipIdx.map fun u => (u.1.1, u.1.2.1, if u.2 < 2 then .inr (u.2 == 0) else .inl u.1.2.2)

/-- The runs on public data without an output, on P-384 and on P-521 -/
def short : List Nat := [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 46, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 97]
def long : List Nat := short ++ [56]

def eight (D : Dump) : Kind := ⟨false, false, true, true, false, (D.run 98).memOut⟩
/-- The run that reads eight digests of l bytes -/
def eightPasses (p pe ps p0 p8 p16 : Program) (U : Setup) (d : Done) (D : Dump) (ms : List Mode) (l : Nat) : Bool := let E := D.strided l
  foundOk (fun _ => guess p U d E ms (eight E) (·.run 98)) fun h =>
    (D.constants.length ≤ slot 19 && (E.run 98).memOut.all (fieldAt ≤ ·)) && runPasses p pe ps p0 p8 p16 U d (eight E) (·.run 98) E ms h && E.judged 98 U.le d.means h true

/-! Runs on public data that have an output, which may lie on their input -/
def lifts : List Nat := [38, 39, 44, 45, 61]
def handing : Kind := ⟨true, false, false, false, false, []⟩
def handPasses (p pe ps p0 p8 p16 : Program) (U : Setup) (d : Done) (D : Dump) (ms : List Mode) (i : Nat) : Bool :=
  foundOk (fun _ => guess p U d D ms handing (·.run i)) fun h =>
    h.nIn == (call p U.F (D.run i)).nArg && runPasses p pe ps p0 p8 p16 U d handing (·.run i) D ms h && D.judged i U.le d.means h true

def overRuns (p : Program) (d : Done) (x : Body × List Nat) (g : Call) (dit : W) : Bool :=
  let (A, nD) := (aapcs dit, p.data.length)
  let j := { lean g A nD x.1.words true 0 d.uses.reverse with outs := g.outs A nD ++ x.2.map (.cell (nD + 2)) }
  foundOk (fun _ => ((stepsUntil p j (.code (store p))).getD 0, (stepsUntil p j (.inp g.nArg)).getD 0)) fun n => (check2 p j (nD + 6) [nD + 4, nD + 5] n.1 (n.2 - n.1)).any fun r =>
    d.calls r.2 && g.returns A nD r.1 && r.2.nIn == g.nArg && g.settles nD { r.1 with pre := g.pre A nD }
/-- What lies before the first STORE, and the cells that become results (a search). -/
def findOver (p : Program) (U : Setup) (d : Done) (r : Run) : Body × List Nat :=
  let (b, g, nD) := ((findBody p U d true r 0 true).toOption.getD default, call p U.F r, p.data.length)
  let j := lean g (aapcs 0) nD b.words true 0 (extend d ((check p { b.job with uses := d.uses.reverse }).getD default)).uses.reverse
  (b, (silent p { j with steps := (stepsUntil p j (.inp g.nArg)).getD 0 } [] spLoc).filterMap fun | (.cell x k, _) => if x == nD + 2 then some k else none | _ => none)
def overPasses (p : Program) (U : Setup) (d : Done) (D : Dump) (ms : List Mode) (i : Nat) : Bool :=
  foundOk (fun _ => findOver p U d ((forMode D (ms.headD default).1).run i)) fun x =>
    (check p { x.1.job with uses := d.uses.reverse }).any fun r => d.calls r.2 && callsBelow d.fns.size r.2.body && (d.lanes.get d.fns.size).isNone && d.uses.all (·.f != d.fns.size) &&
      ms.all fun m => overRuns p (extend d r) x (call p U.F ((forMode D m.1).run i)) m.2

end NistP.Small.A64
