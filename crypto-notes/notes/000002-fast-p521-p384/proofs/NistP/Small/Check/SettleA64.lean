import NistP.Small.Check.Silent
import NistP.Small.Check.A64Whole
/-! # What a run on public data leaves in the memory, on AArch64 (checks; proved in Small/A64/Settled.lean) -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.A64

/-- INVERT with all of its scratch as inputs and results -/
def openJob (p : Program) (D : Dump) (w : Nat) : Job :=
  let cells := (List.range' (slot 21) 9 ++ List.range' scratchAt 48).map (Place.cell p.data.length)
  let j := invertJob p D w
  { given j (cells.dropLast) with outs := j.outs ++ cells }
def Setup.opens (U : Setup) (p : Program) (D : Dump) (x : (Nat × String) × Contract) : Bool :=
  ["P", "N"].contains x.1.2 && Inv.left p (U.table.map some) (ids x.1.2) (Lag.groups U.F.passes - 1) (openJob p D x.1.1) (p.labels.lookup "Lm_reduce_st") x.2
def Setup.opened (U : Setup) (p : Program) (D : Dump) (l : List (Nat × String)) : List ((Nat × String) × Contract) := l.map fun x =>
  (x, Inv.common p (openJob p D x.1) (Inv.earlyPaths (ids x.2) (Lag.groups U.F.passes - 1)) (p.labels.lookup "Lm_reduce_st"))
def openReady (x : (Nat × String) × Contract) : Ready := ⟨x.2, 66, 66, []⟩

abbrev Bare := List (Job × List Nat × Unit)

/-- The units with all that they write off the stack as results (a search). -/
def widenAll (p : Program) (d : Done) (l : Units) : Bare := Id.run do
  let spare := ((List.range 32).flatMap fun n => [Loc.v n 0, Loc.v n 1]) ++ (List.range 30).map xLoc
  let step (regs : List Loc) : List Job := (l.foldl (fun (a : List Job × Done) u =>
    let j := { widen p regs { u.1 with uses := a.2.uses.filter (u.2.1.contains ·.f) } spLoc spare with uses := [] }
    (j :: a.1, (a.2.unit (fun _ _ f => some ([], f)) p (j, u.2.1, ())).getD a.2)) ([], d)).1.reverse
  let taken (w : List Job) := ((w.zip l).flatMap fun x => x.1.pre.filterMap fun | (.reg r, .inp i) => if x.2.1.nArg ≤ i ∧ i < x.1.nArg then some r else none | _ => none).eraseDups
  return ((step (taken (step (taken (step []))))).zip l).map fun x => (x.1, x.2.2.1, ())

def bareUnits (p : Program) (n : Nat) (rs : List Ready) (l : Bare) : Option Done := (Done.start (.replicate n ⟨0, [], []⟩) rs).units (fun _ _ f => some ([], f)) p l

/-- What lies between entry and end, and the cells that become results (a search). -/
def findLeft (p : Program) (U : Setup) (d : Done) (r : Run) : Body × List Nat :=
  let b := (findBody p U d false r 0 true).toOption.getD default
  (b, b.job.outs.filterMap fun | .cell x k => if x == p.data.length + 2 && !r.memOut.contains k then some k else none | _ => none)

def leftRuns (p : Program) (d : Done) (x : Body × List Nat) (g : Call) (dit : W) : Bool :=
  let (A, nD) := (aapcs dit, p.data.length)
  let j := { lean g A nD x.1.words true 0 d.uses.reverse with outs := g.outs A nD ++ x.2.map (.cell (nD + 2)) }
  foundOk (fun _ => (stepsUntil p j (.inp g.nArg)).getD 0) fun n => (check p { j with steps := n }).any fun r =>
    d.calls r.2 && g.returns A nD r.1 && r.2.nIn == g.nArg && g.settles nD { r.1 with pre := g.pre A nD }

/-- In all the modes ms, the run leaves only what is made of its words. -/
def leftPasses (p : Program) (U : Setup) (d : Done) (D : Dump) (ms : List Mode) (run : Dump → Run) : Bool :=
  foundOk (fun _ => findLeft p U d (run (forMode D (ms.headD default).1))) fun x =>
    (check p { x.1.job with uses := d.uses.reverse }).any fun r => d.calls r.2 && callsBelow d.fns.size r.2.body && (d.lanes.get d.fns.size).isNone && d.uses.all (·.f != d.fns.size) &&
      ms.all fun m => leftRuns p (extend d r) x (call p U.F (run (forMode D m.1))) m.2

def publics : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18]
def writerPrograms (D : Dump) : List (List Nat) := ((List.range 4).flatMap fun i => (D.pieces i).map (·.1)).eraseDups

end NistP.Small.A64
