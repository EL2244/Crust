import NistP.Small.Check.Silent
import NistP.Small.Check.X86
import NistP.Small.Check.Invert52
/-! # What a run on public data leaves in the memory, on x86-64 (checks) -/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

namespace X86
open Inv

/-- An instruction INVERT on public data with its constants, the further results of a pass, the further inputs and results of the whole, and their contracts -/
structure Settles where
  x : List Nat × Nat
  more : List Place
  pass : Pass
  takes : List Place
  left : List Place
  c : Contract
  deriving Inhabited

def Settles.ready (s : Settles) : Ready := { Inverts.ready (s.x, s.c) with nArg := 10 + s.takes.length, nOut := 9 + s.left.length }

/-- The job of a pass, where it stops, its number, the job of the whole, the parts, the passes; with IFMA in 256 bits, or in 128 (true) -/
def Settles.how (x : List Nat × Nat) (p : Program) (ifma : Option Bool) : Job × Nat × Nat × Job × Ids × Nat :=
  let (i, m) := (decode x.2, (x.1.drop (decode x.2).b).take 40)
  if let some n := ifma then (Inv52.passJob p n, Inv52.stop p n, (Inv52.use n default).f, Inv52.job p n x.2 m, Inv52.ids (Inv52.base x.2), Inv52.passes x.2)
  else (groupJob p (modulus x.1 x.2), groupEnd p, if i.b = 0 then 20 else 22, invertJob p x.2 m, ids (if i.b = 0 then 23 else 30), groups x.2 - 1)

def Settles.ok (p : Program) (t : Table) (c : Params) (N : Nat) (ifma : Option Bool) (s : Settles) : Bool :=
  let (a, stop, id, j, q, n) := Settles.how s.x p ifma
  modulus s.x.1 s.x.2 == (if (decode s.x.2).b = 0 then c.p else c.n) && n == N && s.pass.id == id && s.pass.ok p t { a with outs := a.outs ++ s.more } stop &&
    settled p t q n { given j s.takes with outs := j.outs ++ s.left } s.pass s.c

def Settles.find (p : Program) (t : Table) (ifma : Option Bool) (x : List Nat × Nat) : Settles :=
  let (a, stop, id, j, q, n) := Settles.how x p ifma
  let k := Pass.find p id a stop
  let r := settle p t q n j k.2
  ⟨x, k.1.outs.drop a.outs.length, k.2, r.1, r.2.1, r.2.2⟩

/-- The INVERTs that the machine may run as one -/
def pairWords (l : List Run) : List (List Nat × Nat × Nat) :=
  (l.flatMap fun r => let w := decodeWords r.prog; ((w.zip w.tail).filter fun x => Inv52.paired x.1 x.2).map ((r.consts.take 80).map (·.2), ·)).eraseDups

/-- The instructions DIVIDE (33) or PAIR (34) of all programs -/
def divisions (code : Nat) (l : List Dump) : List (List Nat × Nat) := (l.flatMap fun D => ((D.programs.flatMap decodeWords).filter (· % 256 == code)).map (D.constants.take 80, ·)).eraseDups

def wideUnits (p : Program) (F : Field) (q n : Nat) (t : List (Option Fn)) (rs : List Ready) (l : Wide Judge) : Option Done :=
  (Done.start (F.fns q n t) rs).units (firstTest (F.test q n t)) p l

/-- The cells of the memory that become results, and the function of the call with them (a search). -/
def leftOf (p : Program) (d : Done) (g : Call) : List Nat × Fn :=
  let l := (silent p (g.job sysV p.data.length (stepsIn p d g) d.uses.reverse)).filterMap fun | (.cell b k, _) => if b = p.data.length + 2 then some k else none | _ => none
  (l, fnOf p d { g with memOut := g.memOut ++ l })

/-- The call computes f, whose last results are the cells l, and leaves nothing else. -/
def leavesOk (p : Program) (d : Done) (g : Call) (x : List Nat × Fn) : Bool :=
  foundOk (fun _ => stepsIn p d g) fun n => d.leaves p sysV g x.1 n x.2

def settledOk (p : Program) (F : Field) (le : Nat → Nat → Bool) (d : Done) (D : Dump) (x : List Nat × Nat) : Bool :=
  foundOk (fun _ => leftOf p d (call p F ((D.paced (x.1.headD 0)).run x.2))) fun f =>
    !(D.run x.2).secret && D.judged x.2 le d.means f.2 (F.lanes == 0) && (F.tried x.1).all fun v => leavesOk p d (call p F ((D.paced v).run x.2)) f

def settledFns (p : Program) (F : Field) (d : Done) (D : Dump) (i : Nat) : List (List Nat × List Nat × Fn) := ((D.pieces i).map (·.1)).eraseDups.map fun l => (l, leftOf p d (call p F (writerRun D l)))
def plainFns (l : List (List Nat × List Nat × Fn)) : List (List Nat × Fn) := l.map fun y => (y.1, y.2.2)

def settledWriterOk (p : Program) (F : Field) (le : Nat → Nat → Bool) (d : Done) (D : Dump) (x : List Nat × Nat) : Bool :=
  foundOk (fun _ => settledFns p F d (D.paced (x.1.headD 0)) x.2) fun l => x.2 < 4 && x.1 ≠ [] && (D.pieces x.2).all (fun y => ((plainFns l).lookup y.1).isSome) &&
    (l.all fun y => (F.tried x.1).all fun v => leavesOk p d (call p F (writerRun (D.paced v) y.1)) y.2) &&
    flowCheck le rawBase (state D).length writerGiven (carry F D) (writerSteps d D x.2 (plainFns l)) noNeed (Expect.writer · D.consts x.2) &&
    flowCheck le rawBase (state D).length writerGiven (carry F D) ((writerSteps d D x.2 (plainFns l)).take 1) noNeed Expect.onCurve

end X86
end NistP.Small
