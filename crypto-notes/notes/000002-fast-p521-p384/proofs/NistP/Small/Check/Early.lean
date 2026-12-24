import NistP.Small.Check.Inverse
import NistP.Small.Check.Net
import Isa.Found
import NistP.Word.Covers
import NistP.Word.Table
import Isa.Sym.ValidLemmas
import NistP.SmallBase.Check.Blocks
/-! # INVERT as a unit that is proved apart, with all passes (batches of divsteps) or with the exit at g = 0 (checks; proved in Small/Early.lean) -/
namespace NistP.Small.Inv
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- The numbers of the parts.  w: the words of the state; high: h words from the input, which test sees after the state; test: the condition of the exit;
tail follows the exit, and over the last test if that fails. -/
structure Ids where
  (w h start pass tail over high test : Nat)
  flip : Bool := false      -- test is the condition to go on

/-- Passes from the state at s on, with the next node i: t tests that fail, then one that holds if exit. -/
def rounds (q : Ids) (h : Nat) (exit : Bool) : Nat → Nat → Nat → List Stmt × Nat × Nat
  | 0, s, i => ([], s, i)
  | t + 1, s, i =>
    let w := q.w
    let a := [Stmt.app q.pass (nodes s w) w, .app q.test (nodes i w ++ nodes h q.h) 1, .op .eqz (.n (i + w)) (.c 0) (.c 0)]
    if t = 0 ∧ exit then (a ++ [.assert (.n (if q.flip then i + w + 1 else i + w))], i, i + w + 2) else
      let r := rounds q h exit t i (i + w + 2)
      (a ++ [.assert (.n (if q.flip then i + w else i + w + 1))] ++ r.1, r.2)

/-- The run with t passes, on nIn ≥ 9 inputs. -/
def pathFn (q : Ids) (nIn t : Nat) (exit : Bool) : Fn :=
  let w := q.w
  let r := rounds q (nIn + w) exit t nIn (nIn + w + q.h)
  ⟨nIn, [.app q.start (nodes 0 9) w, .app q.high (nodes 0 9) q.h] ++ r.1 ++ [.app (if exit then q.tail else q.over) (nodes r.2.1 w) 9], nodes r.2.2 9⟩

def widen (f nIn : Nat) : Fn := ⟨nIn, [.app f (nodes 0 9) 9], nodes nIn 9⟩

/-- q holds of the run along the path up to stop, or to the return. -/
def along (p : Program) (j : Job) (path : List Bool) (stop : Option Nat) (q : Contract × Fn → Bool) (us : List Use := []) : Bool :=
  let j := { j with path, uses := us }
  foundOk (fun _ => SmallBase.Asm.stepsTo p j (stop.elim (.inp j.nArg) .code) 1000000) fun steps => (check p { j with steps }).any q

def paths (N : Nat) : List (Nat × Bool) := (List.range N).map (· + 1, true) ++ [(N, false)]
def pathOf (x : Nat × Bool) : List Bool := if x.2 then .replicate (x.1 - 1) false ++ [true] else .replicate x.1 false

def tableOk (t : Table) : Bool := wfTable 0 t && t.noAssert && t.all (·.isSome)

/-- The table without the functions of the units that are applied -/
def but (t : Table) (us : List Use) : Trie Fn := pickTable (fun i => us.all (·.f != i)) t 0

/-- c is the contract of the code, which computes the function inv of the table. -/
def whole (p : Program) (t : Table) (inv : Nat) (j : Job) (c : Contract) (us : List Use := []) : Bool := along p j [] none (us := us) fun r =>
  r.1 == c && r.2.body.all (fun | .assert _ => false | _ => true) && r.2.nIn == j.nArg && sameFn (but t us) 8 r.2 (widen inv j.nArg)

/-- c is a contract of the code, and each of its paths is that of pathFn. -/
def early (p : Program) (t : Table) (q : Ids) (N : Nat) (j : Job) (stop : Option Nat) (c : Contract) (us : List Use := []) : Bool :=
  c.pub == List.range j.nArg && 9 ≤ j.nArg && (paths N).all fun x => along p j ((pathOf x).map (· != q.flip)) stop (us := us) fun y =>
    { y.1 with post := c.post } == c && y.1.coarser c.post && covers (but t us) 8 (pathFn q j.nArg x.1 x.2) y.2

/-- The bits m of the only input are zero, or not. -/
def bitsFn (m : W) (zero : Bool) : Fn :=
  ⟨1, [.op .and (.n 0) (.c m) (.c 0), .op .eqz (.n 1) (.c 0) (.c 0)] ++ if zero then [.assert (.n 2)] else [.op .eqz (.n 2) (.c 0) (.c 0), .assert (.n 3)], []⟩

/-- c is a contract of code without results that jumps if these bits of its input, which is public, are zero. -/
def skips (p : Program) (m : W) (j : Job) (stop : Nat) (c : Contract) : Bool :=
  c.pub == [0] && [true, false].all fun b => along p j [b] stop fun y => { y.1 with post := c.post } == c && y.1.coarser c.post && covers .nil 0 (bitsFn m b) y.2

/-- c is a contract of code without inputs and results, wherever its base b, a multiple of 16, lies in a cache line. -/
def lined (p : Program) (b : Nat) (j : Job) (stop : Nat) (c : Contract) : Bool :=
  c.aligns == [(b, 16, 0)] && [0, 16, 32, 48].all fun r => along p { j with aligns := [(b, 64, r)] } [] stop fun y =>
    { y.1 with post := c.post } == { c with aligns := [(b, 64, r)] } && y.1.coarser c.post && covers .nil 0 ⟨0, [], []⟩ y.2

/-- What the contracts of all the paths say (a search). -/
def common (p : Program) (j : Job) (paths : List (List Bool)) (stop : Option Nat) (us : List Use := []) : Contract :=
  let l := paths.filterMap fun path =>
    let j := { j with path, uses := us }
    (check p { j with steps := SmallBase.Asm.stepsTo p j (stop.elim (.inp j.nArg) .code) 1000000 }).map (·.1)
  let c := l.headD default
  { c with post := ((l.flatMap (·.post)).map (·.1)).eraseDups.map fun pl =>
      (pl, match c.post.lookup pl with | some v => if l.all (·.post.lookup pl == some v) then v else .any | none => .any) }
def earlyPaths (q : Ids) (N : Nat) : List (List Bool) := (paths N).map fun x => (pathOf x).map (· != q.flip)

end NistP.Small.Inv
