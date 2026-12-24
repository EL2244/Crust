import NistP.Small.Check.Call
import NistP.Small.Check.Net
import NistP.Small.Check.Sums
import NistP.Word.Table
import Isa.Sym.Infer
/-!
# Units and the whole call

A plan has base functions (numbers 0, 1, ..), then units: pieces of code that are run once and applied by their contracts.  A judge says which
lanes the function of a unit means.  Not trusted: Small/Plan.lean.
-/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- A call of a base function on inputs. -/
structure Part where
  base : Nat
  args : List Nat
  width : Nat
  deriving Repr, Inhabited

def wrapBody : List Part → List Stmt := List.map fun x => .app x.base (x.args.map .n) x.width
/-- The results of the parts, one after the other. -/
def wrapFn (nIn : Nat) (l : List Part) : Fn := ⟨nIn, wrapBody l, (List.range (l.map (·.width)).sum).map fun j => .n (nIn + j)⟩

def Arg.move (a : List Nat) : Arg → Arg
  | .elem c pos => .elem c (pos.map (a.getD · 0))
  | .data k pos => .data k (pos.map (a.getD · 0))
  | .bits pos lo len => .bits (a.getD pos 0) lo len
  | .const n => .const n
def Arg.below (n : Nat) : Arg → Bool
  | .elem _ pos | .data _ pos => pos.all (· < n)
  | .bits pos .. => pos < n
  | .const _ => true
def Out.move (k : Nat) : Out → Out
  | .elem c pos e => .elem c (pos.map (k + ·)) e
  | .data c pos j => .data c (pos.map (k + ·)) j
  | .fields pos l => .fields (k + pos) l
def Out.below (n : Nat) : Out → Bool
  | .elem _ pos _ | .data _ pos _ => pos.all (· < n)
  | .fields pos _ => pos < n

def wrapLanes (base : Nat → List Lane) : Nat → List Part → List Lane
  | _, [] => []
  | k, x :: r => ((base x.base).filter fun L => L.ins.all (·.below x.args.length) && L.outs.all (·.below x.width) && L.fixed.all (·.1 < x.args.length)).map
      (fun L => ⟨L.name, L.ins.map (·.move x.args), L.outs.map (·.move k), L.fixed.map fun e => (x.args.getD e.1 0, e.2)⟩) ++ wrapLanes base (k + x.width) r

def without (t : Trie Fn) (all : Nat) (keep : List Nat) : Trie Fn :=
  (List.range all).foldl (fun u i => match t.get i with | some f => if keep.contains i then u else u.set i f | none => u) .nil

/-- The function is the parts, once the functions of t below all but those in keep are inlined; widths are those of the bases. -/
def wrapTest (width : Nat → Nat) (base : Nat → List Lane) (t : Trie Fn) (all : Nat) (keep : List Nat) (parts : List Part) (f : Fn) : Option (List Lane × Fn) :=
  if parts.all (fun x => x.width == width x.base && x.args.all (· < f.nIn)) && alike (without t all keep) 8 f (wrapFn f.nIn parts) then
    some (wrapLanes base 0 parts, wrapFn f.nIn parts)
  else none

structure Done where
  uses : List Use := []
  fns : Array Fn              -- the bases, then what the units compute
  same : Trie Fn              -- functions equal to these
  lanes : Trie (Nat × List Lane) := .nil
  opened : List Nat := []     -- the numbers of units that are proved apart

/-- A unit that is proved apart. -/
structure Ready where
  c : Contract
  nArg : Nat
  nOut : Nat
  lanes : List Lane
  deriving Inhabited

def Done.ready (d : Done) (r : Ready) : Done :=
  ⟨⟨d.fns.size, r.c, r.nArg, r.nOut⟩ :: d.uses, d.fns.push default, d.same, d.lanes.set d.fns.size (r.nOut, r.lanes), d.fns.size :: d.opened⟩

def Done.start (bases : List Fn) (rs : List Ready := []) : Done := rs.foldl Done.ready { fns := bases.toArray, same := Trie.ofList bases }

section
variable {J : Type} (test : J → Trie Fn → Fn → Option (List Lane × Fn)) (p : Program)

/-- A unit may apply the earlier ones that it names by the numbers of their functions. -/
def Done.unit (d : Done) (u : Job × List Nat × J) : Option Done :=
  match check p { u.1 with uses := d.uses.filter (u.2.1.contains ·.f) } with
  | none => none
  | some (c, f) =>
    match test u.2.2 d.same f with
    | none => none
    | some (l, g) => some ⟨⟨d.fns.size, c, f.nIn, f.outs.length⟩ :: d.uses, d.fns.push f, d.same.set d.fns.size g, d.lanes.set d.fns.size (f.outs.length, l), d.opened⟩

def Done.units : List (Job × List Nat × J) → Done → Option Done
  | [], d => some d
  | u :: r, d => (d.unit test p u).bind (Done.units r)
end

/-- Without the units that give no result, such as the constant zero of the runs on secrets -/
def Done.plain (d : Done) : Done := { d with uses := d.uses.filter (0 < ·.nOut) }

def Done.means (d : Done) (f : Nat) : List Lane := ((d.lanes.get f).map (·.2)).getD []
def Done.table (d : Done) : Table := d.fns.toList.zipIdx.map fun e => if d.opened.contains e.2 then none else some e.1
def Done.ok (d : Done) : Bool := wfTable 0 d.table && d.table.noAssert
/-- No assertions, and calls of units with all their results. -/
def Done.calls (d : Done) (f : Fn) : Bool :=
  f.body.all fun | .app g _ k => (d.lanes.get g).all (·.1 == k) && g < d.fns.size | .assert _ => false | _ => true

/-- The whole call: its contract and function. -/
def Done.whole (d : Done) (p : Program) (A : Abi) (g : Call) (steps : Nat) : Option (Contract × Fn) :=
  match check p (g.job A p.data.length steps d.uses.reverse) with
  | some (c, f) => if d.calls f && g.opens A p.data.length c && g.returns A p.data.length c then some (c, f) else none
  | none => none

/-! ## Finding the units (a search) -/

/-- The input that the contract takes from the word at a register plus a displacement. -/
def inputAt (c : Contract) (r : Loc) (disp : Int) : Option Nat := do
  let .ptr b o ← c.pre.lookup (.reg r) | none
  let .inp i ← c.pre.lookup (.cell b ((o + BitVec.ofInt 64 disp).toNat / 8)) | none
  pure i

def inputIn (c : Contract) (r : Loc) : Option Nat := do
  let .inp i ← c.pre.lookup (.reg r) | none
  pure i

/-- What is known of the state, as hints: constants and pointers in registers and on the stack, and the cells named.
The registers own get bases of their own (one for equal pointers). -/
def hints (nD : Nat) (S : St) (own drop : List Loc) (stack : List Nat) (cells : List Nat) : Contract :=
  let ptrs := (own.filterMap S.regs.get).eraseDups
  let val (mine : Bool) : SV → Option Val
    | .c v => some (.c v)
    | .code j => some (.code j)
    | .p b o => if mine then some (.ptr (nD + 7 + ptrs.idxOf (.p b o)) 0) else some (.ptr b o)
    | _ => none
  { (default : Contract) with
    pre := ((List.range Loc.count).filter (!drop.contains ·)).filterMap (fun l => ((S.regs.get l).bind (val (own.contains l))).map (.reg l, ·)) ++
      stack.filterMap (fun k => ((S.mem.getCell nD k).bind fun | .p b o => some (.ptr b o) | _ => none).map (.cell nD k, ·)) ++
      cells.filterMap fun k => ((S.mem.getCell (nD + 2) k).bind (val false)).map (.cell (nD + 2) k, ·) }

/-- Runs the whole call.  At an instruction for which rule has a request and no contract fits, a unit is added (after the units that it needs). -/
partial def discover {J : Type} (p : Program) (first : Nat) (j : Job) (exit : Val)
    (rule : Nat → St → List Use → Option (Except String (List (Found × List Nat × J))))
    (known : Array (Job × List Nat × J × Use)) (ready : List Use := []) (keep : Use → Bool := fun _ => true) (key : Option (St → List Nat) := none) : Except String (Nat × Array (Job × List Nat × J × Use)) := do
  let mut known := known
  let mut idle : Std.HashSet (List Nat) := {}      -- where rule has asked for nothing, with what key shows of the state
  let mut g := Job.cfg p { j with uses := ready ++ (known.toList.map fun (k : Job × List Nat × J × Use) => k.2.2.2).filter keep }
  let some S0 := j.init p | throw "start"
  let mut (S, G) := (S0, Guard.init j S0)
  let mut n := 0
  while toVal j.nArg S.rip != exit do
    let .code i := S.rip | throw s!"step {n}: not at an instruction"
    let seen := key.map (i :: · S)
    if !seen.any idle.contains && ((g.uses.get i).bind (pickAt g S)).isNone then
      if let some r := rule i S (known.toList.map (fun (k : Job × List Nat × J × Use) => k.2.2.2)) then
        for (x, us, jd) in ← r.mapError (s!"step {n}, {((where_ p i).replace "\n" "").take 200}: " ++ ·) do
          known := known.push (x.job, us, jd, ⟨first + known.size, x.c, x.fn.nIn, x.fn.outs.length⟩)
        g := { g with uses := usesTrie (ready ++ (known.toList.map fun (k : Job × List Nat × J × Use) => k.2.2.2).filter keep) }
        if ((g.uses.get i).bind (pickAt g S)).isNone then throw s!"step {n}, {((where_ p i).replace "\n" "").take 200}: the new contract does not fit"
      else if let some k := seen then idle := idle.insert k
    let some x := stepG g S G | throw s!"step {n}: refused at {((where_ p i).replace "\n" "").take 200}"
    (S, G) := x
    n := n + 1
  return (n, known)

end NistP.Small
