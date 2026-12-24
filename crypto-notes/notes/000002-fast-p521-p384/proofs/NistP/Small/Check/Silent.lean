import NistP.Small.Check.Judge
import NistP.Small.Check.Expect
import NistP.Small.Check.Refs
import NistP.Small.Check.Split
import NistP.Small.Check.X86Call
import NistP.Small.Check.Early
import NistP.Small.Check.Wipe
import NistP.Small.Check.X86Inv
/-!
# What a run on public data leaves in the memory

The first definition is part of the statements.  The checks give the units and the call more results: all that they write off the stack (proved in Small/Settle.lean).
-/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- A word of the memory, before and after, is a result, a constant, an address, or a word that the call was given: nothing of the caller's registers or stack. -/
def Call.settles (g : Call) (nD : Nat) (c : Contract) : Bool :=
  (c.pre ++ c.post).all fun
    | (.cell b _, v) => b != nD + 2 || match v with | .any => false | .inp i | .low i _ => i < g.nArg | _ => true
    | _ => true

/-! ## Searches -/

/-- The words off the stack, and the registers among regs, that the job changes and of which its contract keeps silent; whether they are made of its inputs. -/
def silent (p : Program) (j : Job) (regs : List Loc := []) (sp : Loc := 4) : List (Place × Bool) := Id.run do
  let some S0 := j.init p | return []
  let some (S, G) := runG (j.cfg p) j.steps S0 (.init j S0) | return []
  let some (c, _) := j.finishG (S, G) | return []
  let stack := match S.regs.get sp with | some (.p b _) => some b | _ => none
  return (c.post.filter fun e => e.2 == .any && match e.1 with | .cell b _ => some b != stack | .reg l => regs.contains l).map fun e => (e.1, (outAtoms S [e.1] S.B).isSome)

def more (p : Program) (j : Job) (regs : List Loc := []) (sp : Loc := 4) : Job := { j with outs := j.outs ++ ((silent p j regs sp).filter (·.2)).map (·.1) }

/-- With further inputs, public if all are -/
def given (j : Job) (l : List Place) : Job :=
  { j with pub := if j.pub.isEmpty then [] else List.range (j.nArg + l.length), pre := (j.pre.filter (!l.contains ·.1)).map (fun | (pl, .inp i) => (pl, .inp (if i < j.nArg then i else i + l.length)) | e => e) ++ l.zipIdx.map fun e => (e.1, .inp (j.nArg + e.2)), nArg := j.nArg + l.length }

/-- The job with all that it writes as results, and with the inputs that these need. -/
def widen (p : Program) (regs : List Loc) (j : Job) (sp : Loc := 4) (spare : List Loc := (grid 32 8).map fun x => Loc.v x.1 x.2) : Job := Id.run do
  if (silent p j regs sp).all (·.2) then return more p j regs sp
  let stack := match j.pre.lookup (.reg sp) with | some (.ptr b _) => some b | _ => none
  let l := ((j.regions.filter (some ·.base != stack)).flatMap (fun (r : Region) => (List.range' (r.lo / 8) ((r.hi + 7) / 8 - r.lo / 8)).map (Place.cell r.base)) ++ spare.map Place.reg).eraseDups.filter fun x =>
    match j.pre.lookup x with | none => true | some (.inp i) => j.nArg ≤ i | _ => false
  let some (c, f) := check p (more p (given j l) regs sp) | return j
  let some f := flatten .nil 0 f | return j
  let used := Std.HashSet.ofList ((f.outs ++ f.body.flatMap (·.atoms)).filterMap fun | Atom.n i => some i | _ => none)
  let only (used : Nat → Bool) := more p (given j ((l.zipIdx.filter fun e => used (j.nArg + e.2)).map (·.1))) regs sp
  let copied := (silent p (only used.contains) regs sp).filterMap fun x => match c.post.lookup x.1 with | some (.inp i) => some i | _ => none      -- words that pass through unchanged
  return only fun i => used.contains i || copied.contains i

abbrev Wide (J : Type) := List (Job × List Nat × Nat × J)

/-- The judge after k further inputs behind the first n: the results of parts are numbered behind the inputs. -/
class Moves (J : Type) where moved (n k : Nat) : J → J
instance : Moves Judge where moved n k
  | .chain parts picks lanes => let far (i : Nat) := if i < n then i else i + k; .chain (parts.map fun x => { x with args := x.args.map far }) (picks.map far) lanes
  | j => j
instance {B : Type} : Moves (Judge ⊕ B) where moved n k := .map (Moves.moved n k) id

/-- The units, each with the number of the results that its judge knows. -/
def widenAll {J : Type} [Moves J] (p : Program) (l : List (Job × List Nat × J)) : Wide J :=
  let step (regs : List Loc) := (l.map fun u => Task.spawn fun _ => widen p regs u.1).map Task.get
  let taken (w : List Job) := ((w.zip l).flatMap fun x => x.1.pre.filterMap fun | (.reg r, .inp i) => if x.2.1.nArg ≤ i ∧ (i < x.1.nArg ∨ Loc.v 0 0 ≤ r ∧ r ≤ Loc.v 31 7) then some r else none | _ => none).eraseDups
  let w := step (taken (step (taken (step []))))
  (w.zip l).map fun x => (x.1, x.2.2.1, x.2.1.outs.length, Moves.moved x.2.1.nArg (x.1.nArg - x.2.1.nArg) x.2.2.2)

/-! ## Units -/

/-- The judge sees the first results. -/
def firstTest {J : Type} (test : J → Trie Fn → Fn → Option (List Lane × Fn)) (j : Nat × J) (t : Trie Fn) (f : Fn) : Option (List Lane × Fn) :=
  if j.1 ≤ f.outs.length then (test j.2 t (f.pick (List.range j.1))).map fun r => (r.1.filter (·.outs.all (·.below j.1)), f) else none

/-- The whole call, with the cells l of the memory as further results. -/
def Done.leaves (d : Done) (p : Program) (A : Abi) (g : Call) (l : List Nat) (steps : Nat) (f : Fn) : Bool :=
  let nD := p.data.length
  (check p { g.job A nD steps d.uses.reverse with outs := g.outs A nD ++ l.map (.cell (nD + 2)) }).any fun r =>
    r.2 = f && d.calls r.2 && g.opens A nD r.1 && g.returns A nD r.1 && r.2.nIn == g.nArg && g.settles nD r.1

namespace Inv

/-- One pass of an inversion with more results: its number in the table and its width there, its contract and its function. -/
structure Pass where
  id : Nat
  width : Nat
  c : Contract
  f : Fn
  deriving Inhabited

def Pass.use (k : Pass) (t : Table) : Use := ⟨t.length, k.c, k.f.nIn, k.f.outs.length⟩
def Pass.first (k : Pass) (t : Table) : Fn := ⟨k.f.nIn, [.app t.length (nodes 0 k.f.nIn) k.f.outs.length], nodes k.f.nIn k.width⟩

def Pass.ok (k : Pass) (p : Program) (t : Table) (j : Job) (stop : Nat) : Bool :=
  k.width ≤ k.f.outs.length && callsBelow 0 k.f.body && SmallBase.Asm.noAsserts k.f && (t.getD k.id none).any (alike (but t []) 8 (k.f.pick (List.range k.width))) &&
    along p j [] (some stop) fun r => r.1 == k.c && r.2 = k.f

/-- As early, with the results of j from the tenth on as they come. -/
def settled (p : Program) (t : Table) (q : Ids) (N : Nat) (j : Job) (k : Pass) (c : Contract) : Bool :=
  c.pub == List.range j.nArg && 9 ≤ j.nArg && (paths N).all fun x => along p j ((pathOf x).map (· != q.flip)) none (us := [k.use t]) fun y =>
    { y.1 with post := c.post } == c && y.1.coarser c.post && y.2.nIn == j.nArg && 9 ≤ y.2.outs.length && covers ((but t []).set k.id (k.first t)) 8 (pathFn q j.nArg x.1 x.2) (y.2.pick (List.range 9))

/-- The same without a unit for the passes, up to stop. -/
def left (p : Program) (t : Table) (q : Ids) (N : Nat) (j : Job) (stop : Option Nat) (c : Contract) : Bool :=
  c.pub == List.range j.nArg && 9 ≤ j.nArg && (paths N).all fun x => along p j ((pathOf x).map (· != q.flip)) stop fun y =>
    { y.1 with post := c.post } == c && y.1.coarser c.post && y.2.nIn == j.nArg && 9 ≤ y.2.outs.length && covers (but t []) 8 (pathFn q j.nArg x.1 x.2) (y.2.pick (List.range 9))

def Pass.find (p : Program) (id : Nat) (j : Job) (stop : Nat) : Job × Pass :=
  let j' := more p { j with steps := SmallBase.Asm.stepsTo p j (.code stop) 1000000 }
  let r := (check p j').getD default
  (j', ⟨id, j.outs.length, r.1, r.2⟩)

/-- The further inputs and results that the paths of the job need, and its contract (a search). -/
def settle (p : Program) (t : Table) (q : Ids) (N : Nat) (j : Job) (k : Pass) : List Place × List Place × Contract :=
  let a := { j with path := (earlyPaths q N).headD [], uses := [k.use t] }
  let part := ((silent p { a with steps := SmallBase.Asm.stepsTo p a (.inp j.nArg) 1000000 }).filter (!·.2)).map (·.1)      -- words that are written in part
  let l := (common p j (earlyPaths q N) none [k.use t]).post.filterMap fun | (.cell b i, .any) => some (Place.cell b i) | _ => none
  (part, l, common p { given j part with outs := j.outs ++ l } (earlyPaths q N) none [k.use t])

end Inv

end NistP.Small
