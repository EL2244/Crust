import Isa.Sym.Exec
import NistP.Word.Norm
import NistP.GoSmall.Check.Calls
/-! # What the checks of units share.  Nothing here is trusted: GoSmall/Asm/Lemmas.lean has the proofs. -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

def rsp : Loc := 4
def rbp : Loc := 5
def knownAtom (t : Trie W) : Atom → Option W
  | .c v => some v
  | .n i => t.get i

def knownCat (t : Trie W) : List Slice → Option Nat
  | [] => some 0
  | s :: r => match knownAtom t s.src, knownCat t r with
    | some v, some n => some (v.toNat >>> s.lo % 2 ^ s.len + 2 ^ s.len * n)
    | _, _ => none

/-- The nodes that follow from those in t; all assumptions have to be among them, and hold. -/
def known : List Stmt → Nat → Trie W → Option (Trie W)
  | [], _, t => some t
  | .op o a b c :: r, i, t => match knownAtom t a, knownAtom t b, knownAtom t c with
    | some x, some y, some z => known r (i + 1) (t.set i (o.eval x y z))
    | _, _, _ => known r (i + 1) t
  | .cat l :: r, i, t => match knownCat t l with
    | some n => known r (i + 1) (t.set i (.ofNat 64 n))
    | none => known r (i + 1) t
  | .assert a :: r, i, t => match knownAtom t a with
    | some v => if v = 0 then none else known r i t
    | none => none
  | _, _, _ => none

/-- If input i is v, the assumptions of f hold, and its results from number j on are l. -/
def holdsAt (f : Fn) (i : Nat) (v : W) (j : Nat) (l : List W) : Bool :=
  (known f.body f.nIn (Trie.nil.set i v)).any fun t => ((f.outs.drop j).take l.length).map (knownAtom t) == l.map some

/-- q holds of each element with one of the numbers. -/
def allWith {α β : Type} (q : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | a :: l, k :: r => q a k && allWith q l r
  | _, [] => false

def Unit.job (entry : Nat) (regions : List Region) (pre : List (Place × Val)) (nArg : Nat) (pub : List Nat) (outs : List Place) (path : List Bool) (steps : Nat) : Job :=
  { entry, regions, aligns := [], pre, nArg, pub, outs, steps, uses := [], path }

def closed : Val → Bool
  | .c _ | .ptr .. => true
  | _ => false

def free (c : Contract) (l : Loc) : Bool := c.post.all fun e => e.1 != .reg l
/-- The entries hold after the contract: it says so, or they held before and it leaves the register alone. -/
def gives (c : Contract) (before after : List (Loc × Val)) : Bool :=
  after.all fun e => closed e.2 && (c.post.contains (.reg e.1, e.2) || free c e.1 && before.contains e)

def noAsserts (f : Fn) : Bool := f.body.all fun | .assert _ | .app .. => false | _ => true

/-- The assumptions of f as its results. -/
def conds (f : Fn) : Fn := ⟨f.nIn, f.body, f.body.filterMap fun | .assert a => some a | _ => none⟩
def noApps (f : Fn) : Bool := f.body.all fun | .app .. => false | _ => true
/-- The one assumption is that the top bit of input 0 is `top`. -/
def topRef (n : Nat) (top : Bool) : Fn := ⟨n, [.op (.ext 63 1) (.n 0) (.c 0) (.c 0), .op .eqz (.n n) (.c 0) (.c 0), .op .eqz (.n (n + 1)) (.c 0) (.c 0)], [.n (n + if top then 2 else 1)]⟩
def byTop (f : Fn) (top : Bool) : Bool := noApps f && 0 < f.nIn && sameFn .nil 0 (conds f) (topRef f.nIn top)

/-- The job, with the number of steps that leads to the exit, and what is asked of its contract and function. -/
def runs (p : Program) (j : Nat → Job) (steps : Nat) (exit : Val) (q : Contract → Fn → Bool) : Bool :=
  match check p (j steps) with
  | some (c, f) => c.entry == (j steps).entry && c.regions == (j steps).regions && c.aligns == (j steps).aligns && c.pre == (j steps).pre &&
      c.pub == (j steps).pub && c.exit == exit && q c f
  | none => false

end NistP.GoSmall.Asm
