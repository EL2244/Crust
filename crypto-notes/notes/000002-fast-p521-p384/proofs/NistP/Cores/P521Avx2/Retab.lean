import NistP.Cores.P521Avx2.Narrow
/-!
# Choices by a digit

A node that depends on one word of five bits only is given by a table.  A choice whose index is such a node is
rewritten as a choice by the word itself, and a choice by a condition that is never zero as its first value.  The function stays the same (`RetabSound.lean`).
-/
namespace NistP.Halves
open Isa Isa.Sym

/-- The value depends on node `m` only, a word below 32, and is the entry of `tab` at that word. -/
structure Dep where
  m : Nat
  tab : List W
  deriving Inhabited

def digitsUpTo32 : List Nat := List.range 32

/-- The digit on which all atoms depend. -/
def common (d : Trie Dep) : List Atom → Option Nat → Option Nat
  | [], m => m
  | .c _ :: r, m => common d r m
  | .n k :: r, m =>
    match d.get k, m with
    | some x, none => common d r (some x.m)
    | some x, some y => if x.m = y then common d r m else none
    | none, _ => none

def valueAt (d : Trie Dep) (v : Nat) (k : Nat) : W := ((d.get k).getD default).tab.getD v 0

def pureVal (σ : Nat → W) : Stmt → W
  | .op o a b c => o.eval (a.eval σ) (b.eval σ) (c.eval σ)
  | .cat l => catEval σ l
  | .sel x alts => (alts.getD (x.eval σ).toNat (.c 0)).eval σ
  | _ => 0

def isDigit : List Slice → Bool
  | [⟨_, _, 4⟩, ⟨.c v, 0, _⟩] => v == 1
  | l => bits l == 5

def retabStmt (d : Trie Dep) (i : Nat) (s : Stmt) : Stmt × Option Dep :=
  match s with
  | .app .. | .assert _ => (s, none)
  | _ =>
    match common d s.atoms none with
    | some m => (s, some ⟨m, digitsUpTo32.map fun v => pureVal (valueAt d v) s⟩)
    | none =>
      match s with
      | .cat l => (s, if isDigit l then some ⟨i, digitsUpTo32.map (BitVec.ofNat 64)⟩ else none)
      | .sel (.n k) alts =>
        match d.get k with
        | some x => (.sel (.n x.m) (digitsUpTo32.map fun v => alts.getD (x.tab.getD v 0).toNat (.c 0)), none)
        | none => (s, none)
      | .op .mux (.n k) b _ => (if (d.get k).any fun x => digitsUpTo32.all (x.tab.getD · 0 != 0) then .cat [⟨b, 0, 64⟩] else s, none)
      | _ => (s, none)

def retabBody : List Stmt → Trie Dep → Nat → List Stmt → List Stmt
  | [], _, _, acc => acc.reverse
  | s :: r, d, i, acc =>
    let t := retabStmt d i s
    retabBody r (match t.2 with | some k => d.set i k | none => d) (i + s.width) (t.1 :: acc)

def retab (f : Fn) : Option Fn :=
  let b := retabBody f.body .nil f.nIn []
  bif wfBody f.nIn f.body && wfBody f.nIn b && (f.outs.all (·.lt (f.nIn + width f.body))) then
    Word.flatten .nil 0 ⟨f.nIn, b, f.outs⟩ else none

end NistP.Halves
