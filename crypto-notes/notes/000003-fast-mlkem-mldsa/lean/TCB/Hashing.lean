import TCB.Means
/-! # Contracts of routines, for any round function -/
namespace PQ
open Spec Spec.Keccak

/-- A state, computed from the inputs of a routine. -/
inductive StateTerm where
  | zero
  /-- Lane k is added to the 8 bytes at offset `l[k]` of the inputs, which are joined into one string. -/
  | xor (t : StateTerm) (l : List Nat)
  /-- Lane k is rotated left by `l[k]`. -/
  | rotate (t : StateTerm) (l : List Nat)
  | round (t : StateTerm) (rc : Lane)

def StateTerm.size : StateTerm → Nat
  | .zero => 1
  | .xor t _ | .rotate t _ | .round t _ => t.size + 1

def StateTerm.eval [Perm] (b : Bytes) : StateTerm → State
  | .zero => Keccak.zero
  | .xor t l => (List.range 25).map fun k => (t.eval b).getD k 0 ^^^ (l[k]?.elim 0 fun o => .ofNat 64 (little ((b.drop o).take 8)))
  | .rotate t l => (List.range 25).map fun k => ((t.eval b).getD k 0).rotateLeft (l.getD k 0)
  | .round t rc => Perm.round (t.eval b) rc

/-- The first `n` results are as `μ` says, and the words of the others are the given lanes of states. -/
def Meaning.hashing [Perm] (μ : Meaning) (n : Nat) (l : List (StateTerm × Nat)) : Meaning :=
  { μ with post i o := μ.post i (o.take n) ∧ o.drop n = cut (μ.sig.outSizes.drop n) (l.map fun e => (e.1.eval i.flatten).getD e.2 0) }

/-- Short terms, and few calls of a routine that differ in constant arguments, so that contracts cannot tabulate a function. -/
def Small (g : Sig) (l : List (StateTerm × Nat)) : Prop :=
  let c := g.params.filterMap fun | .const v => some v | _ => none
  c.length ≤ 2 ∧ (∀ v ∈ c, v < 1024) ∧ ∀ e ∈ l, e.1.size ≤ 512

/-- Contracts that do not depend on the round function, and contracts that depend on it through `hashing` alone. -/
structure Routines where
  plain : String → Meaning → Prop
  hashing : String → Meaning → Nat → List (StateTerm × Nat) → Prop
  small : ∀ f μ n l, hashing f μ n l → Small μ.sig l

def Routines.at (R : Routines) (π : Perm) (f : String) (ν : Meaning) : Prop :=
  R.plain f ν ∨ ∃ μ n l, R.hashing f μ n l ∧ ν = μ.hashing n l

end PQ
