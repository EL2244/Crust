import NistP.Edge.Core
/-!
# Constant time, as a statement on a call

The trace of a call (`Event`: the direction of each branch, the locations read and written, the operands of divisions and shifts,
the outcomes of comparisons, the calls) is to be a function of what is public: the pointer arguments, the integer
arguments that are not secret, and the number of blocks in memory; never the contents of memory. This is a statement
about the source text, not about compiled code.
-/
namespace NistP.Edge

/-- In each member of `S`, the functions `far` outside the program keep the number of blocks and the blocks that can't be written, and change only
bytes of the objects of their pointer arguments.  Those named in `fixed` return a value that is a function of their
arguments and the number of blocks in memory (a compiler's choice at a site, say). -/
def Tame (S : Outside → Prop) (far fixed : List String) : Prop :=
  ∀ X, S X → ∀ f ∈ far, ∀ args m v m', X f args m = some (v, m') →
    m'.size = m.size ∧ (∀ b : Nat, m[b]?.any (·.writable) = false → m'[b]? = m[b]?) ∧
    (∀ b o, m'.cell b o ≠ m.cell b o → ∃ p, .ptr p ∈ args ∧ p.blk = b ∧ p.lo ≤ o ∧ o < p.hi) ∧
    (f ∈ fixed → ∀ X', S X' → ∀ m2 v2 m2', m2.size = m.size → X' f args m2 = some (v2, m2') → v2 = v)

/-- The arguments that an observer knows: `unset` in the places `secret`. -/
def publicArgs (secret : List Nat) (args : List Val) : List Val :=
  args.zipIdx.map fun a => if a.2 ∈ secret then .unset else a.1

/-- For every memory in which the program is loaded and whose blocks the pointer arguments name, a call of `f` has
the same trace, whatever the member of `S`, the contents of memory and the integers in the places `secret`; and the only functions outside
the program that it calls are those of `far`. -/
def Quiet (P : Program) (S : Outside → Prop) (f : String) (secret : List Nat) (far : List String) : Prop :=
  ∃ shown : Nat → List Val → List Event, ∀ X, S X → ∀ args m v m' seen, P.Loaded m → (∀ a ∈ args, a.before m.size) →
    Runs P X f args m v m' seen →
      seen = shown m.size (publicArgs secret args) ∧ ∀ g a, Event.call g a ∈ seen → (P.funcs.lookup g).isSome ∨ g ∈ far

end NistP.Edge
