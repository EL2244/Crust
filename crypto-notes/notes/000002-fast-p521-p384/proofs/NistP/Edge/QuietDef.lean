import NistP.Edge.Core
/-!
# Constant time, as a statement on a call

What a call shows (`Event`: the way of each branch, the places read and written, the operands of divisions and shifts,
the outcomes of comparisons, the calls) is to be a function of what is public: the pointer arguments, the integer
arguments that are not secret, and the number of blocks in memory; never the contents of memory. This says nothing of
what a compiler makes of the text.
-/
namespace NistP.Edge

/-- The functions `far` outside the program keep the number of blocks and the blocks that can't be written, and change only
bytes of the objects of their pointer arguments.  Those named in `fixed` return a value that is a function of their
arguments and the number of blocks in memory (a compiler's choice at a site, say). -/
def Tame (X : Outside) (far fixed : List String) : Prop :=
  ∀ f ∈ far, ∀ args m v m', X f args m = some (v, m') →
    m'.size = m.size ∧ (∀ b : Nat, m[b]?.any (·.writable) = false → m'[b]? = m[b]?) ∧
    (∀ b o, m'.cell b o ≠ m.cell b o → ∃ p, .ptr p ∈ args ∧ p.blk = b ∧ p.lo ≤ o ∧ o < p.hi) ∧
    (f ∈ fixed → ∀ m2 v2 m2', m2.size = m.size → X f args m2 = some (v2, m2') → v2 = v)

/-- The arguments that an observer knows: `unset` in the places `secret`. -/
def publicArgs (secret : List Nat) (args : List Val) : List Val :=
  args.zipIdx.map fun a => if a.2 ∈ secret then .unset else a.1

/-- For every memory in which the program is loaded and whose blocks the pointer arguments name, a call of `f` shows
the same, whatever the contents of memory and the integers in the places `secret`; and the only functions outside
the program that it calls are those of `far`. -/
def Quiet (P : Program) (X : Outside) (f : String) (secret : List Nat) (far : List String) : Prop :=
  ∃ shown : Nat → List Val → List Event, ∀ args m v m' seen, P.Loaded m → (∀ a ∈ args, a.before m.size) →
    Runs P X f args m v m' seen →
      seen = shown m.size (publicArgs secret args) ∧ ∀ g a, Event.call g a ∈ seen → (P.funcs.lookup g).isSome ∨ g ∈ far

/-- The same, but that the `n` bytes at `off` from argument `i` are public too; the objects of the other arguments don't hold them. -/
def QuietBut (P : Program) (X : Outside) (f : String) (secret : List Nat) (far : List String) (i off n : Nat) : Prop :=
  ∃ shown : Nat → List Val → List Cell → List Event, ∀ args m v m' seen p, P.Loaded m → (∀ a ∈ args, a.before m.size) →
    args[i]? = some (.ptr p) → (∀ j q, j ≠ i → args[j]? = some (.ptr q) → q.blk ≠ p.blk ∨ q.hi ≤ p.off + off ∨ p.off + off + n ≤ q.lo) →
    Runs P X f args m v m' seen →
      seen = shown m.size (publicArgs secret args) (m.read { p with off := p.off + off } n) ∧
        ∀ g a, Event.call g a ∈ seen → (P.funcs.lookup g).isSome ∨ g ∈ far

/-- The program with a function of one argument replaced by one that returns the argument. -/
def Program.passing (P : Program) (f : String) : Program :=
  { P with funcs := P.funcs.map fun x => if x.1 = f then (f, ⟨1, 1, .ret (.get 0)⟩) else x }

end NistP.Edge
