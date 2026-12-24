import NistP.Edge.Sym.Rel
/-! # The form of the statements on word code -/
namespace NistP.SmallBase.Words
open Isa NistP.Edge NistP.Edge.Sym

/-- A call of `u.name` on objects of the sizes `u.objs` (one object may be given for several parameters; those that are written overlap
no other, unless `u.over`) ends if the words that are read meet `Q`, and writes the objects marked and nothing else.  The words `x` that are read, in the order of the
parameters, and the words `y` that are written, followed by the value if there is one, are related by `R`. -/
def ActsOn (P : Program) (u : Sum) (Q : List W → Prop) (R : List W → List W → Prop) : Prop :=
  ∀ X m args x, P.Loaded m → Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) → Q x →
    Call P X u.name args m fun v m' => m'.size = m.size ∧ Frame m m' (Outside' u args) ∧
      ∃ y, R x (y ++ if u.ret then [BitVec.ofNat 64 (v.nat.getD 0)] else []) ∧
        Ins m' u.objs (writtenVals u.params args).1 (writtenVals u.params args).2 y ∧
        (if u.ret then ∃ w : W, v = .int w.toNat else v = .unset)

def Acts (P : Program) (u : Sum) : (List W → List W → Prop) → Prop := ActsOn P u fun _ => True

/-- The number with these limbs of `b` bits, the lowest first. -/
def val (b : Nat) : List W → Nat
  | [] => 0
  | w :: r => w.toNat + 2 ^ b * val b r

end NistP.SmallBase.Words
