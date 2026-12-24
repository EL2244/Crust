import NistP.Models.Link.Rule
import NistP.Scalar.Comb
import NistP.Formulas.Repr
import NistP.Spec.P521
/-!
# P-521 on 64-bit words of x86-64: what the table lookups deliver

The scalar is read off its residue modulo `p`.  `K` is the odd one of `k` and `n - k`; the bits of `signBits t K` are the
signs of its `t` digits `±1`.
-/
namespace NistP.Models.P521Adx
open NistP.Sched NistP.Link

/-- Window `i` of six digits, in the table of the odd multiples `1, 3, .., 63` of point 0. -/
def mulLook (i : Nat) : Look :=
  ⟨⟨32, [1, 2, 4, 8, 16]⟩, [(1, 0)], .bit (6 * i + 5), (List.range 5).map fun u => .bit (6 * i + u)⟩

/-- Arguments: the scalar, the 32 entries, and a flag that says whether `K = n - k`.  Results: the entries for the 87
windows, the lowest first, negated where the digit is negative.  The relation also states the value of the flag: it
describes the recoding and the table lookups of the method together. -/
def PickMul (a b : List P521.F) : Prop :=
  let K := makeOdd P521.n (a.getD 0 0).val
  let x := signBits 522 K.1
  a.getD 65 0 = (if K.2 then 1 else 0) ∧ ∀ i < 87,
    let s := x.testBit (6 * i + 5)
    let j := index x s (mulLook i).low
    b.getD (2 * i) 0 = a.getD (1 + 2 * j) 0 ∧
      b.getD (1 + 2 * i) 0 = if s then a.getD (2 + 2 * j) 0 else -a.getD (2 + 2 * j) 0

/-- Column `j` of a set of `t + 1` teeth with spacing `c` whose lowest place is `m`. -/
def combLook (e : Nat × Nat × Nat) (j : Nat) : Look :=
  ⟨combTable e.2.2 e.2.1 e.1, [(1, 0)], .bit (e.2.2 + e.2.1 * e.1 + j),
    (List.range e.1).map fun u => .bit (e.2.2 + e.2.1 * u + j)⟩

/-- The table lookups of a comb of four sets, the highest column first; a set with `c` columns takes part in the
columns below `c`. -/
def combLooks (sets : List (Nat × Nat × Nat)) (cols : Nat) : List Look :=
  (List.range cols).reverse.flatMap fun j => (sets.filter fun e => j < e.2.1).map (combLook · j)

/-- (teeth - 1, columns, lowest place) of the four sets. -/
def baseSets : List (Nat × Nat × Nat) := [(6, 20, 386), (6, 19, 253), (6, 19, 120), (5, 20, 0)]

def baseLooks : List Look := combLooks baseSets 20

/-- Argument: the scalar.  Results: whether `K = n - k`, and the affine points that the table lookups name. -/
def PickComb (digits : Nat) (looks : List Look) (a b : List P521.F) : Prop :=
  let K := makeOdd P521.n (a.getD 0 0).val
  b.getD 0 0 = (if K.2 then 1 else 0) ∧ ∀ e l, looks[e]? = some l →
    Rep.aff (l.val (signBits digits K.1) [P521.G]) (b.getD (1 + 2 * e) 0) (b.getD (2 + 2 * e) 0)

def PickBase : List P521.F → List P521.F → Prop := PickComb 526 baseLooks

end NistP.Models.P521Adx
