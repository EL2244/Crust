import Rust.MoulinMajorityFull.Models.Types
/-! # The model of ring.rs

Held is an integer that stands for a value mod P. Each model below fails outside its range, so a proof that a call
returns shows that sums stay below 2^53 and products below 2^51 P in size. times and least give the values of the
class's fields, of which HeldLaws states two laws: the residue, and a bound on the size. The centred residue meets
both. ring/integer.rs is translated as Rust.MoulinMajorityFullRing, and Refine.MoulinMajorityFull.Proof.HeldLaws shows that it gives
the centred residue and that this model follows it call by call. Main.Held and Main.CoordinatorHeld state the claims
with no premise on the laws. -/
open MoulinMajority
open Aeneas Aeneas.Std Result

namespace moulin_majority_full.ring
/-- The prime of field.rs, P = 240 q 2^13 + 1. -/
def P : ℤ := 16476570255361

/-- The laws of times, for products of size below 2^51 P, and of least, for values of size below 2^53: the residue mod P,
and a size of at most P/2 + 2^-52 |x| for the exact value x. The crate gives the centred residue, which needs no such
slack. -/
structure HeldLaws (X : Rust.Ext) : Prop where
  times_mod : ∀ a b : ℤ, |a * b| < 2 ^ 51 * P → X.heldTimes a b ≡ a * b [ZMOD P]
  times_size : ∀ a b : ℤ, |a * b| < 2 ^ 51 * P → 2 ^ 53 * |X.heldTimes a b| ≤ 2 ^ 52 * P + 2 * |a * b|
  least_mod : ∀ a : ℤ, |a| < 2 ^ 53 → X.heldLeast a ≡ a [ZMOD P]
  least_size : ∀ a : ℤ, |a| < 2 ^ 53 → 2 ^ 53 * |X.heldLeast a| ≤ 2 ^ 52 * P + 2 * |a|

/-- The centred residue of z mod P, of size at most (P - 1) / 2. -/
def center (z : ℤ) : ℤ := (z + (P - 1) / 2) % P - (P - 1) / 2

theorem center_mod (z : ℤ) : center z ≡ z [ZMOD P] := by
  unfold center Int.ModEq P; omega

theorem center_small (z : ℤ) : |center z| ≤ (P - 1) / 2 := by
  unfold center P; exact abs_le.2 ⟨by omega, by omega⟩

theorem center_size (z : ℤ) : 2 ^ 53 * |center z| ≤ 2 ^ 52 * P + 2 * |z| := by
  have h := center_small z; have := abs_nonneg z; unfold P at *
  generalize |center z| = c at *; generalize |z| = w at *; omega

/-- An instance whose fields give the centred residue meets the laws. -/
theorem HeldLaws.of_center (X : Rust.Ext) (ht : ∀ a b, X.heldTimes a b = center (a * b))
    (hl : ∀ a, X.heldLeast a = center a) : HeldLaws X :=
  ⟨fun a b _ => ht a b ▸ center_mod _, fun a b _ => ht a b ▸ center_size _, fun a _ => hl a ▸ center_mod _,
    fun a _ => hl a ▸ center_size _⟩

namespace integer.Held
variable [X : Rust.Ext]
def ZERO : Result Held := ok ⟨0⟩
/-- Exact for an integer of size below 2^51. -/
def «of» (x : I64) : Result Held := if |x.val| < 2 ^ 51 then ok ⟨x.val⟩ else fail .panic
/-- Exact for a value of size below 2^51. -/
def integer (h : Held) : Result I64 :=
  if b : |h.v| < 2 ^ 51 then ok (IScalar.ofInt h.v (by have := abs_lt.1 b; scalar_tac)) else fail .panic
def times (a b : Held) : Result Held := if |a.v * b.v| < 2 ^ 51 * P then ok ⟨X.heldTimes a.v b.v⟩ else fail .panic
def least (a : Held) : Result Held := if |a.v| < 2 ^ 53 then ok ⟨X.heldLeast a.v⟩ else fail .panic
def Insts.CoreCloneClone.clone (a : Held) : Result Held := ok a
def Insts.CoreOpsArithAddHeldHeld.add (a b : Held) : Result Held := if |a.v + b.v| < 2 ^ 53 then ok ⟨a.v + b.v⟩ else fail .panic
def Insts.CoreOpsArithSubHeldHeld.sub (a b : Held) : Result Held := if |a.v - b.v| < 2 ^ 53 then ok ⟨a.v - b.v⟩ else fail .panic
end integer.Held
end moulin_majority_full.ring
