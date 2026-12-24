import OnProgram.Fast
import Routines.Proof.Ntt
/-! The table of twiddles, and the cancellation of 2^32. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Code

theorem twiddles.size : twiddles.data.size = 256 := by decide +kernel
theorem twiddles.eq (k : Nat) (h : k < 256) : rd twiddles.data k = Pm.zeta k * 4193792 % 8380417 := by
  have all : ∀ k, k < 256 → rd twiddles.data k = rd zetas.data k * 4193792 % 8380417 := by decide +kernel
  rw [all k h, zetas.eq k h]
theorem twiddles.bnd : Bnd twiddles.data 8380417 := Bnd.of_lt (by decide) fun k hk => by
  rw [twiddles.eq k (twiddles.size ▸ hk)]; exact Nat.mod_lt _ (by decide)
theorem cancel_by {q k i r p : Nat} (hi : k * i % q = 1) (h : r * k % q = p * k % q) : r % q = p % q :=
  have e : ∀ x, x * k % q * i % q = x % q := fun x => by
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, hi, Nat.mul_one, Nat.mod_mod]
  (e r).symm.trans ((congrArg (· * i % q) h).trans (e p))
theorem mod_by {q k m c : Nat} (h : m = k + q * c) (x : Nat) : x * m % q = x * k % q := by
  rw [h, Nat.mul_add, Nat.mul_left_comm, Nat.add_mul_mod_self_left]
theorem word_mod (x : Nat) : x * 4294967296 % 8380417 = x * 4193792 % 8380417 := mod_by (c := 512) (by decide +kernel) x
theorem cancel {r p : Nat} (h : r * 4294967296 % 8380417 = p * 4193792 % 8380417) : r % 8380417 = p % 8380417 :=
  cancel_by (i := 8265825) (by decide +kernel) ((word_mod r).symm.trans h)
theorem mul_congr {a b x y : Nat} (h : a % 8380417 = x % 8380417) (k : b % 8380417 = y % 8380417) :
    a * b % 8380417 = x * y % 8380417 := by rw [Nat.mul_mod, h, k, ← Nat.mul_mod]
/-- A product with a twiddle. -/
theorem mont_tw {r z z' x y : Nat} (hz : z' = z * 4193792 % 8380417) (h : r * 4294967296 % 8380417 = z' * x % 8380417)
    (hx : x % 8380417 = y % 8380417) : r % 8380417 = z * y % 8380417 :=
  cancel (by rw [h, hz, mul_congr (Nat.mod_mod _ _) hx, Nat.mul_right_comm])
theorem prod_lt {z x : Nat} (hz : z < 8380417) (hx : x < 4294967296) : z * x < 4294967296 * 8380417 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ hz) (Nat.le_of_lt_succ hx)) (by decide)
end MlDsa.PCode
