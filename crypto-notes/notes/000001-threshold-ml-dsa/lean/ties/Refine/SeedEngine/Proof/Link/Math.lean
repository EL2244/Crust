import Refine.SeedEngine.Proof.Tree.SumsMath
import Refine.SeedEngine.Proof.Fields
/-! # Powers of the generator, and roots in K -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Finset Refine.SeedEngine.Proof

instance : NeZero (2 ^ 256 - 1) := ⟨by decide +kernel⟩
/-- The generator to a natural power depends on the exponent modulo its order alone. -/
theorem pw_nat (n : ℕ) : gen ^ ((n : ZMod (2 ^ 256 - 1)).val) = gen ^ n := by
  rw [ZMod.val_natCast, ← order_gen, pow_mod_orderOf]
theorem pw_zero : gen ^ (0 : ZMod (2 ^ 256 - 1)).val = 1 := by rw [ZMod.val_zero, pow_zero]
theorem pw_add (a b : ZMod (2 ^ 256 - 1)) : gen ^ (a + b).val = gen ^ a.val * gen ^ b.val := by
  rw [← pow_add, ← pw_nat (a.val + b.val), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
theorem pw_mul (n : ℕ) (a : ZMod (2 ^ 256 - 1)) : gen ^ ((n : ZMod (2 ^ 256 - 1)) * a).val = (gen ^ a.val) ^ n := by
  rw [← pow_mul, ← pw_nat (a.val * n), Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
theorem pw_mul' (n : ℕ) (a : ZMod (2 ^ 256 - 1)) : gen ^ (a * (n : ZMod (2 ^ 256 - 1))).val = (gen ^ a.val) ^ n := by
  rw [mul_comm, pw_mul]
theorem pw_neg (a : ZMod (2 ^ 256 - 1)) : gen ^ (-a).val = Ring.inverse (gen ^ a.val) := by
  have e : gen ^ a.val * gen ^ (-a).val = 1 := by rw [← pw_add, add_neg_cancel, pw_zero]
  have u : IsUnit (gen ^ a.val) := IsUnit.of_mul_eq_one _ e
  rw [← one_mul (gen ^ (-a).val), ← Ring.inverse_mul_cancel _ u, mul_assoc, e, mul_one]
theorem pw_sum {ι : Type} (s : Finset ι) (f : ι → ZMod (2 ^ 256 - 1)) : gen ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, gen ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [sum_insert h, prod_insert h, pw_add, ih]

/-- The power by 2^k is additive. -/
theorem frob_add (a b : K) (k : ℕ) : (a + b) ^ 2 ^ k = a ^ 2 ^ k + b ^ 2 ^ k := add_pow_char_pow a b 2 k
theorem frob_sum {ι : Type} (s : Finset ι) (f : ι → K) (k : ℕ) : (∑ i ∈ s, f i) ^ 2 ^ k = ∑ i ∈ s, f i ^ 2 ^ k := sum_pow_char_pow 2 k s f
theorem frob_bit (b : Bool) (k : ℕ) : ((b.toNat : ℕ) : K) ^ 2 ^ k = (b.toNat : ℕ) := by cases b <;> simp
theorem frob_eqAt (u : List K) (n k : ℕ) : eqAt (u.map (· ^ 2 ^ k)) n = eqAt u n ^ 2 ^ k := by
  rw [eqAt, eqAt, List.length_map, ← prod_pow]
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [frob_add, frob_add, one_pow, frob_bit]
  simp [List.getD_eq_getElem?_getD, hi]
/-- The 2^k-th root. -/
def root (k : ℕ) (a : K) : K := a ^ 2 ^ (256 - k)
theorem root_pow {k : ℕ} (h : k ≤ 256) (a : K) : root k a ^ 2 ^ k = a := by
  rw [root, ← pow_mul, ← pow_add, Nat.sub_add_cancel h, pow_card_K]
theorem root_zero (a : K) : root 0 a = a := pow_card_K a
theorem root_sq {k : ℕ} (h : k < 256) (a : K) : root (k + 1) a ^ 2 = root k a := by
  rw [root, root, ← pow_mul, ← pow_succ, show 256 - (k + 1) + 1 = 256 - k by omega]

end Refine.SeedEngine.Batch.Proof.Link
