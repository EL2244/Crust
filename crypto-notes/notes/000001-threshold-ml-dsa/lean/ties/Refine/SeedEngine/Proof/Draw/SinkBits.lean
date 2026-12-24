import Refine.SeedEngine.Proof.Draw.Room
/-! # Bits of the two strings of a word -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The lowest set bit, and the number without it. -/
theorem lowest_bit {x : ℕ} (h0 : x ≠ 0) (hx : x < 2 ^ 64) : let z := (List.range 64).findIdx x.testBit
    z < 64 ∧ x.testBit z = true ∧ ∀ i, (x &&& (x - 1)).testBit i = (x.testBit i && decide (i ≠ z)) := by
  intro z
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h0
  have j64 : j < 64 := by
    by_contra c
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hj
    exact absurd hj (by simp)
  have hz : z < (List.range 64).length := List.findIdx_lt_length_of_exists ⟨j, List.mem_range.2 j64, hj⟩
  have z64 : z < 64 := by simpa using hz
  have t : x.testBit z = true := by simpa using List.findIdx_getElem (w := hz)
  have low : ∀ i < z, x.testBit i = false := fun i hi => by simpa using List.not_of_lt_findIdx hi
  have m : x % 2 ^ (z + 1) = 2 ^ z := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy i z with c | c | c
    · simp [low i c, c.ne']
    · simp [c, t]
    · simp [show ¬ i < z + 1 by omega, c.ne]
  have e : x = 2 ^ (z + 1) * (x / 2 ^ (z + 1)) + 2 ^ z := by rw [← m, Nat.div_add_mod]
  have p : 2 ^ z < 2 ^ (z + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have e' : x - 1 = 2 ^ (z + 1) * (x / 2 ^ (z + 1)) + (2 ^ z - 1) := by have := Nat.two_pow_pos z; omega
  refine ⟨z64, t, fun i => ?_⟩
  rw [Nat.testBit_and, e', Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one]
  rcases lt_trichotomy i z with c | c | c
  · simp [low i c]
  · simp [c]
  · have : x.testBit i = (x / 2 ^ (z + 1)).testBit (i - (z + 1)) := by
      rw [Nat.testBit_div_two_pow]; congr 1; omega
    rw [if_neg (by omega), ← this]; simp [c.ne']
theorem string_lt (t : Tape) (s : ℕ) : string t s < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
theorem both_val {v : U64} {t : Tape} {W : ℕ} (h : v.val = wordAt t W) :
    (v &&& draw.BOTH).val = string t (2 * W) + 2 ^ 32 * string t (2 * W + 1) := by
  have e : draw.BOTH.val = 36028792732385279 := by unfold draw.BOTH; rfl
  rw [UScalar.val_and, e, string_low, string_high, ← h, ← Nat.mod_add_div (v.val &&& 36028792732385279) (2 ^ 32), Nat.and_mod_two_pow,
    Nat.and_div_two_pow, show 36028792732385279 % 2 ^ 32 = 2 ^ 23 - 1 by norm_num, show 36028792732385279 / 2 ^ 32 = 2 ^ 23 - 1 by norm_num,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega
/-- A refused string sets its mark. -/
theorem gap_bits {both y : U64} {lo hi : ℕ} (hb : both.val = lo + 2 ^ 32 * hi) (hl : lo < 2 ^ 23) (hh : hi < 2 ^ 23)
    (hy : y = core.num.U64.wrapping_add both draw.GAP) : (q ≤ lo → y.val.testBit 23 = true) ∧ (q ≤ hi → y.val.testBit 55 = true) := by
  have e : draw.GAP.val = 35180077129727 := by unfold draw.GAP; rfl
  have v : y.val = lo + 2 ^ 32 * hi + 35180077129727 := by
    rw [hy, core.num.U64.wrapping_add_val_eq, hb, e, UScalar.size, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, v, q]
  omega
theorem over_bit (k : ℕ) : draw.OVER.val.testBit k = true ↔ k = 23 ∨ k = 55 := by
  have e : draw.OVER.val = 2 ^ 23 ||| 2 ^ 55 := by unfold draw.OVER; rfl
  rw [e, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
theorem cast_add (x y : U64) : ((core.num.U64.wrapping_add x y).val : ZMod (2 ^ 64)) = x.val + y.val := by
  rw [core.num.U64.wrapping_add_val_eq, UScalar.size, show UScalarTy.U64.numBits = 64 from rfl, ZMod.natCast_mod, Nat.cast_add]
theorem cast_mul (x y : U64) : ((core.num.U64.wrapping_mul x y).val : ZMod (2 ^ 64)) = x.val * y.val := by
  rw [core.num.U64.wrapping_mul_val_eq, UScalar.size, show UScalarTy.U64.numBits = 64 from rfl, ZMod.natCast_mod, Nat.cast_mul]
theorem cast_neg {x r : ℕ} (hx : x < 2 ^ 64) (h : r = (2 ^ 64 - x) % 2 ^ 64) : (r : ZMod (2 ^ 64)) = - x := by
  rw [h, ZMod.natCast_mod, Nat.cast_sub hx.le, ZMod.natCast_self, zero_sub]
/-- The list holds the numbers in R, once each. -/
def Marks (l : List ℕ) (R : ℕ → Prop) : Prop := ∀ j, l.count j = if R j then 1 else 0
theorem Marks.mem {l R} (h : Marks l R) {j} (hj : j ∈ l) : R j := by
  by_contra c
  have := h j
  rw [if_neg c, List.count_eq_zero] at this
  exact this hj
theorem Marks.length {l R} (h : Marks l R) {N : ℕ} (hN : ∀ j, R j → j < N) : l.length ≤ N := by
  have nd : l.Nodup := List.nodup_iff_count_le_one.2 fun j => by rw [h j]; split <;> omega
  simpa using (List.subperm_of_subset nd (l₂ := List.range N) fun j hj => List.mem_range.2 (hN j (h.mem hj))).length_le

end Refine.SeedEngine.Batch.Proof.Draw
