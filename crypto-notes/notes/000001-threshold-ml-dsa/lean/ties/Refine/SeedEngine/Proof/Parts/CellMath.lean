import Refine.SeedEngine.Statement.Parts
import Refine.SeedEngine.Proof.Terms.Products
/-! # Cells and bits of cuts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Parts

theorem width_eq {b : ℕ} (hb : b ≤ 13) : (q - 1) / 2 ^ b = 2 ^ (13 - b) * 1023 := by
  interval_cases b <;> rfl
theorem cell_eq {d b : ℕ} (hd : d < q) (hb : b ≤ 13) : ((d >>> (13 - b)) * 1074791426) >>> 40 = d / ((q - 1) / 2 ^ b) := by
  have : d / 2 ^ (13 - b) ≤ d := Nat.div_le_self ..
  have : q = 8380417 := rfl
  rw [width_eq hb, ← Nat.div_div_eq_div_mul, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  omega
theorem cell_lt {d b : ℕ} (hd : d < q - 1) (hb : b ≤ 13) : d / ((q - 1) / 2 ^ b) < 2 ^ b := by
  rw [width_eq hb, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.mul_assoc, ← pow_add, show b + (13 - b) = 13 by omega]
  exact hd
theorem digits_bit (f : ℕ → Prop) [DecidablePred f] (n : ℕ) : Nat.ofDigits 2 ((List.range n).map fun g => if f g then 1 else 0) < 2 ^ n ∧
    ∀ i, (Nat.ofDigits 2 ((List.range n).map fun g => if f g then 1 else 0)).testBit i = decide (i < n ∧ f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, List.length_map, List.length_range, List.map_singleton, Nat.ofDigits_singleton]
    refine ⟨by have := ih.1; rw [pow_succ]; split <;> omega, fun i => ?_⟩
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ ih.1, ih.2]
    rcases Nat.lt_trichotomy i n with c | rfl | c
    · simp [c, Nat.lt_succ_of_lt c]
    · by_cases h : f i <;> simp [h]
    · rw [if_neg (by omega), Nat.testBit_lt_two_pow, decide_eq_false (by omega)]
      exact lt_of_le_of_lt (b := 1) (by split <;> omega) (Nat.one_lt_two_pow (by omega))
theorem wide_of_bits {l : List U64} {n : ℕ} {f : ℕ → Prop} [DecidablePred f] (h : ∀ i, bit l i = decide (i < n ∧ f i)) :
    wide l = Nat.ofDigits 2 ((List.range n).map fun g => if f g then 1 else 0) :=
  Nat.eq_of_testBit_eq fun i => (h i).trans ((digits_bit f n).2 i).symm

/-- Clearing the top of the last word of plane k. -/
theorem clear_plane {l : List U64} {n c k j : ℕ} {v : U64} (hl : l.length = n * ((c + 63) / 64)) (hk : k < n) (hc : c % 64 ≠ 0)
    (hj : j + 1 = (k + 1) * ((c + 63) / 64)) (hv : v.val = (l[j]!).val % 2 ^ (c % 64)) {e i : ℕ} (hi : i < 64 * ((c + 63) / 64)) :
    bit (l.set j v) (64 * (e * ((c + 63) / 64)) + i) = (bit l (64 * (e * ((c + 63) / 64)) + i) && (e != k || decide (i < c))) := by
  have := Terms.plane_le (w := (c + 63) / 64) hk
  rw [Nat.add_mul, one_mul] at hj
  rw [Copy.bit_set _ _ _ (by omega)]
  rcases Nat.lt_trichotomy e k with h | rfl | h
  · have := Terms.plane_le (w := (c + 63) / 64) h
    rw [if_neg (by omega)]; simp [h.ne]
  · split
    · rename_i h
      rw [hv, Nat.testBit_mod_two_pow, bit_eq, h, Bool.and_comm]
      simp only [bne_self_eq_false, Bool.false_or]
      congr 2
      exact propext (by omega)
    · simp [show i < c by omega]
  · have := Terms.plane_le (w := (c + 63) / 64) h
    rw [if_neg (by omega)]; simp [h.ne']
theorem planes_cleared {m n c : ℕ} {l r : List U64} (hl : r.length = n * ((c + 63) / 64)) (h : ∀ e < n, ∀ i < 64 * ((c + 63) / 64),
    bit r (64 * (e * ((c + 63) / 64)) + i) = (bit l (64 * (e * ((c + 63) / 64)) + i) && decide (i < c))) : Planes m n c r (lanesOf m n c l) := by
  refine ⟨hl, fun e he i h1 h2 => by rw [h e he i h2]; simp [show ¬ i < c by omega], List.map_congr_left fun i hi => ?_⟩
  have := List.mem_range.1 hi
  exact Finset.sum_congr rfl fun e he => by rw [h e (Finset.mem_range.1 he) i (by omega)]; simp [this]

end Parts
end Refine.SeedEngine.Batch.Proof
