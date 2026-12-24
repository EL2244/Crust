import MoulinMajority.Live.Hints.Proof.PairsPlan
import MoulinMajority.Live.Hints.Proof.TablesTool
/-! # No rounded sum of 640 places is likely -/
namespace MoulinMajority.Live.Hints
open Finset Polynomial Tables

namespace Flat
/-- The rounded score of the place r. -/
def down (r : ℕ) : ℕ := ((if 512 ≤ r then r - 512 else 512 - r) - 390) ^ 2 / 16
/-- The weight of the place r, times 1350^930. -/
def weight (r : ℕ) : ℕ := force (down r) fun j => 1349 ^ j * 1350 ^ (930 - j)
/-- The share of the place r in the sum V, times 2^64 and rounded up. -/
def part (V r : ℕ) : ℕ := weight r * 2 ^ 64 / V + 1
def check : Bool := force (mass 0 weight 1024) fun V => force (mass 0 (part V) 1024) fun B =>
  fits 132 78601 64 B 640 (2 ^ 65) && force (table true 132 78601 64 (pack 132 0 down (part V) 1024) 640) fun t =>
    Tables.below 132 78601 t 1900000000000000
theorem checked : check = true := by decide +kernel
theorem down_le : ∀ r < 1024, down r ≤ 930 := by decide +kernel
theorem dn_eq (r : ZMod 1024) : dn r = down r.val := by
  have e : (|(r.val : ℤ) - 512| - 390).toNat = (if 512 ≤ r.val then r.val - 512 else 512 - r.val) - 390 := by
    split_ifs with h
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  rw [dn, ψ, e, down]
theorem sum_val {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ r : ZMod 1024, f r.val = ∑ r ∈ range 1024, f r :=
  Fin.sum_univ_eq_sum_range f 1024
theorem mass_eq (c : ℕ → ℕ) : ∀ N, mass 0 c N = ∑ r ∈ range N, c r
  | 0 => rfl
  | N + 1 => by rw [mass, force_eq, mass_eq c N, sum_range_succ]
theorem weight_eq {r : ℕ} (hr : r < 1024) : (weight r : ℝ) = ratio ^ down r * 1350 ^ 930 := by
  have h := down_le r hr
  rw [weight, force_eq, ratio, div_pow]
  generalize down r = j at h
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le h
  rw [e, Nat.add_sub_cancel_left, pow_add]
  push_cast
  field_simp
theorem law_eq : tiltedLaw ratio = C 0 + ∑ r ∈ range 1024, monomial (down r) ((weight r : ℝ) / mass 0 weight 1024) := by
  have p : (0 : ℝ) < 1350 ^ 930 := by positivity
  have V : (mass 0 weight 1024 : ℝ) = (∑ r : ZMod 1024, ratio ^ dn r) * 1350 ^ 930 := by
    simp only [dn_eq]
    rw [sum_val fun r => ratio ^ down r, mass_eq, Nat.cast_sum, sum_mul]
    exact sum_congr rfl fun r hr => weight_eq (mem_range.1 hr)
  rw [tiltedLaw, C_0, zero_add, V]
  generalize (∑ r : ZMod 1024, ratio ^ dn r) = S
  simp only [dn_eq]
  rw [sum_val fun r => monomial (down r) (ratio ^ down r / S)]
  exact sum_congr rfl fun r hr => by rw [weight_eq (mem_range.1 hr), mul_div_mul_right _ _ p.ne']
theorem part_ge (V r : ℕ) : (weight r : ℝ) / V * 2 ^ 64 ≤ part V r := by
  rcases V.eq_zero_or_pos with rfl | h
  · simp
  have : weight r * 2 ^ 64 ≤ part V r * V := by
    rw [part, add_mul, one_mul]; exact (Nat.lt_div_mul_add h).le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast h)]
  exact_mod_cast this
end Flat

theorem flatness : Flatness 0.000103 := fun j hj => by
  have h := Flat.checked
  rw [Flat.check, force_eq, force_eq] at h
  generalize hV : mass 0 Flat.weight 1024 = V at h
  have holds := holds_pack (up := true) (W := 132) (n := 78601) (P := 64) (c₀ := 0) (g₀ := 0) (b := Flat.down) (c := Flat.part V)
    (g := fun r => (Flat.weight r : ℝ) / V) (by norm_num) (by simp) 1024 (fun r hr => (Flat.down_le r hr).trans_lt (by norm_num))
    fun r _ => Flat.part_ge V r
  have nonneg : Nonneg (C 0 + ∑ r ∈ range 1024, monomial (Flat.down r) ((Flat.weight r : ℝ) / V)) := fun i => by
    rw [C_0, zero_add, finsetSum_coeff]
    exact sum_nonneg fun r _ => by rw [coeff_monomial]; split_ifs; exacts [div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), le_rfl]
  rw [Flat.law_eq, hV]
  exact (coeff_le nonneg holds h j (by omega)).trans (by norm_num)
end MoulinMajority.Live.Hints
