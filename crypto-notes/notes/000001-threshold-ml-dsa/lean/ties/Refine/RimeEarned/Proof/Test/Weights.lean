import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Signed
/-! # Weighted sums, and the size of the exponent -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed
namespace Exact
omit [rime_earned.Ext] in section
theorem weight_sum (hρ : ρ.Sizes) {I : List ℕ} (hI : I.Nodup) (hl : ∀ p ∈ I, 256 ≤ p ∧ p < ρ.nP) (f : ℕ → ℤ) :
    ∑ p ∈ range ρ.nP, ρ.weight I p * f p = ρ.bW * ∑ p ∈ range 256, f p +
      ρ.bA * ∑ p ∈ range (256 * (ρ.k - 1)), f (256 + p) + (ρ.bB - ρ.bA : ℕ) * (I.map f).sum := by
  have e (p : ℕ) : (ρ.weight I p : ℤ) * f p =
      (if p < 256 then ρ.bW else ρ.bA : ℕ) * f p + (ρ.bB - ρ.bA : ℕ) * if p ∈ I.toFinset then f p else 0 := by
    simp only [Row.weight, List.mem_toFinset, Nat.cast_sub hρ.b.2.1.le]
    split_ifs with a b b
    · have := hl p b; omega
    all_goals ring
  have s : range ρ.nP ∩ I.toFinset = I.toFinset := inter_eq_right.2 fun p hp => mem_range.2 (hl p (List.mem_toFinset.1 hp)).2
  have a (F : ℕ → ℤ) : ∑ p ∈ range ρ.nP, F p = ∑ p ∈ range 256, F p + ∑ p ∈ range (256 * (ρ.k - 1)), F (256 + p) := by
    rw [← sum_range_add, show 256 + 256 * (ρ.k - 1) = ρ.nP by have := hρ.nP; omega]
  have a0 : ∑ p ∈ range 256, ((if p < 256 then ρ.bW else ρ.bA : ℕ) : ℤ) * f p = ρ.bW * ∑ p ∈ range 256, f p :=
    (sum_congr rfl fun p hp => by rw [if_pos (mem_range.1 hp)]).trans (mul_sum ..).symm
  have a1 (n : ℕ) : ∑ p ∈ range n, ((if 256 + p < 256 then ρ.bW else ρ.bA : ℕ) : ℤ) * f (256 + p) = ρ.bA * ∑ p ∈ range n, f (256 + p) :=
    (sum_congr rfl fun p _ => by rw [if_neg (by omega)]).trans (mul_sum ..).symm
  rw [sum_congr rfl fun p _ => e p, sum_add_distrib, ← mul_sum, sum_ite_mem, s, List.sum_toFinset _ hI, a, a0, a1]
theorem scored (hρ : ρ.Sizes) {u I} (hu : IsPlaces ρ u I) : I.Nodup ∧ ∀ p ∈ I, 256 ≤ p ∧ p < ρ.nP := by
  obtain ⟨-, -, hl, hs, hd⟩ := hu
  refine ⟨hs.imp ne_of_lt, fun p hp => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have := hd i (hl ▸ hi)
  have : i / ρ.m < ρ.k - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi.trans_eq hl)
  have := hρ.nP
  rw [getElem!_pos I i hi] at *
  generalize i / ρ.m = k at *
  omega
theorem weight_le (hρ : ρ.Sizes) (I : List ℕ) (p : ℕ) : |(ρ.weight I p : ℤ)| ≤ (2 ^ 16 : ℕ) := by
  have := hρ.b; have := hρ.W
  rw [Row.weight, abs_le]; split_ifs <;> omega
theorem sum_le' {f : ℕ → ℤ} {n β : ℕ} (hn : n ≤ 2 ^ 11) (h : ∀ p < n, |f p| ≤ β) : |∑ p ∈ range n, f p| ≤ (2 ^ 11 * β : ℕ) :=
  (sum_le h).trans (by exact_mod_cast Nat.mul_le_mul_right β hn)
/-- The size of e' for a shift of size at most B. -/
theorem power_le (hρ : ρ.Sizes) {Y N W : ℕ → ℤ} {B : ℕ} (I : List ℕ) (hY : Within (256 * ρ.l) (2 ^ 20) Y) (hN : Within ρ.nP (2 ^ 20) N)
    (hW : Within (256 * (ρ.l + ρ.k)) B W) : |ρ.power Y N W I| ≤ (2 ^ 59 * (ρ.den * B) + 2 ^ 28 * (B * B) + 2 ^ 60 * (ρ.den * ρ.den) : ℕ) := by
  have := hρ.k; have := hρ.nP; have := hρ.b; have := hρ.den
  have b1 : |(ρ.b1 : ℤ)| ≤ (2 ^ 11 : ℕ) := by rw [abs_le]; omega
  have W1 (p) (hp : p < 256 * ρ.l) := hW p (by omega)
  have W2 (p) (hp : p < ρ.nP) := hW (256 * ρ.l + p) (by omega)
  have a1 := mul_le b1 (sum_le' (by omega) fun p hp => mul_le (hY p hp) (W1 p hp))
  have a2 := sum_le' (by omega) fun p hp => mul_le (mul_le (weight_le hρ I p) (hN p hp)) (W2 p hp)
  have a3 := mul_le b1 (sum_le' (by omega) fun p hp => mul_le (W1 p hp) (W1 p hp))
  have a4 := sum_le' (by omega) fun p hp => mul_le (weight_le hρ I p) (mul_le (W2 p hp) (W2 p hp))
  have a5 := (abs_add_le _ _).trans (add_le_add a1 a2)
  have a6 := mul_le (a := ρ.den) (α := ρ.den) (β := 2 ^ 48 * B) (by simp) (a5.trans (by omega))
  have a7 := mul_le (a := ρ.lm) (α := 2 ^ 15) (b := (ρ.den * ρ.den : ℕ)) (β := ρ.den * ρ.den) (by rw [abs_le]; omega) (by simp)
  rw [Nat.mul_left_comm] at a6
  simp only [Row.power, Row.energy, sq, mul_assoc, ← Nat.cast_mul] at *
  rw [abs_le] at *
  omega
/-- For a rest in range, e' does not wrap, and its quotient by den² is at most 2^99. -/
theorem power_small (hρ : ρ.Sizes) {Y N W : ℕ → ℤ} (I : List ℕ) (hY : Within (256 * ρ.l) (2 ^ 20) Y) (hN : Within ρ.nP (2 ^ 20) N)
    (hW : Within (256 * (ρ.l + ρ.k)) (59 * min (2 ^ 29 * ρ.den) (2 ^ 42)) W) :
    |ρ.power Y N W I| < 2 ^ 127 ∧ ρ.power Y N W I ≤ 2 ^ 99 * ρ.den ^ 2 := by
  have h := power_le hρ I hY hN hW
  obtain ⟨d1, d2, -⟩ := hρ.den
  have b1 : 59 * min (2 ^ 29 * ρ.den) (2 ^ 42) ≤ 2 ^ 48 := by omega
  have b2 : 59 * min (2 ^ 29 * ρ.den) (2 ^ 42) ≤ 2 ^ 35 * ρ.den := by omega
  generalize 59 * min (2 ^ 29 * ρ.den) (2 ^ 42) = B at *
  have c1 := Nat.mul_le_mul d2.le b1; have c2 := Nat.mul_le_mul b1 b1; have c3 := Nat.mul_le_mul d2.le d2.le
  have c4 : ρ.den * B ≤ 2 ^ 35 * (ρ.den * ρ.den) := (Nat.mul_le_mul_left _ b2).trans_eq (by ring)
  have c5 : B * B ≤ 2 ^ 70 * (ρ.den * ρ.den) := (Nat.mul_le_mul b2 b2).trans_eq (by ring)
  rw [sq, ← Nat.cast_mul]
  exact ⟨h.trans_lt (by omega), (le_abs_self _).trans (h.trans (by omega))⟩
end
end Exact
end Refine.RimeEarned
