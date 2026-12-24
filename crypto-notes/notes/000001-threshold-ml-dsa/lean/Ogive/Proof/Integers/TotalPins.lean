import Ogive.Proof.Plan.Score
import Ogive.Proof.Integers.Logs
/-! # The constants of the score against their real values -/
noncomputable section
namespace Ogive.Ints
open Real

/-- An integer against a quotient by log 2 or by its square, from the rational bounds. -/
theorem quot_mem {n : ℕ} {x e : ℚ} (h : n * ln2Hi ≤ x ∧ x < (n + e) * ln2Lo) (he : 0 ≤ e) : (n : ℝ) ≤ x / log 2 ∧ x / log 2 < n + e := by
  have a := (Rat.cast_le (K := ℝ)).2 h.1
  have b := (Rat.cast_lt (K := ℝ)).2 h.2
  have c : (0 : ℝ) ≤ e := by exact_mod_cast he
  push_cast at a b
  have p := log_pos one_lt_two
  rw [le_div_iff₀ p, div_lt_iff₀ p]
  exact ⟨(mul_le_mul_of_nonneg_left le_ln2Hi (by positivity)).trans a, b.trans_le (mul_le_mul_of_nonneg_left ln2Lo_le (by positivity))⟩
theorem quot_sq_mem {n : ℕ} {x e : ℚ} (h : n * ln2Hi ^ 2 ≤ x ∧ x < (n + e) * ln2Lo ^ 2) (he : 0 ≤ e) :
    (n : ℝ) ≤ x / log 2 ^ 2 ∧ x / log 2 ^ 2 < n + e := by
  have a := (Rat.cast_le (K := ℝ)).2 h.1
  have b := (Rat.cast_lt (K := ℝ)).2 h.2
  have c : (0 : ℝ) ≤ e := by exact_mod_cast he
  push_cast at a b
  have p := log_pos one_lt_two
  rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le le_ln2Hi 2) (by positivity)).trans a,
    b.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ln2Lo_pos.le ln2Lo_le 2) (by positivity))⟩

theorem RL_mem : (RL : ℝ) ≤ 2 ^ 127 / log 2 ∧ 2 ^ 127 / log 2 < RL + 1 := by
  have := quot_mem (n := RL) (x := 2 ^ 127) (e := 1) (by decide +kernel) zero_le_one
  simpa only [Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using this
theorem RS_mem : (RS : ℝ) ≤ 2 ^ 126 / (log 2 ^ 2 * (1 + 1 / 2 ^ 28 + 1 / 2 ^ 56 + 1 / 2 ^ 84)) ∧
    2 ^ 126 / (log 2 ^ 2 * (1 + 1 / 2 ^ 28 + 1 / 2 ^ 56 + 1 / 2 ^ 84)) < (RS : ℝ) + 1 := by
  have := quot_sq_mem (n := RS) (x := 2 ^ 126 / (1 + 1 / 2 ^ 28 + 1 / 2 ^ 56 + 1 / 2 ^ 84)) (e := 1) (by decide +kernel) zero_le_one
  push_cast at this
  rwa [div_div, mul_comm] at this
theorem KAP_mem : ∀ g ∈ [3, 4], (KAP g : ℝ) ≤ 2 ^ 127 * (2 ^ (1 / 2 ^ g : ℝ) - 1) ∧ 2 ^ 127 * ((2 : ℝ) ^ (1 / 2 ^ g : ℝ) - 1) < KAP g + 1 ∧
    (KAP g : ℝ) + 1 ≤ 0.091 * 2 ^ 127 := fun g m => by
  obtain ⟨a, b, c⟩ := (by decide +kernel : ∀ g ∈ [3, 4], (KAP g : ℚ) ≤ 2 ^ 127 * (rootLo g - 1) ∧ 2 ^ 127 * (rootHi g - 1) < KAP g + 1 ∧
    (KAP g : ℚ) + 1 ≤ 91 / 1000 * 2 ^ 127) g m
  have a := (Rat.cast_le (K := ℝ)).2 a
  have b := (Rat.cast_lt (K := ℝ)).2 b
  have c := (Rat.cast_le (K := ℝ)).2 c
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast] at a b c
  obtain ⟨l, u⟩ := root_mem g m
  exact ⟨by linarith, by linarith, by linarith⟩

theorem constants : Constants :=
  ⟨((Nat.floor_eq_iff (by have := log_pos one_lt_two; positivity)).2 RL_mem).symm,
    ((Nat.floor_eq_iff (by positivity)).2 RS_mem).symm,
    fun g m => ⟨((Nat.floor_eq_iff ((Nat.cast_nonneg _).trans (KAP_mem g m).1)).2 ⟨(KAP_mem g m).1, (KAP_mem g m).2.1⟩).symm,
      by unfold KAP; split <;> norm_num⟩,
    by decide +kernel⟩

/-- What the proof reads of a row. -/
structure Pins (ρ : Row) : Prop where
  g : ρ.g ∈ [3, 4]
  V : 0 < ρ.V ∧ ρ.V ≤ 133300000
  c0 : (ρ.C0 : ℝ) ≤ (ρ.Λ / 3 + ρ.B ^ 2 / 2) * 2 ^ 65 / log 2 ∧ (ρ.Λ / 3 + ρ.B ^ 2 / 2) * 2 ^ 65 / log 2 < ρ.C0 + 1.01
  k1 : (ρ.K1 : ℝ) ≤ 2 ^ 113 / (96 * ρ.V) / log 2 ∧ 2 ^ 113 / (96 * ρ.V) / log 2 < ρ.K1 + 2
  k2 : (ρ.K2 : ℝ) ≤ 2 ^ 126 / (225 * 10 ^ 6 * ρ.V * (1 + 1 / 2 ^ 28 + 1 / 2 ^ 56 + 1 / 2 ^ 84)) / log 2 ^ 2 ∧
    2 ^ 126 / (225 * 10 ^ 6 * ρ.V * (1 + 1 / 2 ^ 28 + 1 / 2 ^ 56 + 1 / 2 ^ 84)) / log 2 ^ 2 < ρ.K2 + 2
  room : 2 ^ 119 ≤ 288 * ρ.bnd ^ 2 * 1183 ^ 2 * ρ.K2 ∧ ρ.M0 ≤ 2 ^ 55 ∧ 20 * (ρ.M0 * ρ.K2) ≤ 21 * 2 ^ 127
  energy : 288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1183 ^ 2) ≤ 10 ^ 8 * 285000000
  sizes : ρ.C0 ≤ 2 ^ 65 ∧ 100 * ρ.K1 ≤ 106 * 2 ^ 80
theorem pins : ∀ r ∈ Three.rows, Pins r.ρ := fun r m => by
  obtain ⟨g, V, c0, k1, k2, room, energy, sizes⟩ := (by decide +kernel : ∀ r ∈ Three.rows, r.ρ.g ∈ [3, 4] ∧ (0 < r.ρ.V ∧ r.ρ.V ≤ 133300000) ∧
    (r.ρ.C0 * ln2Hi ≤ ((r.ρ.level / 10 ^ 3 : ℚ) / 3 + (r.ρ.bnd / 10 ^ 4) ^ 2 / 2) * 2 ^ 65 ∧
      ((r.ρ.level / 10 ^ 3 : ℚ) / 3 + (r.ρ.bnd / 10 ^ 4) ^ 2 / 2) * 2 ^ 65 < (r.ρ.C0 + 101 / 100) * ln2Lo) ∧
    (r.ρ.K1 * ln2Hi ≤ (2 ^ 113 / (96 * r.ρ.V) : ℚ) ∧ (2 ^ 113 / (96 * r.ρ.V) : ℚ) < (r.ρ.K1 + 2) * ln2Lo) ∧
    (r.ρ.K2 * ln2Hi ^ 2 ≤ (2 ^ 126 / (225 * 10 ^ 6 * r.ρ.V * (1 + 1 / 2 ^ 28 + 1 / 2 ^ 56 + 1 / 2 ^ 84)) : ℚ) ∧
      (2 ^ 126 / (225 * 10 ^ 6 * r.ρ.V * (1 + 1 / 2 ^ 28 + 1 / 2 ^ 56 + 1 / 2 ^ 84)) : ℚ) < (r.ρ.K2 + 2) * ln2Lo ^ 2) ∧
    (2 ^ 119 ≤ 288 * r.ρ.bnd ^ 2 * 1183 ^ 2 * r.ρ.K2 ∧ r.ρ.M0 ≤ 2 ^ 55 ∧ 20 * (r.ρ.M0 * r.ρ.K2) ≤ 21 * 2 ^ 127) ∧
    288 * (r.ρ.bnd : ℤ) ^ 2 * (r.ρ.V - 1183 ^ 2) ≤ 10 ^ 8 * 285000000 ∧ (r.ρ.C0 ≤ 2 ^ 65 ∧ 100 * r.ρ.K1 ≤ 106 * 2 ^ 80)) r m
  have c0 := quot_mem c0 (by norm_num)
  have k1 := quot_mem k1 (by norm_num)
  have k2 := quot_sq_mem k2 (by norm_num)
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast] at c0 k1 k2
  exact ⟨g, V, ⟨c0.1, c0.2.trans_eq (by norm_num)⟩, k1, k2, room, energy, sizes⟩
end Ogive.Ints
