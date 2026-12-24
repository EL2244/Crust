import Graupel.Proof.BindWitSizes
import Graupel.Proof.NoiseMoveSbar
import Graupel.Proof.RowsMaps
import Graupel.Statement.Circuit.LastStage
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Graupel.Proof.Rows
open Graupel.Proof.Bind (ones)

theorem rounded_norm (spread : Spread) {x : RingSk} {q : ℕ} (r : Rounded x q) (σ : Emb) : ‖σ x‖ ≤ 21723 * q := by
  obtain ⟨v, rfl, b⟩ := r
  have z := size_le (by positivity) b
  have r : √30720 * √61440 ≤ 43445 := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_iff.2 (by norm_num)
  calc _ ≤ √30720 * (√61440 * ((1 / 2 + 1 / 2 ^ 30) * q)) := (spread.2 σ _).trans (by gcongr)
    _ ≤ 43445 * ((1 / 2 + 1 / 2 ^ 30) * q) := by rw [← mul_assoc]; gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr; norm_num
theorem integer_norm (spread : Spread) {x : RingSk} {q k : ℕ} (pos : 0 < q) (r : Rounded x q) (d : (q : RingSk) ∣ x - k) (σ : Emb) :
    ‖σ x‖ ≤ 1358 * q := by
  obtain ⟨v, rfl, b⟩ := r
  have e : RingSk.element (fun _ => -((k : ℤ) • ones)) = k := by
    rw [ring_held.2.2.2.1, RingOk.element_smul, Bind.elt_ones]; simp
  rw [← e, ← elt_sub, dvd_elt] at d
  have each (a : Fin 4) (j : Fin 15360) : (v a j : ℝ) ^ 2 ≤ ((1 / 2 + 1 / 2 ^ 30) * q) ^ 2 * (ones j : ℝ) ^ 2 := by
    by_cases t : j.val % 256 = 0
    · rw [ones, if_pos t, Int.cast_one, one_pow, mul_one]
      exact sq_le_sq' (abs_le.1 (b a j)).1 (abs_le.1 (b a j)).2
    · have : v a j = 0 := Int.eq_zero_of_abs_lt_dvd (by simpa [ones, t] using d a j) (by
        have : (0 : ℝ) < q := Nat.cast_pos.2 pos
        exact_mod_cast (show |(v a j : ℝ)| < q from (b a j).trans_lt (by linarith)))
      simp [this, ones, t]
  have z : size v ≤ √240 * ((1 / 2 + 1 / 2 ^ 30) * q) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (1 / 2 + 1 / 2 ^ 30) * q by positivity), ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ((sum_le_sum fun a _ => sum_le_sum fun j _ => each a j).trans (le_of_eq ?_))
    simp only [← mul_sum, ← Bind.norm_sq, Bind.norm_ones, sum_const, card_univ, Fintype.card_fin]
    ring
  have r : √30720 * √240 ≤ 2715.3 := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_iff.2 (by norm_num)
  calc _ ≤ √30720 * (√240 * ((1 / 2 + 1 / 2 ^ 30) * q)) := (spread.2 σ _).trans (by gcongr)
    _ ≤ 2715.3 * ((1 / 2 + 1 / 2 ^ 30) * q) := by rw [← mul_assoc]; gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr; norm_num
theorem rounded_phase (spread : Spread) {h : Hidden} (own : ∀ σ : Emb, ‖σ h.S‖ ≤ smax) {r : RingSk × RingSk} {q : ℕ} (r1 : Rounded r.1 q)
    (r2 : Rounded r.2 q) (σ : Emb) : ‖σ (h.phase false r)‖ ≤ 14006991 * q := by
  rw [phase_eq, map_add, map_mul]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  have := mul_le_mul (rounded_norm spread r2 σ) (own σ) (norm_nonneg _) (by positivity)
  have := rounded_norm spread r1 σ
  have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  simp only [under, Bool.false_eq_true, if_false, smax] at *
  linarith
end Graupel.Proof.Noise.Moves
