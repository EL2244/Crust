import MoulinTracked.Proof.Game.Close
import MoulinTracked.Proof.Game.Game
open MoulinTracked.Proof.Closing MoulinTracked.Rejection
open Finset
open scoped ENNReal
namespace MoulinTracked.Proof.Game
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs Moulin.Proof.Outcomes

theorem vt_le {ι J V E : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype E] {Y : Layout ι J}
    {A : ActsD Y V E} {ρ var B B₁ Smax cap gb cb ρ0 v : ℝ} {D : ℝ≥0∞} (hρ : 0 < ρ) (hvar : 0 < var) (h0 : 0 ≤ B) (h1 : B ≤ B₁)
    (hG : GateD ρ (1.0000005 * B) Smax cap gb cb ρ0 A)
    (hv : ∀ j a g, ENNReal.ofReal |A.v j a g| ≤ ENNReal.ofReal (ρ / √var) * D)
    (hc : (1.0000005 * B₁) ^ 2 / ρ ^ 2 ≤ v ∨ ∃ d : ℕ, D = d ∧ (d : ℝ) ^ 2 / var / ρ ^ 2 ≤ v) (j : J) (b : V) (g : ι) :
    A.one.vt ρ j b g ^ 2 ≤ v := by
  have e : A.one.vt ρ j b g ^ 2 = A.v j b g ^ 2 / ρ ^ 2 / ρ ^ 2 := by
    simp only [Acts.vt, ActsD.one, Pi.smul_apply, smul_eq_mul]; field_simp
  have r2 : 0 < ρ ^ 2 := by positivity
  rw [e]
  rcases hc with hc | ⟨d, rfl, hc⟩ <;> refine le_trans (div_le_div_of_nonneg_right ?_ r2.le) hc <;> rw [div_le_iff₀ r2]
  · have h2 : A.v j b g ^ 2 ≤ Moulin.Proof.Renyi.sq (A.v j b) :=
      single_le_sum (f := fun i => A.v j b i ^ 2) (fun i _ => sq_nonneg _) (mem_univ g)
    refine h2.trans ((hG.v_le j b).trans (mul_le_mul_of_nonneg_right ?_ r2.le))
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) h0) (mul_le_mul_of_nonneg_left h1 (by norm_num)) 2
  · have k0 : 0 ≤ ρ / √var := by positivity
    have h2 := hv j b g
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul k0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt hvar.le] at h3
    exact h3.trans_eq (by ring)

variable {Pub Sec : Type} [Fintype Pub] [Fintype Sec] [MeasurableSpace Pub] {m H : ℕ} {N : Source Pub Sec m}
  {W : PSrc Pub Sec (Fin H)} {ρ : ℝ} {mixed : Pub → Sec → Fin H → ℤ}
theorem row_of (t : Tie N W ρ mixed) {B₀ : ℝ} {D : ℝ≥0∞} (a : ℕ) {s u e : ℚ}
    (h : Old t.fits ρ (ρ / √N.variance) B₀ D fun O => Concl W ρ O a (1 + s) (1 + u) e)
    (p1 r1 p2 r2 p3 r3 c C E : ℕ) (x : ℚ)
    (chk : 0 < m ∧ 0 < a ∧ 0 ≤ s ∧ 0 ≤ u ∧ s ≤ p1 / 2 ^ r1 ∧ u ≤ p2 / 2 ^ r2 ∧ e ≤ p3 / 2 ^ r3 ∧
      c * (p1 / 2 ^ r1 / m + p2 / 2 ^ r2 : ℚ) ≤ a * x ∧ 0 ≤ x ∧ x ≤ 1024 ∧
      (1 + x / 1024 + (x / 1024) ^ 2) ^ 1024 ≤ C / 1000 ∧ c * (p3 / 2 ^ r3 / m : ℚ) ≤ 1 / 2 ^ E) :
    Row N B₀ D a (p1 / 2 ^ r1) (p2 / 2 ^ r2) (p3 / 2 ^ r3) c (C / 1000) (1 / 2 ^ E) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := chk
  have c5 := rc c5; have c6 := rc c6; have c7 := rc c7; have c8 := rc c8
  have c11 := rc c11; have c12 := rc c12
  push_cast at c5 c6 c7 c8 c11 c12
  have s0 : (0 : ℝ) ≤ s := by exact_mod_cast c3
  have u0 : (0 : ℝ) ≤ u := by exact_mod_cast c4
  refine ⟨general_of t h s0 u0 rfl (ofReal_le_two c5) (ofReal_le_two c6) (ofReal_le_two c7),
    numbers_of (general_of t h s0 u0 rfl (ENNReal.ofReal_le_ofReal c5) (ENNReal.ofReal_le_ofReal c6)
      (ENNReal.ofReal_le_ofReal c7)) c1 (by exact_mod_cast c2) (by positivity) (by positivity) (by positivity) c8
      ((exp_le_pow (r := 1024) (by exact_mod_cast c9) (by norm_num) (by exact_mod_cast c10)).trans (by push_cast; exact c11)) c12
      ?_ ?_⟩
  · simpa using ofReal_le_div (x := (C : ℝ) / 1000) (p := C) (q := 1000) (by norm_num) (by norm_num)
  · simp
end MoulinTracked.Proof.Game
