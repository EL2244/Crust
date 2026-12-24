import Refine.Glaze.Proof.Normal
/-! # A series that is monotone up to its roundings -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Nm
namespace Pn
/-- Bounds (D, e) on the change of the two values of Clenshaw's rule: D for each unit of change in t, and e for roundings. -/
def lip (τ : ℤ) : List ℤ → (ℤ × ℤ) × (ℤ × ℤ)
  | [] => ((0, 0), (0, 0))
  | _ :: c => let p := lip τ c
    ((2 * τ * p.1.1 / 2 ^ 112 + 1 + 2 * (cap c τ).1 + p.2.1, 2 * τ * p.1.2 / 2 ^ 112 + 2 + p.2.2), p.1)

theorem step_le {W τ t t' u u' v v' B D₁ e₁ D₂ e₂ x D e : ℤ} (hW : 0 < W) (ht : |t| ≤ τ) (hB : |u'| ≤ B)
    (h₁ : W * |u - u'| ≤ D₁ * |t - t'| + W * e₁) (h₂ : W * |v - v'| ≤ D₂ * |t - t'| + W * e₂)
    (hD : 2 * τ * D₁ + W * (2 * B + D₂) ≤ W * D) (he : 2 * τ * e₁ + W * (1 + e₂) ≤ W * e) :
    W * |(x + 2 * t * u / W - v) - (x + 2 * t' * u' / W - v')| ≤ D * |t - t'| + W * e := by
  have a := Int.mul_ediv_add_emod (2 * t * u) W
  have b := Int.mul_ediv_add_emod (2 * t' * u') W
  have a1 := Int.emod_nonneg (2 * t * u) hW.ne'
  have a2 := Int.emod_lt_of_pos (2 * t * u) hW
  have b1 := Int.emod_nonneg (2 * t' * u') hW.ne'
  have b2 := Int.emod_lt_of_pos (2 * t' * u') hW
  generalize 2 * t * u / W = p at *
  generalize 2 * t' * u' / W = p' at *
  generalize 2 * t * u % W = r at *
  generalize 2 * t' * u' % W = r' at *
  have hτ : 0 ≤ τ := (abs_nonneg _).trans ht
  have hδ := abs_nonneg (t - t')
  have key : W * |(x + p - v) - (x + p' - v')| ≤ 2 * τ * |u - u'| + 2 * B * |t - t'| + W + W * |v - v'| := by
    have e : W * ((x + p - v) - (x + p' - v')) = 2 * (t * (u - u')) + 2 * ((t - t') * u') + (r' - r) - W * (v - v') := by
      linear_combination a - b
    have c1 : |t * (u - u')| ≤ τ * |u - u'| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    have c2 : |(t - t') * u'| ≤ |t - t'| * B := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB hδ
    have c3 : |W * (v - v')| = W * |v - v'| := by rw [abs_mul, abs_of_pos hW]
    rw [← abs_of_pos hW, ← abs_mul, abs_of_pos hW, e, ← c3, abs_le]
    have := abs_le.1 c1; have := abs_le.1 c2
    have := le_abs_self (W * (v - v')); have := neg_abs_le (W * (v - v'))
    constructor <;> linarith
  refine le_of_mul_le_mul_left ?_ hW
  have k1 := mul_le_mul_of_nonneg_left key hW.le
  have k2 := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * τ by omega)
  have k3 := mul_le_mul_of_nonneg_left h₂ hW.le
  have k4 := mul_le_mul_of_nonneg_right hD hδ
  have k5 := mul_le_mul_of_nonneg_left he hW.le
  nlinarith [k1, k2, k3, k4, k5]

theorem lip_le {τ t t' : ℤ} (ht : |t| ≤ τ) (ht' : |t'| ≤ τ) (c : List ℤ) :
    2 ^ 112 * |(terms c t).1 - (terms c t').1| ≤ (lip τ c).1.1 * |t - t'| + 2 ^ 112 * (lip τ c).1.2 ∧
    2 ^ 112 * |(terms c t).2 - (terms c t').2| ≤ (lip τ c).2.1 * |t - t'| + 2 ^ 112 * (lip τ c).2.2 := by
  induction c with
  | nil => simp [terms, lip]
  | cons x c ih =>
    refine ⟨step_le (by positivity) ht (terms_le ht' c).1 ih.1 ih.2 ?_ ?_, ih.1⟩
    · show _ ≤ 2 ^ 112 * (2 * τ * (lip τ c).1.1 / 2 ^ 112 + 1 + 2 * (cap c τ).1 + (lip τ c).2.1)
      generalize 2 * τ * (lip τ c).1.1 = z; omega
    · show _ ≤ 2 ^ 112 * (2 * τ * (lip τ c).1.2 / 2 ^ 112 + 2 + (lip τ c).2.2)
      generalize 2 * τ * (lip τ c).1.2 = z; omega

/-- The linear term outweighs the change of all others, and the roundings stay under 2^50. -/
def Steady (c : List ℤ) (τ : ℤ) : Prop :=
  let p := lip τ c.tail
  let S := (cap c.tail τ).1 - |c.tail.headD 0|
  c.tail ≠ [] ∧ τ * p.1.1 + 2 ^ 112 * (p.2.1 + S) ≤ 2 ^ 112 * |c.tail.headD 0| ∧ τ * p.1.2 + 2 ^ 112 * (1 + p.2.2) ≤ 2 ^ 112 * 2 ^ 50
instance (c τ) : Decidable (Steady c τ) := by unfold Steady; infer_instance

theorem first_near {t τ : ℤ} (ht : |t| ≤ τ) (x : ℤ) (c : List ℤ) : |(terms (x :: c) t).1 - x| ≤ (cap (x :: c) τ).1 - |x| := by
  have ih := terms_le ht c
  have h1 := abs_le.1 (div_le (t := 2 * t) (τ := 2 * τ) (by rw [abs_mul, abs_two]; omega) ih.1)
  have h2 := abs_le.1 ih.2
  show |x + 2 * t * (terms c t).1 / 2 ^ 112 - (terms c t).2 - x| ≤ |x| + 2 * τ * (cap c τ).1 / 2 ^ 112 + 1 + (cap c τ).2 - |x|
  rw [abs_le]; constructor <;> omega

theorem turn_sign {W τ t t' u u' v v' D₁ e₁ D₂ e₂ x S E y : ℤ} (hW : 0 < W) (ht : |t| ≤ τ) (h : t ≤ t') (hS : |u' - x| ≤ S)
    (h₁ : W * |u - u'| ≤ D₁ * |t - t'| + W * e₁) (h₂ : W * |v - v'| ≤ D₂ * |t - t'| + W * e₂)
    (hD : τ * D₁ + W * (D₂ + S) ≤ W * |x|) (he : τ * e₁ + W * (1 + e₂) ≤ W * E) :
    (0 ≤ x → y + t * u / W - v ≤ y + t' * u' / W - v' + E) ∧ (x ≤ 0 → y + t' * u' / W - v' ≤ y + t * u / W - v + E) := by
  have a := Int.mul_ediv_add_emod (t * u) W
  have b := Int.mul_ediv_add_emod (t' * u') W
  have a1 := Int.emod_nonneg (t * u) hW.ne'
  have a2 := Int.emod_lt_of_pos (t * u) hW
  have b1 := Int.emod_nonneg (t' * u') hW.ne'
  have b2 := Int.emod_lt_of_pos (t' * u') hW
  generalize t * u / W = p at *
  generalize t' * u' / W = p' at *
  generalize t * u % W = r at *
  generalize t' * u' % W = r' at *
  have hτ : 0 ≤ τ := (abs_nonneg _).trans ht
  rw [abs_sub_comm t t', abs_of_nonneg (sub_nonneg.2 h)] at h₁ h₂
  have hδ : 0 ≤ t' - t := sub_nonneg.2 h
  have key : |W * ((p' - v') - (p - v)) - (t' - t) * x| ≤ τ * |u - u'| + (t' - t) * S + W + W * |v - v'| := by
    have e : W * ((p' - v') - (p - v)) - (t' - t) * x = -(t * (u - u')) + (t' - t) * (u' - x) + (r - r') + W * (v - v') := by
      linear_combination b - a
    have c1 : |t * (u - u')| ≤ τ * |u - u'| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    have c2 : |(t' - t) * (u' - x)| ≤ (t' - t) * S := by
      rw [abs_mul, abs_of_nonneg hδ]; exact mul_le_mul_of_nonneg_left hS hδ
    have c3 : |W * (v - v')| = W * |v - v'| := by rw [abs_mul, abs_of_pos hW]
    rw [e, ← c3, abs_le]
    have := abs_le.1 c1; have := abs_le.1 c2
    have := le_abs_self (W * (v - v')); have := neg_abs_le (W * (v - v'))
    constructor <;> linarith
  have k2 := mul_le_mul_of_nonneg_left h₁ hτ
  have k3 := mul_le_mul_of_nonneg_left h₂ hW.le
  have k4 := mul_le_mul_of_nonneg_left hD hδ
  have k5 := mul_le_mul_of_nonneg_left he hW.le
  have all : W * |W * ((p' - v') - (p - v)) - (t' - t) * x| ≤ W * ((t' - t) * |x| + W * E) := by
    have k1 := mul_le_mul_of_nonneg_left key hW.le
    nlinarith [k1, k2, k3, k4, k5]
  have all := abs_le.1 (le_of_mul_le_mul_left all hW)
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [abs_of_nonneg hx] at all
    have : W * (-E) ≤ W * ((p' - v') - (p - v)) := by linarith [all.1]
    have := le_of_mul_le_mul_left this hW
    omega
  · rw [abs_of_nonpos hx] at all
    have : W * ((p' - v') - (p - v)) ≤ W * E := by linarith [all.2]
    have := le_of_mul_le_mul_left this hW
    omega

theorem Steady.turn {c τ} (h : Steady c τ) {t t' : ℤ} (ht : |t| ≤ τ) (ht' : |t'| ≤ τ) (le : t ≤ t') :
    (0 ≤ c.tail.headD 0 → Normal.chebyshev c t ≤ Normal.chebyshev c t' + 2 ^ 50) ∧
    (c.tail.headD 0 ≤ 0 → Normal.chebyshev c t' ≤ Normal.chebyshev c t + 2 ^ 50) := by
  obtain ⟨ne, hD, he⟩ := h
  have l := lip_le ht ht' c.tail
  have hS : |(terms c.tail t').1 - c.tail.headD 0| ≤ (cap c.tail τ).1 - |c.tail.headD 0| := by
    cases e : c.tail with
    | nil => exact absurd e ne
    | cons x d => exact first_near ht' x d
  exact turn_sign (y := c.headD 0) (by positivity) ht le hS l.1 l.2 hD he

/-- Between two points the series lies between its values there, up to 2^50. -/
theorem Steady.between {c τ} (h : Steady c τ) {a t b : ℤ} (ha : -τ ≤ a) (h1 : a ≤ t) (h2 : t ≤ b) (hb : b ≤ τ) :
    min (Normal.chebyshev c a) (Normal.chebyshev c b) - 2 ^ 50 ≤ Normal.chebyshev c t ∧
    Normal.chebyshev c t ≤ max (Normal.chebyshev c a) (Normal.chebyshev c b) + 2 ^ 50 := by
  have x := h.turn (t := a) (t' := t) (by rw [abs_le]; omega) (by rw [abs_le]; omega) h1
  have y := h.turn (t := t) (t' := b) (by rw [abs_le]; omega) (by rw [abs_le]; omega) h2
  rcases le_total 0 (c.tail.headD 0) with s | s
  · have := x.1 s; have := y.1 s; omega
  · have := x.2 s; have := y.2 s; omega

theorem log2_steady : Steady (ints tables.LOG2.val) (2 ^ 112) := by unfold tables.LOG2; decide +kernel
theorem low_steady : ∀ i < 7, Steady (ints (tables.RADIUS_LOW.val[i]!).val) (2 ^ 112 + 2 ^ 60) := by
  unfold tables.RADIUS_LOW; decide +kernel
theorem high_steady : ∀ i < 7, Steady (ints (tables.RADIUS_HIGH.val[i]!).val) (2 ^ 112 + 2 ^ 60) := by
  unfold tables.RADIUS_HIGH; decide +kernel
end Pn

end Refine.Glaze
