import Ml87.Pingo.Proof.Base.Relation.Integers
import Ml87.Pingo.Proof.Base.Relation.Wrap
-- A copy of `Pingo.Relation.Proof.Reals`, cut to what is used here.
/-! # The score in real numbers -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores
open scoped RealInnerProductSpace

theorem norm_real_le {n : ℕ} {v : Fin n → ℤ} {b : ℕ} (h : ∑ i, v i ^ 2 ≤ (b : ℤ) ^ 2) : ‖real v‖ ≤ b := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
  simp only [real, Real.norm_eq_abs, sq_abs]
  exact_mod_cast h

theorem Ceilings.mem {q : ℕ → ℝ} (h : Ceilings q) (l : Fin 16) : (ends l : ℝ) - 1 < 2 ^ 12 * q l ∧ 2 ^ 12 * q l ≤ ends l := by
  exact_mod_cast Int.ceil_eq_iff.1 (h l l.2)

theorem Ceilings.mono {q : ℕ → ℝ} (h : Ceilings q) {l l' : ℕ} (hl : l ≤ l') (hl' : l' < 16) : q l ≤ q l' := by
  rcases hl.eq_or_lt with rfl | hl
  · rfl
  have rise : ∀ l l' : Fin 16, l < l' → ends l + 1 ≤ ends l' := by decide +kernel
  have a := (h.mem ⟨l, by omega⟩).2
  have b := (h.mem ⟨l', hl'⟩).1
  have c : (ends l : ℝ) + 1 ≤ ends l' := by exact_mod_cast rise ⟨l, by omega⟩ ⟨l', hl'⟩ hl
  simp only at a b
  linarith

theorem scaled_inner (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (k a : Glaze.Vec 257) :
    ⟪varpi⁻¹ • k, O ((2 ^ 13 : ℝ)⁻¹ • a)⟫ = delta / 2 ^ 27 * ⟪k, O a⟫ := by
  have := delta_pos
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, varpi]
  field_simp

theorem gap_le {η θ z : ℤ} (h : η ^ 2 ≤ θ ^ 2 - z) (hz : |z| ≤ rest) (hθ : 2 ^ 63 ≤ θ) : |η| ≤ θ + 2 ^ 32 := by
  refine abs_le_of_sq_le_sq' ?_ (by omega) |> abs_le.2
  have := (abs_le.1 hz).1
  rw [rest] at this
  nlinarith

theorem reals_holds : Reals := fun r P s l q O h hq hO hs hz hl => by
  obtain ⟨l', F⟩ := integers_holds r P s hs
  obtain rfl := F.names.unique hl
  set k := keyOf r P.c s.kappa
  have kk : s.key P = k := F.key.1
  have hk : ‖real k‖ ≤ r.Bt := norm_real_le (kk ▸ F.key.2)
  have ha : ‖real s.a‖ ≤ 8200 := by exact_mod_cast norm_real_le (b := 8200) (F.norm.trans (by norm_num))
  have hw := hO (real s.a)
  set w : Glaze.Vec 257 := WithLp.toLp 2 fun i => ∑ t, (P.matrix i t : ℝ) / 2 ^ 24 * real s.a t with hwd
  set iw : ℝ := ⟪real k, w⟫ with hiw
  set ip : ℝ := ⟪real k, O (real s.a)⟫ with hip
  have bt : (0 : ℝ) ≤ r.Bt := Nat.cast_nonneg _
  have ψ : (s.later .product : ℝ) = 2 ^ 24 * iw := by
    have := hs .r7
    simp only [left, right, kk, Int.cast_id] at this
    rw [this, hiw, hwd, PiLp.inner_apply, mul_sum]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    simp only [real, RCLike.inner_apply, conj_trivial, mul_sum, sum_mul]
    exact sum_congr rfl fun t _ => by ring
  have d1 : |iw - ip| ≤ r.Bt * (3 / 10 ^ 5 * 8200) := by
    rw [hiw, hip, ← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul hk (hw.trans ?_) (norm_nonneg _) bt)
    rw [near]; gcongr
  have d2 : |ip| ≤ r.Bt * 8200 := (abs_real_inner_le_norm _ _).trans (by
    rw [O.norm_map]; exact mul_le_mul hk ha (norm_nonneg _) bt)
  obtain ⟨q1, q2⟩ := hq.mem l'
  obtain ⟨e1, e2⟩ := ends_mem l'
  have e1 : (63636 : ℝ) ≤ ends l' := by exact_mod_cast e1
  have e2 : (ends l' : ℝ) ≤ 98377 := by exact_mod_cast e2
  have r0 : (0 : ℝ) ≤ s.later .radius := by exact_mod_cast F.radius.1
  have r1 : (s.later .radius : ℝ) ≤ ends l' := by exact_mod_cast F.radius.2
  set ρ : ℝ := s.later .radius / 2 ^ 12 with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  have ρ1 : ρ ≤ 98377 / 2 ^ 12 := by rw [hρ]; linarith
  set ϱ := min ρ (q l') with hϱ
  have m1 : ϱ ≤ ρ := min_le_left _ _
  have m2 : ρ - 1 / 2 ^ 12 ≤ ϱ := le_min (by linarith) (by rw [hρ]; linarith)
  refine ⟨ϱ, ⟨le_min ρ0 (by linarith), min_le_right _ _⟩, ?_⟩
  rw [scaled_inner, ← hip]
  have gap : |(s.later .gap : ℝ)| ≤ r.theta + 2 ^ 32 := by exact_mod_cast gap_le F.gap hz h.le_theta
  have η : (s.later .gap : ℝ) = 2 ^ 63 * (s.score P : ℤ) + r.half + 2 ^ 36 * ρ * iw := by
    have := hs .r8
    simp only [left, right] at this
    rw [this, hρ]; push_cast; rw [ψ]; ring
  have half := h.half_near
  have theta := h.theta_le
  have δ0 := delta_pos
  set c : ℝ := 2 ^ 63 / delta with hc
  have c0 : 0 < c := by positivity
  have cδ : c * delta = 2 ^ 63 := by rw [hc]; field_simp
  rcases Nat.eq_zero_or_pos r.Bt with z | z
  · have d0 : dev r = 0 := by rw [dev, z]; simp
    have p0 : ip = 0 := by simpa [z] using d2
    have w0 : iw = 0 := by simpa [z, p0] using d1
    rw [d0] at half theta
    rw [mu, d0, p0]
    have cl : c ≤ 2 ^ 72 := by rw [hc, div_le_iff₀ δ0]; linarith [delta_gt]
    have n2 : |((s.score P : ℤ) : ℝ)| < 2 := by
      rw [η, w0] at gap
      rw [abs_le] at gap half
      rw [abs_lt]
      constructor <;> nlinarith
    have n1 : |((s.score P : ℤ) : ℝ)| ≤ 1 := by
      have : |s.score P| < 2 := by exact_mod_cast n2
      exact_mod_cast Int.lt_add_one_iff.1 this
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, sub_zero, add_zero]
    rw [abs_mul, abs_of_pos δ0]
    nlinarith
  have b1 : (1 : ℝ) ≤ r.Bt := by exact_mod_cast z
  refine le_of_mul_le_mul_left ?_ c0
  have split : c * ((s.score P : ℤ) * delta - (-dev r ^ 2 / 2 - ϱ * (delta / 2 ^ 27 * ip))) =
      s.later .gap - (r.half - c * (dev r ^ 2 / 2)) - 2 ^ 36 * (ρ * (iw - ip) + (ρ - ϱ) * ip) := by
    linear_combination ((s.score P : ℤ) + ϱ * ip / 2 ^ 27) * cδ - η
  have t1 : |ρ * (iw - ip)| ≤ 98377 / 2 ^ 12 * (r.Bt * (3 / 10 ^ 5 * 8200)) := by
    rw [abs_mul, abs_of_nonneg ρ0]; gcongr
  have t2 : |(ρ - ϱ) * ip| ≤ 1 / 2 ^ 12 * (r.Bt * 8200) := by
    rw [abs_mul, abs_of_nonneg (by linarith)]; gcongr; linarith
  have room : c * mu r = c * (delta + 0.0226 * dev r + 1 / 10 ^ 5) + 2 ^ 49 / 1000 * r.Bt := by
    rw [mu, dev_eq]
    linear_combination (r.Bt / 2 ^ 14 / 1000 : ℝ) * cδ
  rw [← abs_of_pos c0, ← abs_mul, abs_of_pos c0, split, room]
  rw [abs_le] at gap half t1 t2 ⊢
  constructor <;> linarith [gap.1, gap.2, half.1, half.2, t1.1, t1.2, t2.1, t2.2]

end Pingo.Relation
