import Rime.Mldsa87.Masked.Proof.Figures.Spec
import Rime.Mldsa87.Proof.Figures.Bridge
import Rime.Proof.Figures.Mean
import Rime.Proof.Figures.Smooth
open Rime.Constants Rime.Mldsa87.MaskedForm.Numbers
noncomputable section
namespace Rime.Mldsa87.MaskedForm
open Real Finset Shared.Games Filter Topology Rime.Mldsa87.MaskedForm.Constants
open scoped ENNReal
open Rime.Lemmas.GaussianHints (mP gP dBar)
open Rime.Lemmas.Renyi.Resp (e1 etaPlus ps kappa)
open Rime.Constants (ps_le rises gP_zero)

instance (v₁ v₂) : Decidable (Fits v₁ v₂) := by unfold Fits; infer_instance
instance : ∀ d, Decidable (FitsDist d) | .gauss a b => inferInstanceAs (Decidable (Fits (a, 256) (b, 256))) | .uniform => isTrue trivial
instance (ρ : Row) : Decidable ρ.Fine := by
  unfold Row.Fine Shape.Rejects Shape.Checks Row.Uncut; infer_instance
namespace Constants
theorem rows_fine : Rows := by unfold Rows; decide +kernel
theorem refuses : Refuses := by unfold Refuses; decide +kernel
theorem eps_pos : 0 < eps := Rime.Constants.eps_pos
theorem ec_eq : ec = e1 eps := rfl
theorem one_le_ec : 1 ≤ ec := Rime.Constants.one_le_ec
theorem ec_le : ec ≤ 1.01 := Rime.Constants.ec_le
theorem _root_.Rime.Mldsa87.MaskedForm.Numbers.dMasked_le : 0 ≤ Numbers.dMasked ∧ Numbers.dMasked ≤ 1 / 10 := Constants.dMasked_le
namespace Shape
variable {s : Shape} (h : s.Rejects)
section
include h
theorem Rejects.V_pos : (0 : ℝ) < s.V := by have := h.1; exact_mod_cast (by omega : 0 < s.V)
theorem Rejects.Z_pos : (0 : ℝ) < s.Z := by have := h.2.1; exact_mod_cast (by omega : 0 < s.Z)
theorem Rejects.L_pos : 0 < s.L := by have := h.2.1; have := h.2.2.2.2.1; omega
theorem Rejects.one_lt_M : 1 < s.M := one_lt_exp_iff.2 (div_pos (by exact_mod_cast h.L_pos) h.Z_pos)
theorem Rejects.M_le : s.M ≤ 3 := by
  have : (s.L : ℝ) / s.Z ≤ 1 := (div_le_one h.Z_pos).2 (by exact_mod_cast h.2.2.2.1)
  exact (exp_le_exp.2 this).trans (by linarith [exp_one_lt_d9])
theorem Rejects.XE_pos : 0 < s.XE * s.nom := by unfold XE; exact_mod_cast h.2.2.2.2.2.1
theorem Rejects.bmax_le : s.bmax ≤ 1 / 8 := by
  have : 2 * (s.XE * s.nom) / s.Z ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 h.2.2.2.2.2.2; unfold XE; push_cast at this; exact this
  exact sqrt_le_iff.2 ⟨by norm_num, this.trans (by norm_num)⟩
theorem Rejects.bmax_pos : 0 < s.bmax := sqrt_pos.2 (div_pos (by linarith [h.XE_pos]) h.Z_pos)
theorem Rejects.ω_pos : 0 < s.ω := by have := h.V_pos; unfold ω; positivity
theorem Rejects.ω_sq : s.ω ^ 2 ≤ 1 / 50 := by
  have hV : (50 * 941 ^ 2 : ℝ) ≤ s.V := by exact_mod_cast h.1
  unfold ω; rw [div_pow, sq_sqrt (by positivity), div_le_iff₀ (by linarith)]; linarith
theorem Rejects.ω_lt : s.ω < 1 := by nlinarith [h.ω_sq, h.ω_pos]
theorem Rejects.mP_le {b : ℝ} (h0 : 0 < b) (hb : b ≤ s.bmax) : s.M * mP s.ω s.M b ≤ 0.06 := by
  have hM := h.one_lt_M; have hw := h.ω_sq; have hb8 := hb.trans h.bmax_le
  have hg : (0.9 : ℝ) ≤ √(1 - s.ω ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  have hk : 0 ≤ kappa s.M b := by
    have hL : (1 / 128 : ℝ) ≤ s.L / s.Z := by
      rw [le_div_iff₀ h.Z_pos]; have : (s.Z : ℝ) ≤ 128 * s.L := by exact_mod_cast h.2.2.2.2.1
      linarith
    unfold kappa M; rw [log_exp]; exact div_nonneg (by nlinarith) h0.le
  have hp := ps_le (mul_nonneg hk (sqrt_nonneg (1 - s.ω ^ 2)))
  have hp0 := Lemmas.Renyi.Resp.ps_nonneg (kappa s.M b * √(1 - s.ω ^ 2))
  have hq : b / √(1 - s.ω ^ 2) ≤ 0.14 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have e : s.M * mP s.ω s.M b = b / √(1 - s.ω ^ 2) * ps (kappa s.M b * √(1 - s.ω ^ 2)) := by
    unfold mP etaPlus; field_simp
  rw [e]; nlinarith [div_nonneg h0.le (sqrt_nonneg (1 - s.ω ^ 2))]
theorem Rejects.dBar_le {b : ℝ} (h0 : 0 < b) (hb : b ≤ s.bmax) : dBar eps s.ω s.M Numbers.dMasked b ≤ 1 / 2 := by
  have := h.mP_le h0 hb; have e := ec_le; have e' := one_le_ec; rw [ec_eq] at e e'
  have := h.M_le; have := h.one_lt_M; have := Numbers.dMasked_le
  have h1 : s.M * (mP s.ω s.M b + Numbers.dMasked) ≤ 0.46 := by nlinarith
  unfold dBar; rw [mul_assoc]
  by_cases hn : 0 ≤ s.M * (mP s.ω s.M b + Numbers.dMasked)
  · nlinarith
  · nlinarith
end
variable {a : ℝ} (ha : 2 ≤ a)
theorem b_mono (h : s.Rejects) {Q Q' : ℝ} (hQ : Q ≤ Q') : s.b Q ≤ s.b Q' :=
  sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) h.Z_pos.le)
theorem b_pos (h : s.Rejects) {Q : ℝ} (hQ : 0 < Q) : 0 < s.b Q := sqrt_pos.2 (div_pos (by linarith) h.Z_pos)
theorem nom_pos (h : s.Rejects) : (0 : ℝ) < s.nom := by
  rcases Nat.eq_zero_or_pos s.nom with e | e
  · have := h.XE_pos; simp [e] at this
  · exact_mod_cast e
theorem xe_pos (h : s.Rejects) : 0 < s.XE := xe_pos.pos_of_mul_pos_of_pos_right' h.XE_pos (nom_pos h)
  where pos_of_mul_pos_of_pos_right' {x y : ℝ} (e : 0 < x * y) (hy : 0 < y) : 0 < x := (mul_pos_iff_of_pos_right hy).1 e
include h ha
theorem gP_bounds {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ s.XE) :
    0 ≤ gP s.ω a s.M (s.b (X * s.nom)) ∧ gP s.ω a s.M (s.b (X * s.nom)) ≤ gP s.ω a s.M s.bmax := by
  have top := rises s.ω a s.M s.bmax s.bmax h.ω_pos h.ω_lt ha h.one_lt_M h.bmax_pos le_rfl
  rcases h0.eq_or_lt with e | e
  · subst e; simp only [zero_mul, b, mul_zero, zero_div, sqrt_zero, gP_zero]; exact ⟨le_rfl, top.2.2.2⟩
  · have := rises s.ω a s.M _ s.bmax h.ω_pos h.ω_lt ha h.one_lt_M (b_pos h (mul_pos e (nom_pos h)))
      (b_mono h (mul_le_mul_of_nonneg_right h1 (nom_pos h).le))
    exact ⟨this.2.2.2, this.2.1⟩
theorem env_nonneg : 0 ≤ s.env a :=
  Real.iSup_nonneg fun X => mul_nonneg (gP_bounds h ha X.2.1 X.2.2).1 (exp_pos _).le
theorem gP_le_env {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ s.XE) : gP s.ω a s.M (s.b (X * s.nom)) ≤ s.env a * exp (s.lam * X) := by
  have bdd : BddAbove (Set.range fun X : Set.Icc 0 s.XE => gP s.ω a s.M (s.b (X * s.nom)) * exp (-(s.lam * X))) := by
    refine ⟨gP s.ω a s.M s.bmax, ?_⟩
    rintro _ ⟨X, rfl⟩
    have g := gP_bounds h ha X.2.1 X.2.2
    have e : exp (-(s.lam * (X : ℝ))) ≤ 1 := exp_le_one_iff.2 (by have := X.2.1; simp only [Left.neg_nonpos_iff]; positivity)
    exact (mul_le_of_le_one_right g.1 e).trans g.2
  have := mul_le_mul_of_nonneg_right (le_ciSup bdd ⟨X, h0, h1⟩) (exp_pos (s.lam * X)).le
  rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
theorem under_env {m : ℝ≥0∞} {K R E : ℝ} (hK : 0 ≤ K) (h0 : 0 ≤ E) (h1 : E ≤ s.XE * s.nom)
    (hm : ∀ b, 0 < b → s.b E ≤ b → b ≤ s.bmax → m ≤ 1 + .ofReal (K * (gP s.ω a s.M b + R))) :
    m ≤ 1 + .ofReal (K * (s.env a * exp (s.lam * (E / s.nom)) + R)) := by
  have hn := nom_pos h
  have at' : ∀ X, 0 < X → E ≤ X * s.nom → X ≤ s.XE → m ≤ 1 + .ofReal (K * (s.env a * exp (s.lam * X) + R)) := fun X p l u =>
    (hm _ (b_pos h (mul_pos p hn)) (b_mono h l) (b_mono h (mul_le_mul_of_nonneg_right u hn.le))).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [gP_le_env h ha p.le u]) hK)))
  rcases h0.eq_or_lt with e | e
  · subst e
    have c : Continuous fun X : ℝ => (1 : ℝ≥0∞) + .ofReal (K * (s.env a * exp (s.lam * X) + R)) :=
      continuous_const.add (ENNReal.continuous_ofReal.comp (by fun_prop))
    rw [zero_div]
    refine ge_of_tendsto ((c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT (xe_pos h)] with X hX using at' X hX.1 (mul_pos hX.1 hn).le hX.2.le
  · exact at' _ (div_pos e hn) (by rw [div_mul_cancel₀ _ hn.ne']) ((div_le_iff₀ hn).2 h1)
end Shape
end Constants
end Rime.Mldsa87.MaskedForm
