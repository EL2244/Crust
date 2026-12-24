import Rime.Proof.Figures.Rows
open Rime.Lemmas.SampleInBall
noncomputable section
namespace Rime.Constants
open Real Finset Shared.Games Filter Topology
open scoped ENNReal
open Rime.Lemmas.GaussianHints (mP gP dBar)
variable {α : Type}
theorem avg_le_avg (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : avg p f ≤ avg p g :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (h x)
theorem avg_add_const (p : PMF α) (f : α → ℝ≥0∞) (r : ℝ≥0∞) : avg p (fun x => f x + r) = avg p f + r := by
  simp only [avg, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem gP_zero (ω a M : ℝ) : gP ω a M 0 = 0 := by simp [gP, Lemmas.Renyi.Resp.gPlus]
namespace Shape
variable {s : Shape} {D : ℕ} (h : s.Fine D) (hR : Rises) {a : ℝ} (ha : 2 ≤ a)
theorem b_mono (h : s.Fine D) {Q Q' : ℝ} (hQ : Q ≤ Q') : s.b Q ≤ s.b Q' :=
  sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) h.Z_pos.le)
theorem b_pos (h : s.Fine D) {Q : ℝ} (hQ : 0 < Q) : 0 < s.b Q := sqrt_pos.2 (div_pos (by linarith) h.Z_pos)
theorem nom_pos (h : s.Fine D) : (0 : ℝ) < s.nom := by
  rcases Nat.eq_zero_or_pos s.nom with e | e
  · have := h.XE_pos; simp [e] at this
  · exact_mod_cast e
theorem xe_pos (h : s.Fine D) : 0 < s.XE := xe_pos.pos_of_mul_pos_of_pos_right' h.XE_pos (nom_pos h)
  where pos_of_mul_pos_of_pos_right' {x y : ℝ} (e : 0 < x * y) (hy : 0 < y) : 0 < x := (mul_pos_iff_of_pos_right hy).1 e
include h hR ha
theorem gP_bounds {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ s.XE) :
    0 ≤ gP s.ω a s.M (s.b (X * s.nom)) ∧ gP s.ω a s.M (s.b (X * s.nom)) ≤ gP s.ω a s.M s.bmax := by
  have top := hR s.ω a s.M s.bmax s.bmax h.ω_pos h.ω_lt ha h.one_lt_M h.bmax_pos le_rfl
  rcases h0.eq_or_lt with e | e
  · subst e; simp only [zero_mul, b, mul_zero, zero_div, sqrt_zero, gP_zero]; exact ⟨le_rfl, top.2.2.2⟩
  · have := hR s.ω a s.M _ s.bmax h.ω_pos h.ω_lt ha h.one_lt_M (b_pos h (mul_pos e (nom_pos h)))
      (b_mono h (mul_le_mul_of_nonneg_right h1 (nom_pos h).le))
    exact ⟨this.2.2.2, this.2.1⟩
theorem env_nonneg : 0 ≤ s.env a :=
  Real.iSup_nonneg fun X => mul_nonneg (gP_bounds h hR ha X.2.1 X.2.2).1 (exp_pos _).le
theorem gP_le_env {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ s.XE) : gP s.ω a s.M (s.b (X * s.nom)) ≤ s.env a * exp (s.lam * X) := by
  have bdd : BddAbove (Set.range fun X : Set.Icc 0 s.XE => gP s.ω a s.M (s.b (X * s.nom)) * exp (-(s.lam * X))) := by
    refine ⟨gP s.ω a s.M s.bmax, ?_⟩
    rintro _ ⟨X, rfl⟩
    have g := gP_bounds h hR ha X.2.1 X.2.2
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
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [gP_le_env h hR ha p.le u]) hK)))
  rcases h0.eq_or_lt with e | e
  · subst e
    have c : Continuous fun X : ℝ => (1 : ℝ≥0∞) + .ofReal (K * (s.env a * exp (s.lam * X) + R)) :=
      continuous_const.add (ENNReal.continuous_ofReal.comp (by fun_prop))
    rw [zero_div]
    refine ge_of_tendsto ((c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT (xe_pos h)] with X hX using at' X hX.1 (mul_pos hX.1 hn).le hX.2.le
  · exact at' _ (div_pos e hn) (by rw [div_mul_cancel₀ _ hn.ne']) ((div_le_iff₀ hn).2 h1)
end Shape
theorem mean_le (hP : Picks) {g : Table} (hg : EvenTable g) (hidden t C) (x : Challenge → ℝ) {u R T : ℝ} (hu : 0 ≤ u) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hs : ∑ c ∈ ball 49, exp (x c) ≤ #(ball 49) * T) {f : Challenge → ℝ} (hf : ∀ c, f c ≤ u * exp (x c) + R) :
    avg (pickLaw g hidden t C) (·.elim 0 fun c => .ofReal (f c)) ≤ .ofReal (8 * (1 + 2 ^ (-74 : ℤ)) * (u * T) + R) := by
  have h1 : avg (pickLaw g hidden t C) (·.elim 0 fun c => .ofReal (f c)) ≤
      avg (pickLaw g hidden t C) (fun o => o.elim 0 (fun c => .ofReal (u * exp (x c))) + .ofReal R) := avg_le_avg _ fun
    | none => zero_le
    | some c => (ENNReal.ofReal_le_ofReal (hf c)).trans ENNReal.ofReal_add_le
  rw [avg_add_const] at h1
  have h2 := (hP g hidden t C hg).2.2 fun c => .ofReal (u * exp (x c))
  have h3 : (∑ c ∈ ball 49 with admissible c, ENNReal.ofReal (u * exp (x c))) / #(ball 49) ≤ .ofReal (u * T) := by
    refine ENNReal.div_le_of_le_mul ((sum_le_sum_of_subset (filter_subset _ _)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity, ← mul_sum, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hs hu])
  refine h1.trans ((add_le_add (h2.trans (mul_le_mul' le_rfl h3)) le_rfl).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_add (by positivity) hR, ENNReal.ofReal_mul (p := 8 * _) (by positivity), ENNReal.ofReal_mul (p := 8) (by norm_num),
    ENNReal.ofReal_ofNat]
end Rime.Constants
