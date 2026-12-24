import Pingo.Game.Ramp.Proper
import Pingo.Game.Ramp.Round
import Common.Ladder.Proof.Rounded
/-! The deal against the reduction's draws, in both orders. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical Finset MeasureTheory Common Common.Gauss Pingo.Ramp JointTest Coin
open scoped ENNReal
variable {ρ : Row} {K : Pingo.Ramp} {a : ℝ × ℝ} {U : Finset (Fin ρ.N)}

instance : Countable (K.Draw ρ) := Function.Injective.countable (f := fun d : K.Draw ρ => (d.piece, d.est))
  fun ⟨_, _⟩ ⟨_, _⟩ e => by cases e; rfl
/-- The widths of the reduction's Gaussian. -/
def left (K : Pingo.Ramp) (ρ : Row) (a : ℝ × ℝ) : ℝ × ℝ :=
  (√((K.onRow ρ spread).1 - (1024 * a.1) ^ 2), √((K.onRow ρ spread).2 - (1024 * a.2) ^ 2))
theorem left_ne (keep : K.Keeps ρ a) : (left K ρ a).1 ≠ 0 ∧ (left K ρ a).2 ≠ 0 :=
  ⟨(Real.sqrt_pos.2 (by linarith [keep.room.1])).ne', (Real.sqrt_pos.2 (by linarith [keep.room.2])).ne'⟩
theorem mean_lift (f : RealPair) (F : (K.Draw ρ × Pair) × Pair → ℝ≥0∞) : mean (K.lift U a f) F = mean (K.draw ρ) fun d =>
    mean (around (left K ρ a) ((1024 : ℝ) • f + centre U (opened U d))) fun z =>
      F ((opened U d, frac (z + (opened U d).total)), int (z + (opened U d).total)) := by
  simp only [Pingo.Ramp.lift, mean_bind', mean_pure']; rfl
theorem measurable_near {σ : ℝ × ℝ} (h1 : σ.1 ≠ 0) (h2 : σ.2 ≠ 0) (u : RealPair) (Ψ : Pair → ℝ≥0∞) :
    Measurable fun f : RealPair => mean (around σ ((1024 : ℝ) • f + u)) Ψ := by
  refine Measurable.tsum fun z => Measurable.mul_const ?_ _
  simp only [around, indep₂_apply]
  exact (Finset.measurable_prod _ fun i _ => (measurable_gauss h1 _).comp (by fun_prop)).mul
    (Finset.measurable_prod _ fun i _ => (measurable_gauss h2 _).comp (by fun_prop))
theorem measurable_lift (keep : K.Keeps ρ a) (F : (K.Draw ρ × Pair) × Pair → ℝ≥0∞) :
    Measurable fun f : RealPair => mean (K.lift U a f) F := by
  simp only [mean_lift]
  exact Ladder.measurable_mean _ fun d => measurable_near (left_ne keep).1 (left_ne keep).2 _ _
theorem mean_around_add {σ : ℝ × ℝ} (h1 : σ.1 ≠ 0) (h2 : σ.2 ≠ 0) (u : RealPair) (t : Pair) (Ψ : Pair → ℝ≥0∞) :
    mean (around σ (u + real t)) Ψ = mean (around σ u) fun z => Ψ (z + t) := by
  have e (z : Pair) : around σ (u + real t) (z + t) = around σ u z := by
    refine (indep₂_apply ..).trans (Eq.trans ?_ (indep₂_apply ..).symm)
    refine congrArg₂ _ (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)
    · exact (gauss_add_int h1 (u.1 i) (t.1 i) (z.1 i + t.1 i)).trans (by rw [add_sub_cancel_right])
    · exact (gauss_add_int h2 (u.2 i) (t.2 i) (z.2 i + t.2 i)).trans (by rw [add_sub_cancel_right])
  generalize around σ (u + real t) = p, around σ u = p' at e
  rw [mean, mean, ← (Equiv.addRight t).tsum_eq]
  exact tsum_congr fun z => congrArg (· * Ψ (z + t)) (e z)
theorem frac_add (x r : Pair) : frac (x + (1024 : ℤ) • r) = frac x :=
  Prod.ext (funext fun _ => Int.add_mul_emod_self_left ..) (funext fun _ => Int.add_mul_emod_self_left ..)
theorem int_add (x r : Pair) : int (x + (1024 : ℤ) • r) = r + int x :=
  Prod.ext (funext fun _ => (Int.add_mul_ediv_left _ _ (by norm_num)).trans (add_comm ..))
    (funext fun _ => (Int.add_mul_ediv_left _ _ (by norm_num)).trans (add_comm ..))

/-- For each function of the open values and the key, the deal and the reduction on a rounded normal secret give nearly one mean. -/
theorem both (shape : Shape) (row : ρ ∈ rows) (keep : K.Keeps ρ a) (hU : #U = ρ.f) (Φ : K.Draw ρ × Pair → Pair → ℝ≥0∞) :
    let dealt := mean ((K.deal ρ shape).map fun d => (K.seen U d.1, d.2)) fun d => Φ d.1 d.2
    let sim := ∫⁻ e, mean (K.lift U a (Ladder.fraction e)) fun o => Φ o.1 (Ladder.rounded e + o.2) ∂(normal 5 a.1).prod (normal 6 a.2)
    dealt ≤ .ofReal (Real.exp (2⁻¹ ^ 209)) * sim ∧ sim ≤ .ofReal (Real.exp (2⁻¹ ^ 209)) * dealt := by
  intro dealt sim
  have size := Coin.Proof.rowSizes.2 ρ row
  obtain ⟨-, -, tn, -⟩ := size.corrupt; obtain ⟨ft, at', -⟩ := size.active
  obtain ⟨n1, n2⟩ := left_ne keep
  let Ψ (o : K.Draw ρ) (z : Pair) := Φ (o, frac (z + o.total)) (int (z + o.total))
  have e1 : dealt = mean (K.draw ρ) fun d => Ψ (opened U d) (hidden U d) := by
    simp only [dealt, Pingo.Ramp.deal, mean_map, mean_map', seen_deal shape _ keep.size (by omega) (at'.trans tn), Ψ, ← total_eq]
  have e2 : sim = mean (K.draw ρ) fun d => ∫⁻ e, mean (around (left K ρ a) ((1024 : ℝ) • e + centre U (opened U d))) (Ψ (opened U d))
      ∂(normal 5 a.1).prod (normal 6 a.2) := by
    have step (e : RealPair) : (mean (K.lift U a (Ladder.fraction e)) fun o => Φ o.1 (Ladder.rounded e + o.2)) = mean (K.draw ρ) fun d =>
        mean (around (left K ρ a) ((1024 : ℝ) • e + centre U (opened U d))) (Ψ (opened U d)) := by
      rw [mean_lift]
      refine congrArg _ (funext fun d => ?_)
      have : (1024 : ℝ) • e + centre U (opened U d) =
          (1024 : ℝ) • (Ladder.fraction e : RealPair) + centre U (opened U d) + real ((1024 : ℤ) • Ladder.rounded e) := by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [Ladder.fraction, Ladder.rounded, real] <;> ring
      rw [this, mean_around_add n1 n2]
      simp only [Ψ, add_right_comm _ ((1024 : ℤ) • Ladder.rounded e), frac_add, int_add]
    simp only [sim, step]
    rw [mean, ← tsum_congr fun d => lintegral_const_mul _ (measurable_near n1 n2 _ _), ← lintegral_tsum fun d =>
      ((measurable_near n1 n2 _ _).const_mul _).aemeasurable]
    rfl
  obtain ⟨l1, l2⟩ := law row keep hU Ψ
  have r (d : K.Draw ρ) := round_near keep.pos.1 keep.pos.2.1 keep.room.1 keep.room.2 (centre U (opened U d)) (Ψ (opened U d))
  have k : ENNReal.ofReal (Real.exp (2⁻¹ ^ 210)) * .ofReal (Real.exp (2⁻¹ ^ 230)) ≤ .ofReal (Real.exp (2⁻¹ ^ 209)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by norm_num))
  rw [e1, e2]
  refine ⟨l1.trans (le_trans ?_ (mul_le_mul_left k _)), le_trans ?_ (mul_le_mul_left k _)⟩
  · rw [mul_assoc, ← mean_mul _ (ENNReal.ofReal (Real.exp (2⁻¹ ^ 230)))]
    exact mul_le_mul_right (mean_mono _ fun d _ => (r d).1) _
  · rw [mul_comm (ENNReal.ofReal _), mul_assoc]
    exact (mean_mono _ fun d _ => (r d).2).trans ((mean_mul ..).trans_le (mul_le_mul_right l2 _))
end Pingo.Game.Ramp
