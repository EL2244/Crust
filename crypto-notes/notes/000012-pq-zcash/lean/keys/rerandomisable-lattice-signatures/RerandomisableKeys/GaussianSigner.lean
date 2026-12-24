import RerandomisableKeys.SignerTrialBound
import RerandomisableKeys.SecondMomentRetry
/-! The Gaussian signer gives a Wit: tables that are functions of (a, V) with the bounds of Pub, eps above the Poisson sum at V0.
    shift_law gives the premise of view_bound on views. -/
namespace EitherOrderSigning.ManyMessageSet
open Real Classical
open scoped ENNReal
variable {Y I E : Type} [AddCommGroup Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- g(j) / E on the line with a = <o, v>, α = V ln 2 / 2^P -/
noncomputable def gE (α a : ℝ) (j : ℤ) : ℝ≥0∞ := .ofReal (exp (-α * (j + a / α) ^ 2) / √(π / α))
theorem sm {a : ℝ} (h : 0 < a) (b : ℝ) : Summable fun n : ℤ => exp (-a * (n + b) ^ 2) := by
  refine .of_nonneg_of_le (fun _ => (exp_pos _).le) (fun n => ?_)
    (summable_pow_mul_jacobiTheta₂_term_bound (a * |b| / π) (T := a / π) (by positivity) 0)
  have := pi_pos
  rw [pow_zero, one_mul, exp_le_exp, Int.cast_abs, show -π * (a / π * n ^ 2 - 2 * (a * |b| / π) * |(n : ℝ)|) = -a * (n ^ 2 - 2 * |b * n|) by
    rw [abs_mul]; field_simp]
  nlinarith [neg_abs_le (b * n), sq_nonneg b]
theorem gE_par {α α0 : ℝ} (h : 0 < α) (h0 : α ≤ α0) (a : ℝ) (J : Set ℤ) (p : ℤ) (hJ : ∀ j ∈ J, j % 2 = p) :
    ∑' j, (if j ∈ J then gE α a j else 0) ≤ .ofReal ((∑' n : ℤ, exp (-π ^ 2 * n ^ 2 / (4 * α0))) / 2) := by
  have e0 : 0 < √(π / α) := sqrt_pos.2 (div_pos pi_pos h)
  have s : ∀ {x : ℝ}, 0 < x → Summable fun n : ℤ => exp (-π ^ 2 * n ^ 2 / (4 * x)) := fun {x} h =>
    (sm (a := π ^ 2 / (4 * x)) (by have := pi_pos; positivity) 0).congr fun n => by congr 1; ring
  rw [← Function.Injective.tsum_eq (g := fun u : ℤ => 2 * u + p) (fun _ _ e => by simpa using e) fun j m =>
    ⟨j / 2, by have := hJ j (byContradiction fun c => m (if_neg c)); show 2 * (j / 2) + p = j; omega⟩]
  refine (ENNReal.tsum_le_tsum (g := fun u : ℤ => .ofReal (exp (-α * (2 * u + (p + a / α)) ^ 2) / √(π / α))) fun u => ?_).trans ?_
  · split; exact le_of_eq (by simp [gE, add_assoc]); exact zero_le
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (.div_const ((sm (a := 4 * α) (by positivity) ((p + a / α) / 2)).congr fun n => by
      congr 1; ring) _), tsum_div_const]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀' e0).2 ((poisson h _).trans ?_))
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ zero_le_two) e0.le
    exact (s h).tsum_le_tsum (fun n => by rw [exp_le_exp, neg_mul, neg_div, neg_div, neg_le_neg_iff]; gcongr) (s (h.trans_le h0))
/-- e embeds Y so that rho(y) = exp(-|e y|^2); v i = X^i xt has |e (v i)|^2 = α <= α0 -/
noncomputable def gauss (P : Pub Y I) (e : Y →+ E) {Z α α0 : ℝ} (hD : ∀ y, P.D y = .ofReal (exp (-‖e y‖ ^ 2) / Z))
    (hJ : ∀ p, ∀ j ∈ P.J p, j % 2 = if p then 1 else 0) (he : .ofReal ((∑' n : ℤ, exp (-π ^ 2 * n ^ 2 / (4 * α0))) / 2) ≤ P.e)
    (v : I → Y) (cv : ∀ i k, P.co i (v k) = if i = k then 1 else 0) (hv : ∀ i, ‖e (v i)‖ ^ 2 = α) (h : 0 < α) (h0 : α ≤ α0)
    (K t : ℝ → ℤ → ℝ≥0∞) (K1 : ∀ a, ∑' j, K a j = 1) (hK : ∀ a j, K a j ≤ P.a * gE α a j)
    (ht : ∀ a p, (∀ j ∈ P.J p, t a j ≠ 0 ∧ P.b * gE α a j ≤ t a j) ∧ ∑' j, (if j ∈ P.J p then t a j else 0) ≤ 1)
    (acc : Y → Y → ℝ≥0∞ → ℝ≥0∞) (acc1 : ∀ y z x, acc y z x ≤ x ∧ (x ≤ 1 → x ≤ acc y z x + P.ηs)) : Wit P :=
  let N i o := ENNReal.ofReal (exp (inner ℝ (e o) (e (v i)) ^ 2 / α - ‖e o‖ ^ 2) * √(π / α) / Z)
  have l : ∀ i o (j : ℤ), P.D (o + j • v i) = gE α (inner ℝ (e o) (e (v i))) j * N i o := fun i o j => by
    have e0 : 0 < √(π / α) := sqrt_pos.2 (div_pos pi_pos h)
    rw [hD, gE, ← ENNReal.ofReal_mul (by positivity), map_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ,
      square _ _ fun z => h.ne' (by rw [← hv i, z]; simp), hv, ← mul_div_assoc, mul_comm (exp _) √_, ← mul_assoc, div_mul_cancel₀ _ e0.ne', ← exp_add]
    congr 3; ring
  { v, cv, acc, acc1, N, K i o := K (inner ℝ (e o) (e (v i))), h i o := t (inner ℝ (e o) (e (v i)))
    K1 _ _ := K1 _
    Kle i o j := by rw [l, ← mul_assoc]; exact mul_le_mul_left (hK ..) _
    hge i o p j m := ⟨((ht _ p).1 j m).1, by rw [l, ← mul_assoc]; exact mul_le_mul_left ((ht _ p).1 j m).2 _⟩
    h1 _ _ p := (ht _ p).2
    par i o p := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_left ((gE_par h h0 (inner ℝ (e o) (e (v i))) _ _ (hJ p)).trans he) _)
      simp only [l, ← ENNReal.tsum_mul_right, ite_mul, zero_mul] }
open DecisionTreeGames in
/-- Rand on finite coins: if the view's mean under each key is within ε of a key-free functional L, the premise of view_bound holds -/
theorem views {Ky Ω X Vi : Type} [Fintype Ω] [Nonempty Ω] (r : Ky → Ω → X) (vw : X → Vi) (L : (Vi → ℝ) → ℝ) {ε : ℝ}
    (h : ∀ i φ, (∀ o, 0 ≤ φ o ∧ φ o ≤ 1) → |avg (fun ω => φ (vw (r i ω))) - L φ| ≤ ε) (i) : let R := law fun ω => some (r i ω)
    ∑' x, R x ≤ 1 ∧ ∀ G : Vi → ℝ≥0∞, (∀ u, G u ≤ 1) → ∑' x, R x * G (vw x) ≤ .ofReal (L fun u => (G u).toReal) + .ofReal ε ∧
      .ofReal (L fun u => (G u).toReal) ≤ ∑' x, R x * G (vw x) + .ofReal ε := by
  intro R
  have k : ∀ G : X → ℝ≥0∞, (∀ u, G u ≤ 1) → ∑' x, R x * G x = .ofReal (avg fun ω => (G (r i ω)).toReal) := fun G g => by
    have := ex_law (fun ω => some (r i ω)) (fun o => o.elim 0 fun x => (G x).toReal) fun o => by cases o <;> simp
    simpa [ex, fun x => ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (g x))] using this
  refine ⟨by simpa [avg_const] using (k (fun _ => 1) fun _ => le_rfl).le, fun G g => ?_⟩
  have := abs_le.1 (h i (fun u => (G u).toReal) fun u => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using g u)⟩)
  rw [k _ fun _ => g _]
  exact ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le, (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le⟩
end EitherOrderSigning.ManyMessageSet
#print axioms EitherOrderSigning.ManyMessageSet.gauss
#print axioms EitherOrderSigning.ManyMessageSet.views
