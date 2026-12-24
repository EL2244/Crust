import MoulinTables.Proof.Plan
import MoulinCores.Proof.Gauss
import MoulinCores.Proof.Redraw

/-! # The response first: one attempt -/
noncomputable section
namespace MoulinTables.Swap
open Common Common.Gauss Common.KeyOnly Function Classical
open MoulinCores (Chal bits smoothFactor Good ripple slight evenFactor conv_ripple bind_gauss each_bind ripple_pow_le ratioLe_split'
  factor_le' pow_le_pow_left₀_sq)
open scoped ENNReal

theorem smooth_ge (r : Row) : 75 ^ 2 ≤ r.smooth₁ ∧ 75 ^ 2 ≤ r.smooth₂ := by
  cases r <;> norm_num [Row.smooth₁, Row.smooth₂, Row.step₁, Row.step₂, Row.k₁, Row.k₂, Row.n, q]
variable {r : Row} {v : Moves}
theorem rest_ge (w : v.Wide r) : (∀ i, √32 * 1183 ≤ √(v.dev.1 i ^ 2 - r.smooth₁)) ∧ ∀ i, 1183 ≤ √(v.dev.2 i ^ 2 - r.smooth₂) := by
  have e : (√32 * 1183 : ℝ) ^ 2 = 32 * 1183 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  exact ⟨fun i => Real.le_sqrt_of_sq_le (by linarith [(w.1 i).2]), fun i => Real.le_sqrt_of_sq_le (by linarith [(w.2 i).2])⟩
theorem one_place {S d : ℝ} (hS : 75 ^ 2 ≤ S) (d0 : 0 ≤ d) (hd : S + 75 ^ 2 ≤ d ^ 2) (u : ℝ) :
    RatioLe ripple ((gauss √S u).bind fun z => gauss √(d ^ 2 - S) z) (gauss d u) := by
  have b : (75 : ℝ) ≤ √(d ^ 2 - S) := Real.le_sqrt_of_sq_le (by linarith)
  rw [bind_gauss (by linarith)]
  simpa using (conv_ripple (a := √S) (Real.le_sqrt_of_sq_le hS) b (c := d) (lt_of_le_of_ne d0 fun e => by rw [← e] at hd; linarith)
    (by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring) u 0).1
/-- The smoothed value, drawn from public values. -/
def prior (r : Row) (v : Moves) : PMF Pair := r.table.bind (smoothed r v.offset)
theorem twoSteps (w : v.Wide r) : RatioLe slight ((prior r v).bind (v.rest r)) (v.response r) := by
  rw [prior, PMF.bind_bind]
  refine .bind_right _ fun x _ => ?_
  have e : (smoothed r v.offset x).bind (v.rest r) = indep₂
      (fun i => (gauss √r.smooth₁ (r.step₁ * x.1 i + v.offset.1 i)).bind fun z => gauss √(v.dev.1 i ^ 2 - r.smooth₁) z)
      fun i => (gauss √r.smooth₂ (r.step₂ * x.2 i + v.offset.2 i)).bind fun z => gauss √(v.dev.2 i ^ 2 - r.smooth₂) z := ext_mean fun g => by
    rw [mean_indep₂, ← each_bind, ← each_bind]
    simp only [mean_bind, smoothed, Moves.rest, mean_indep₂]
    exact congrArg _ (funext fun a => mean_comm _ _ _)
  rw [e]
  refine (ratioLe_indep₂ (fun i => one_place (smooth_ge r).1 (w.1 i).1 (by linarith [(w.1 i).2]) _)
    fun i => one_place (smooth_ge r).2 (w.2 i).1 (by linarith [(w.2 i).2]) _).mono ?_
  rw [← pow_add]; exact ripple_pow_le (by norm_num)
theorem rest_even (w : v.Wide r) {A : Mat} (g : Good A) (z : Pair) : RatioLe evenFactor (unif _) ((v.rest r z).map (image A)) :=
  (g.smooths (fun i => √(v.dev.1 i ^ 2 - r.smooth₁), fun i => √(v.dev.2 i ^ 2 - r.smooth₂)) (fun i => z.1 i, fun i => z.2 i)
    (rest_ge w).1 (rest_ge w).2).2
/-- A uniform image and then the response on its coset, against the response first. -/
theorem first (w : v.Wide r) {A : Mat} (g : Good A) (t : Vec 6 Fq) (φ : Vec 6 Fq → Pair → ℝ≥0∞) :
    mean (unif (Vec 6 Fq)) (fun Ω => mean (prior r v) fun z => mean (given (v.rest r z) (image A · = Ω + t)) (φ Ω)) ≤
      .ofReal smoothFactor * mean (v.response r) fun Z => φ (image A Z - t) Z := by
  have e := mean_unif_equiv (Equiv.addRight t) fun Ω => mean (prior r v) fun z => mean (given (v.rest r z) (image A · = Ω)) (φ (Ω - t))
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at e
  rw [e, mean_comm]
  calc _ ≤ mean (prior r v) fun z => evenFactor * mean (v.rest r z) fun Z => φ (image A Z - t) Z := mean_mono _ fun z _ => by
        have := (ratioLe_split' (rest_even w g z)).mean_le fun y => φ (y.1 - t) y.2
        simpa only [mean_bind, mean_map] using this
    _ ≤ evenFactor * (slight * mean (v.response r) fun Z => φ (image A Z - t) Z) := by
        rw [mean_mul, ← mean_bind]; exact mul_le_mul_right ((twoSteps w).mean_le _) _
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_left (by simpa using factor_le' (n := 1) (by norm_num)) _

/-- A host that can lose, against a host with further hidden state. -/
theorem sim_le {Q υ τ C : Type} {R : Q → Type} {L : (x : Q) → Option υ → PMF (R x × Option υ)} {E : (x : Q) → τ → PMF (R x × τ)}
    (pr : υ → C → τ) (Rel : υ → PMF C → Prop) (w : υ → ℝ≥0∞) (one : ∀ u, 1 ≤ w u) (lost : ∀ x, ∀ r ∈ (L x none).support, r.2 = none)
    (step : ∀ x u μ, Rel u μ → ∀ (f : R x × Option υ → ℝ≥0∞) (g : R x × τ → ℝ≥0∞), (∀ r, f (r, none) = 0) →
      (∀ r u' μ', Rel u' μ' → f (r, some u') ≤ w u' * mean μ' fun m => g (r, pr u' m)) →
      mean (L x (some u)) f ≤ w u * mean μ fun m => mean (E x (pr u m)) g) (D : Prog Q R Prop) :
    ∀ u μ, Rel u μ → mean (lawWith L D (some u)) (fun r => ind (r.1 ∧ r.2 ≠ none)) ≤
      w u * mean μ fun m => mean (lawWith E D (pr u m)) fun r => ind r.1 := by
  induction D with
  | ret a =>
    intro u μ _
    simp only [lawWith, mean_pure, mean_const]
    exact (ind_mono fun h => h.1).trans (le_mul_of_one_le_left' (one u))
  | draw d k ih =>
    intro u μ h
    simp only [lawWith, mean_bind]
    rw [mean_comm μ, ← mean_mul]
    exact mean_mono _ fun b _ => ih b u μ h
  | ask x k ih =>
    intro u μ h
    simp only [lawWith, mean_bind]
    refine step x u μ h _ (fun r => mean (lawWith E (k r.1) r.2) fun r => ind r.1) (fun r => ?_) fun r u' μ' h' => ih r u' μ' h'
    exact (mean_ind_eq_zero _ _).2 fun y hy t => t.2 (lawWith_inv (Inv := (· = none)) (fun x s hs r hr => lost x r (hs ▸ hr)) _ rfl y hy)

end MoulinTables.Swap
