import Quantum.Proof.BaseForm
import Quantum.Proof.Bridge
import Common.Prog
import Common.Oracle
/-! # The mean of a shadow is a quadratic form in the vector -/
noncomputable section
namespace Quantum
open Classical Common Matrix
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type} {S : Regs}

namespace Form
variable (h : (x : Q) → σ → PMF (R x × σ))
theorem law_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (a, s) fun r => lawWith h (f r.1) r.2).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
theorem law_map (f : α → β) (p : Prog Q R α) (s : σ) : lawWith h (f <$> p) s = (lawWith h p s).map fun r => (f r.1, r.2) :=
  law_bind h p _ s
theorem law_each {s : σ} : ∀ (n : ℕ) (f : Fin n → Prog Q R β) (v : Fin n → β), (∀ i, lawWith h (f i) s = .pure (v i, s)) →
    lawWith h (each n f) s = .pure (v, s)
  | 0, _, _, _ => congrArg (fun v => PMF.pure (v, s)) (funext fun i => i.elim0)
  | n + 1, f, v, e => by
    rw [each, law_bind, e, PMF.pure_bind, law_bind, law_each n _ (fun i => v i.succ) fun i => e i.succ, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, s)) (Fin.cons_self_tail v)
theorem law_every {s : σ} (f : S.X → Prog Q R S.V) (v : S.X → S.V) (e : ∀ x, lawWith h (f x) s = .pure (v x, s)) :
    lawWith h (every f) s = .pure (v, s) := by
  rw [every, law_map, law_each h _ _ (fun n => v ((Fintype.equivFin S.X).symm n)) fun n => e _, PMF.pure_map]
  simp
end Form

variable (h : (x : Q) → σ → PMF (R x × σ))
theorem tsum_bind_mul' (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) :
    ∑' a, p.bind f a * φ a = ∑' b, p b * ∑' a, f b a * φ a := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem tsum_pure_mul' (a : α) (φ : α → ℝ≥0∞) : ∑' b, PMF.pure a b * φ b = φ a := by
  rw [tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]; simp
@[simp] theorem mean_ret (a : α) (s : σ) (φ) : mean h (.ret a) s φ = φ (a, s) := tsum_pure_mul' _ φ
theorem mean_draw (p : PMF β) (k : β → Prog Q R α) (s : σ) (φ) :
    mean h (.draw p k) s φ = ∑' b, p b * mean h (k b) s φ := tsum_bind_mul' p _ φ
theorem mean_ask (x : Q) (k : R x → Prog Q R α) (s : σ) (φ) :
    mean h (.ask x k) s φ = ∑' r, h x s r * mean h (k r.1) r.2 φ := tsum_bind_mul' _ _ φ
theorem mean_bind (p : Prog Q R β) (f : β → Prog Q R α) (s : σ) (φ) :
    mean h (p >>= f) s φ = mean h p s fun r => mean h (f r.1) r.2 φ := by
  unfold mean; rw [Form.law_bind, tsum_bind_mul']
theorem mean_map (f : β → α) (p : Prog Q R β) (s : σ) (φ) : mean h (f <$> p) s φ = mean h p s fun r => φ (f r.1, r.2) :=
  (mean_bind h p _ s φ).trans (congrArg _ (funext fun _ => mean_ret h _ _ φ))
theorem mean_mono (p : Prog Q R α) (s : σ) {φ φ' : α × σ → ℝ≥0∞} (l : ∀ y, φ y ≤ φ' y) : mean h p s φ ≤ mean h p s φ' :=
  ENNReal.tsum_le_tsum fun y => mul_le_mul_right (l y) _
theorem mean_const (p : Prog Q R α) (s : σ) (c : ℝ≥0∞) : mean h p s (fun _ => c) = c := by
  rw [mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem mean_le (p : Prog Q R α) (s : σ) {φ : α × σ → ℝ≥0∞} {c : ℝ≥0∞} (l : ∀ y, φ y ≤ c) : mean h p s φ ≤ c :=
  (mean_mono h p s l).trans_eq (mean_const h p s c)
theorem mean_add (p : Prog Q R α) (s : σ) (φ φ' : α × σ → ℝ≥0∞) :
    mean h p s (fun y => φ y + φ' y) = mean h p s φ + mean h p s φ' := by
  simp only [mean, mul_add, ENNReal.tsum_add]
theorem mean_mul (p : Prog Q R α) (s : σ) (c : ℝ≥0∞) (φ : α × σ → ℝ≥0∞) :
    mean h p s (fun y => c * φ y) = c * mean h p s φ := by
  simp only [mean, ← ENNReal.tsum_mul_left, mul_left_comm]
/-- The chance of an event is the mean of its indicator. -/
theorem event_eq_mean (p : Prog Q R α) (s : σ) (E : Set (α × σ)) :
    (lawWith h p s).toOuterMeasure E = mean h p s (E.indicator 1) := by
  rw [PMF.toOuterMeasure_apply, mean]
  exact tsum_congr fun y => by by_cases hy : y ∈ E <;> simp [hy]

variable (val : σ → Prog Q R S.V → S.V) (φ : α × σ → ℝ≥0∞)
/-- Scaling the vector scales the form, whatever the counts are. -/
theorem form_smul (t : Tree S Q R α) (c : ℂ) (ψ) (s : σ) :
    t.form h val φ (c • ψ) s = .ofReal (‖c‖ ^ 2) * t.form h val φ ψ s := by
  induction t generalizing ψ s with
  | ret a => simp only [Tree.form, mass_smul]; rw [ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm]
  | draw p k ih => simp only [Tree.form, ih, ← ENNReal.tsum_mul_left, mul_left_comm]
  | ask x k ih => simp only [Tree.form, ih, ← ENNReal.tsum_mul_left, mul_left_comm]
  | act m op k ih => simp only [Tree.form, mulVec_smul, ih, Finset.mul_sum]
  | layer l f k ih => simp only [Tree.form, shift_smul, ih]
@[simp] theorem form_zero (t : Tree S Q R α) (s : σ) : t.form h val φ 0 s = 0 := by
  simpa using form_smul h val φ t 0 0 s
theorem form_neg (t : Tree S Q R α) (ψ) (s : σ) : t.form h val φ (-ψ) s = t.form h val φ ψ s := by
  simpa using form_smul h val φ t (-1) ψ s
theorem form_mono (t : Tree S Q R α) {φ φ' : α × σ → ℝ≥0∞} (l : ∀ y, φ y ≤ φ' y) (ψ) (s : σ) :
    t.form h val φ ψ s ≤ t.form h val φ' ψ s := by
  induction t generalizing ψ s with
  | ret a => exact mul_le_mul_left (l _) _
  | draw p k ih => exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b ψ s) _
  | ask x k ih => exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (ih r.1 ψ r.2) _
  | act m op k ih => exact Finset.sum_le_sum fun o _ => ih o _ s
  | layer l f k ih => exact ih _ s
theorem form_add_fun (t : Tree S Q R α) (φ φ' : α × σ → ℝ≥0∞) (ψ) (s : σ) :
    t.form h val (fun y => φ y + φ' y) ψ s = t.form h val φ ψ s + t.form h val φ' ψ s := by
  induction t generalizing ψ s with
  | ret a => simp only [Tree.form, add_mul]
  | draw p k ih => simp only [Tree.form, ih, mul_add, ENNReal.tsum_add]
  | ask x k ih => simp only [Tree.form, ih, mul_add, ENNReal.tsum_add]
  | act m op k ih => simp only [Tree.form, ih, Finset.sum_add_distrib]
  | layer l f k ih => simp only [Tree.form, ih]
/-- With a constant weight, the form is that weight times the mass. The routines play no part. -/
theorem form_const {o ok} {t : Tree S Q R α} {q d n} (c : t.Caps o ok q d n) (e : ℝ≥0∞) (ψ) (s : σ) :
    t.form h val (fun _ => e) ψ s = e * .ofReal (mass ψ) := by
  induction t generalizing ψ s q d n with
  | ret a => rfl
  | draw p k ih =>
    rw [Tree.form, tsum_congr (g := fun b => p b * (e * .ofReal (mass ψ))) fun b => ?_, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul]
    by_cases hb : p b = 0
    · simp [hb]
    · rw [ih b (c b hb)]
  | ask x k ih => simp only [Tree.form, ih _ (c.2 _), ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | act m op k ih =>
    simp only [Tree.form, ih _ (c.2 _)]
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => mass_nonneg _, sum_mass_op c.1]
  | layer l f k ih => rw [Tree.form, ih c.2.2.2, mass_shift]
theorem form_le {o ok} {t : Tree S Q R α} {q d n} (c : t.Caps o ok q d n) {φ : α × σ → ℝ≥0∞} {e : ℝ≥0∞} (l : ∀ y, φ y ≤ e)
    (ψ) (s : σ) : t.form h val φ ψ s ≤ e * .ofReal (mass ψ) :=
  (form_mono h val t l ψ s).trans_eq (form_const h val c e ψ s)
theorem form_le_mass {o ok} {t : Tree S Q R α} {q d n} (c : t.Caps o ok q d n) {φ : α × σ → ℝ≥0∞} (l : ∀ y, φ y ≤ 1)
    (ψ) (s : σ) : t.form h val φ ψ s ≤ .ofReal (mass ψ) := by simpa using form_le h val c l ψ s
theorem form_ne_top {o ok} {t : Tree S Q R α} {q d n} (c : t.Caps o ok q d n) {φ : α × σ → ℝ≥0∞} (l : ∀ y, φ y ≤ 1)
    (ψ) (s : σ) : t.form h val φ ψ s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (form_le_mass h val c l ψ s)

theorem formed : Formed := by
  intro Q α σ R S t o ok q d n h val φ ψ s c hv
  induction t generalizing ψ s q d n with
  | ret a => rw [Tree.shadow, mean_ret, Tree.form]
  | draw p k ih =>
    rw [Tree.shadow, mean_draw, Tree.form, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun b => ?_
    by_cases hb : p b = 0
    · simp [hb]
    · rw [mul_assoc, ih b _ _ _ _ _ (c b hb)]
  | ask x k ih =>
    rw [Tree.shadow, mean_ask, Tree.form, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun r => by rw [mul_assoc, ih _ _ _ _ _ _ (c.2 _)]
  | act m op k ih =>
    rw [Tree.shadow, mean_draw, Tree.form, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, born_mul_mass c.1, mul_comm, ih _ _ _ _ _ _ (c.2 _)]
  | layer l f k ih =>
    rw [Tree.shadow, Tree.form, ← ih _ _ _ _ _ c.2.2.2, mass_shift, mean_bind, mean,
      Form.law_every h f _ fun x => hv _ s (c.1 x), tsum_pure_mul']
/-- At a first vector of norm 1, the mean is the form. -/
theorem mean_eq_form {o ok} {t : Tree S Q R α} {q d n} (c : t.Caps o ok q d n)
    (hv : ∀ f s, ok f → lawWith h f s = .pure (val s f, s)) {ψ} (one : mass ψ = 1) (s : σ) :
    mean h (t.shadow ψ) s φ = t.form h val φ ψ s := by
  simpa [one] using formed Q α σ R S t o ok q d n h val φ ψ s c hv
end Quantum
