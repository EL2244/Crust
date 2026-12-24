import Ogive.Proof.Core.LoopOneLaw
/-! # One trial against the passing part of the ideal attempt, and the loop of trials -/
noncomputable section
namespace Ogive.Core.Loop
open Classical Function Common Common.Hop
open Finset hiding image
open scoped ENNReal
open Rime.Constants (wide onCoset ec eps)
open RimeCapped (Within sure)
attribute [local irreducible] Rime.cells Row.choose sampleInBall
variable {ρ : Row} {M : Model ρ} (A : Mat) (g : Table) (G : Bytes → Out) (r : M.Rest) (star : Vec 6 Fq) (k : M.Kind) (x : M.Known) (off : ρ.Wrap)

theorem mean_outs (J : Fin 8) (ψ : Outs → ℝ≥0∞) :
    mean (unif Outs) ψ = mean (unif Out) fun out => mean (unif Outs) fun o => ψ (update o J out) := by
  let e : Out × Outs ≃ Out × Outs := ⟨fun p => (p.2 J, update p.2 J p.1), fun p => (p.2 J, update p.2 J p.1), fun p => by simp, fun p => by simp⟩
  have := mean_unif_equiv e fun p => ψ p.2
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm
theorem mean_values (lead : M.lead k ∈ M.hidden k) (ψ : Values ρ → ℝ≥0∞) : mean (Sim.values (M.hidden k)) ψ =
    mean (Sim.values (others k)) fun v => mean (unif ρ.Value) fun a => ψ (update v (M.lead k) a) := by
  rw [mean_comm, Sim.values, Sim.values, ← mean_each_swap]
  refine congrArg (fun p => mean (each 3 p) ψ) (funext fun i => ?_)
  by_cases c : i = M.lead k
  · rw [c, update_self, if_pos lead]
  · simp only [update_of_ne c, mem_erase, ne_eq, c, not_false_eq_true, true_and]
theorem aim_update (lead : M.lead k ∈ M.hidden k) (o : Out) (v : Values ρ) (a : ρ.Value) :
    scale (g.at o) star + ∑ i ∈ M.hidden k, ρ.point (update v (M.lead k) a i) = aim g star k o v + ρ.point a := by
  rw [← add_sum_erase _ _ lead, update_self, aim, add_assoc, add_comm (ρ.point a)]
  exact congrArg (fun y => _ + (y + _)) (sum_congr rfl fun i hi => by rw [update_of_ne (mem_erase.1 hi).1])
def gridLaw (o : Out) (v : Values ρ) : PMF Pair := given (sumLaw g r k o) fun z => ρ.OnGrid (image A z - aim g star k o v)
/-- The mean over a trial whose draw does not fail. -/
def trial (ψ : Fin 8 → Values ρ → Outs → Pair → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Fin 8)) fun J => mean (unif Out) fun out => mean (Sim.values (others k)) fun v =>
    mean (gridLaw A g r star k out v) fun z => mean (unif Outs) fun o => ψ J (solved A g star k out v z) (update o J out) z
/-- What the draws on the grid give. -/
structure Drawn (e : ℝ) (f : ℝ≥0∞) : Prop where
  step : ρ.L = 0 ∨ ρ.L ∣ 523776
  lead : M.lead k ∈ M.hidden k
  full : ∀ o z, sumLaw g r k o z ≠ 0
  flat : ∀ o v, Within e ((fun z => ρ.value (image A z - aim g star k o v)) <$> gridLaw A g r star k o v) (unif _)
  fail : ∀ o v, drawOn ρ A #(M.hidden k) (M.centre r k (g.at o)) (aim g star k o v) none ≤ f
  law : ∀ o v, sure (drawOn ρ A #(M.hidden k) (M.centre r k (g.at o)) (aim g star k o v)) = gridLaw A g r star k o v
variable {A g r star k} {e : ℝ} {f : ℝ≥0∞}
theorem trial_both (h : Drawn A g r star k e f) (ψ : Fin 8 → Values ρ → Outs → Pair → ℝ≥0∞) :
    let l := trial A g r star k ψ
    let s := both k fun v o => mean (unif (Fin 8)) fun J =>
      mean (onCoset A (sumLaw g r k (o J)) (scale (g.at (o J)) star + ∑ i ∈ M.hidden k, ρ.point (v i))) (ψ J v o)
    l ≤ .ofReal e * s ∧ s ≤ .ofReal e * l := by
  intro l s
  have e2 : s = mean (unif (Fin 8)) fun J => mean (unif Out) fun out => mean (Sim.values (others k)) fun v =>
      mean (unif ρ.Value) fun a => mean (onCoset A (sumLaw g r k out) (aim g star k out v + ρ.point a)) fun z =>
        mean (unif Outs) fun o => ψ J (update v (M.lead k) a) (update o J out) z := by
    simp only [s, both]
    rw [funext fun v => mean_comm (unif Outs) (unif (Fin 8)) _, mean_comm]
    refine congrArg _ (funext fun J => ?_)
    rw [funext fun v => mean_outs J _, mean_comm]
    refine congrArg _ (funext fun out => ?_)
    rw [mean_values k h.lead]
    refine congrArg _ (funext fun v => congrArg _ (funext fun a => ?_))
    simp only [update_self, aim_update g star k h.lead]
    exact mean_comm _ _ _
  rw [e2]
  simp only [l, trial, ← mean_mul (unif (Fin 8)), ← mean_mul (unif Out), ← mean_mul (Sim.values _)]
  have one (J out v) := mean_coset h.step (h.full out) (h.flat out v) fun a z =>
    mean (unif Outs) fun o => ψ J (update v (M.lead k) a) (update o J out) z
  exact ⟨mean_mono _ fun J _ => mean_mono _ fun out _ => mean_mono _ fun v _ => (one J out v).1,
    mean_mono _ fun J _ => mean_mono _ fun out _ => mean_mono _ fun v _ => (one J out v).2⟩
variable (A g r star k) (F : Plan M → ℝ≥0∞) (u : Vec 5 ℤ)
def hit : ℝ≥0∞ := trial A g r star k fun J v o z =>
  if pk A g r star k x off u v o = some J then rate A g r k x (o J) * F (plan A g k x off u v o (some J) (some z.1)) else 0
def miss : ℝ≥0∞ := trial A g r star k fun J v o _ => if pk A g r star k x off u v o = some J then norate A g r k x (o J) else 1
theorem trial_after (a : ℝ≥0∞) : trial A g r star k (after A g r star k x off u (·.elim 0 F) a) =
    hit A g r star k x off F u + miss A g r star k x off u * a := by
  simp only [trial, hit, miss, ← mean_mul_const, ← mean_add, after]
  refine congrArg _ (funext fun J => congrArg _ (funext fun out => congrArg _ (funext fun v => congrArg _ (funext fun z =>
    congrArg _ (funext fun o => ?_)))))
  split_ifs
  exacts [rfl, by rw [zero_add, one_mul]]
theorem mean_one_of (o : Option (Fin 8)) (φ : Fin 8 → ℝ≥0∞) :
    8 * mean (unif (Fin 8)) (fun J => if o = some J then φ J else 0) = o.elim 0 φ := by
  rw [mean_unif, Fintype.card_fin, Nat.cast_ofNat, ENNReal.mul_div_cancel (by simp) (by simp)]
  cases o <;> simp
variable {A g r star k}
theorem hit_part (h : Drawn A g r star k e f) : 8 * hit A g r star k x off F u ≤ .ofReal e * part A g r star k x off F u ∧
    part A g r star k x off F u ≤ .ofReal e * (8 * hit A g r star k x off F u) := by
  have := trial_both h fun J v o z =>
    if pk A g r star k x off u v o = some J then rate A g r k x (o J) * F (plan A g k x off u v o (some J) (some z.1)) else 0
  have e1 : part A g r star k x off F u = 8 * both k fun v o => mean (unif (Fin 8)) fun J =>
      mean (onCoset A (sumLaw g r k (o J)) (scale (g.at (o J)) star + ∑ i ∈ M.hidden k, ρ.point (v i))) fun z =>
        if pk A g r star k x off u v o = some J then rate A g r k x (o J) * F (plan A g k x off u v o (some J) (some z.1)) else 0 := by
    simp only [part, both, ← mean_mul (Sim.values _), ← mean_mul (unif Outs)]
    refine congrArg _ (funext fun v => congrArg _ (funext fun o => ?_))
    rw [← mean_one_of]
    refine congrArg _ (congrArg _ (funext fun J => ?_))
    split_ifs
    exacts [(mean_mul ..).symm, (mean_const ..).symm]
  rw [e1]
  exact ⟨(mul_le_mul_right this.1 _).trans_eq (mul_left_comm ..), (mul_le_mul_right this.2 _).trans_eq (mul_left_comm ..)⟩
variable {x} (hr : ∀ c, 0 ≤ M.rate A r k x c ∧ M.rate A r k x c ≤ 1)
include hr
theorem rate_add (o : Out) : rate A g r k x o + norate A g r k x o = 1 := by
  rw [rate, norate, ← ENNReal.ofReal_add (hr _).1 (sub_nonneg.2 (hr _).2), add_sub_cancel, ENNReal.ofReal_one]
theorem after_le {φ : Option (Plan M) → ℝ≥0∞} {a : ℝ≥0∞} (h : ∀ p, φ p ≤ 1) (ha : a ≤ 1) (J v o z) : after A g r star k x off u φ a J v o z ≤ 1 := by
  unfold after; split_ifs
  · exact (add_le_add (mul_le_of_le_one_right' (h _)) (mul_le_of_le_one_right' ha)).trans (rate_add hr _).le
  · exact ha
theorem hit_miss : hit A g r star k x off (fun _ => 1) u + miss A g r star k x off u = 1 := by
  simp only [trial, hit, miss, ← mean_add, mul_one, ite_add_ite, rate_add hr, zero_add, ite_self, mean_const]
theorem again_ge (h : Drawn A g r star k e f) (hF : ∀ p, F p ≤ 1) (n : ℕ) :
    hit A g r star k x off F u * ∑ i ∈ range n, miss A g r star k x off u ^ i ≤
      mean (fixed G (Sim.again A (base g) r star k x off u n)) (·.elim 0 F) + n * f := by
  have one (p : Option (Plan M)) : p.elim 0 F ≤ 1 := by cases p; exacts [zero_le, hF _]
  induction n with
  | zero => simp
  | succ n ih =>
    have step : trial A g r star k (after A g r star k x off u (·.elim 0 F) (mean (fixed G (Sim.again A (base g) r star k x off u n)) (·.elim 0 F))) ≤
        mean (fixed G (Sim.again A (base g) r star k x off u (n + 1))) (·.elim 0 F) + f := by
      rw [mean_again A g G r star k x off u hr]
      simp only [trial, ← mean_add_const (unif (Fin 8)), ← mean_add_const (unif Out), ← mean_add_const (Sim.values _)]
      refine mean_mono _ fun J _ => mean_mono _ fun out _ => mean_mono _ fun v _ => ?_
      rw [← h.law]
      exact (mean_sure_le _ fun z => mean_le_one _ fun o => after_le off u hr one (mean_le_one _ one) ..).trans (add_le_add_right (h.fail ..) _)
    rw [trial_after] at step
    have m : miss A g r star k x off u ≤ 1 := le_add_self.trans (hit_miss off u hr).le
    simp only [sum_range_succ', pow_succ', ← mul_sum, pow_zero]
    calc _ = hit A g r star k x off F u + miss A g r star k x off u * (hit A g r star k x off F u * _) := by ring
      _ ≤ _ + _ * (_ + n * f) := add_le_add_right (mul_le_mul_right ih _) _
      _ ≤ (_ + _ * _) + n * f := by rw [mul_add, add_assoc]; exact add_le_add_right (add_le_add_right (mul_le_of_le_one_left' m) _) _
      _ ≤ _ + f + n * f := add_le_add_left step _
      _ = _ := by push_cast; ring
end Ogive.Core.Loop
