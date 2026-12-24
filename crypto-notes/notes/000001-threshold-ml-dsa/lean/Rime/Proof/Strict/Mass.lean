import Common.Hops.Proof.RenyiBase
import Rime.Proof.Box.GuardRedraw
import Rime.Proof.Figures.Mean
import Rime.Proof.Figures.NormalBetween
import Rime.Proof.Figures.PickBase
open Common Common.Hop Rime.Constants
noncomputable section
namespace Rime.Strict
open Classical Finset Function Real
open Shared.Games Shared.GamesRime
open Rime.Constants (avg chance avg_bind avg_map avg_pure avg_le_avg avg_const_mul)
open scoped ENNReal
variable {α β : Type}
def one (p : Prop) : ℝ≥0∞ := if p then 1 else 0
theorem chance_avg (p : PMF α) (E : α → Prop) : chance p E = Constants.avg p fun x => one (E x) := by
  rw [chance, PMF.toOuterMeasure_apply]
  exact tsum_congr fun x => by by_cases h : E x <;> simp [one, Set.indicator, h]

theorem gauss_beside {V : ℕ} (h : 2 ^ 26 ≤ V) (e : ℤ) : gauss √V 0 e ≤ gauss √V 0 (e + 8192) + gauss √V 0 (e - 8192) := by
  have hV : (2 : ℝ) ^ 26 ≤ V := by exact_mod_cast h
  have h0 : (0 : ℝ) < V := by linarith [show (0 : ℝ) < 2 ^ 26 by norm_num]
  have s := (sqrt_pos.2 h0).ne'
  have t := Gauss.theta_pos' s 0
  simp only [Gauss.gauss_apply s]
  rw [← ENNReal.ofReal_add (div_nonneg (Gauss.rho_pos _ _).le t.le) (div_nonneg (Gauss.rho_pos _ _).le t.le), ← add_div]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ t.le)
  simp only [Gauss.rho, sub_zero, sq_sqrt h0.le]
  push_cast
  have a (u : ℝ) : -((e : ℝ) + u) ^ 2 / (2 * V) = -(e : ℝ) ^ 2 / (2 * V) + (-(u ^ 2) / (2 * V) + -(e * u / V)) := by field_simp; ring
  rw [sub_eq_add_neg (e : ℝ), a, a, exp_add, exp_add, exp_add, exp_add, neg_sq, ← mul_add, ← mul_add]
  refine le_mul_of_one_le_right (exp_pos _).le ?_
  have b : 1 / 2 ≤ exp (-(8192 ^ 2) / (2 * V) : ℝ) := by
    refine le_trans ?_ (add_one_le_exp _)
    have : (8192 : ℝ) ^ 2 / (2 * V) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [neg_div]; linarith
  have c : 2 ≤ exp (-(e * 8192 / V) : ℝ) + exp (-(e * -8192 / V)) := by
    have := add_one_le_exp (-(e * 8192 / V) : ℝ); have := add_one_le_exp (-(e * -8192 / V) : ℝ)
    have : (-(e * 8192 / V) : ℝ) + -(e * -8192 / V) = 0 := by ring
    linarith
  nlinarith [exp_pos (-(8192 ^ 2) / (2 * V) : ℝ)]
theorem val_add (c : Fq) (e : ℤ) : ((c + e).val : ℤ) = (c.val + e) % 8380417 := by
  have : c + e = ((c.val + e : ℤ) : Fq) := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [this]; exact ZMod.val_intCast _
theorem each_all {c : ℝ≥0∞} : ∀ {n : ℕ} (p : Fin n → PMF α) (E : Fin n → α → Prop), (∀ i, Constants.avg (p i) (fun x => one (E i x)) ≤ c) →
    Constants.avg (each n p) (fun v => one (∀ i, E i (v i))) ≤ c ^ n
  | 0, _, _, _ => by rw [show each 0 _ = PMF.pure Fin.elim0 from rfl, Constants.avg_pure]; simp [one]
  | n + 1, p, E, h => by
    rw [show each (n + 1) p = (p 0).bind fun a => (each n fun i => p i.succ).bind fun v => .pure (Fin.cons a v) from rfl, Constants.avg_bind]
    simp only [Constants.avg_bind, Constants.avg_pure, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    have e (a b : Prop) : one (a ∧ b) = one a * one b := by by_cases a <;> by_cases b <;> simp [one, *]
    simp only [e, avg_const_mul]
    refine (Constants.avg_le_avg _ fun a => mul_le_mul_right (each_all _ (fun i => E i.succ) fun i => h i.succ) _).trans ?_
    simp only [mul_comm _ (c ^ n), avg_const_mul]
    rw [pow_succ]; exact mul_le_mul_right (h 0) _
theorem gauss₂_bind (s s' : ℝ) : gauss₂ s s' = (each _ fun _ => gauss s).bind fun y => (each _ fun _ => gauss s').bind fun e => .pure (y, e) := by
  unfold gauss₂; generalize (each _ fun _ => gauss s) = p; generalize (each _ fun _ => gauss s') = p'; rfl
theorem carry {a : ℝ} (ha : 1 < a) (p q : PMF α) (E : α → Prop) (hm : Constants.moment a p q ≠ ⊤) :
    Constants.avg p (fun x => one (E x)) ≤ Constants.moment a p q ^ a⁻¹ * Constants.avg q (fun x => one (E x)) ^ (1 - a⁻¹) := by
  have a0 : 0 < a := by linarith
  have i := inv_lt_one_of_one_lt₀ ha
  refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) (Moment.holder _ _ (inv_pos.2 a0) i)
  by_cases k : E x
  · simp only [one, k, if_true, mul_one]
    exact (Moment.root_term ha (p x) (q.apply_ne_top x)).resolve_right fun z =>
      hm (top_le_iff.1 (z.2 ▸ ENNReal.le_tsum (f := fun b => p b ^ a * q b ^ (1 - a)) x))
  · simp [one, k]
theorem given_le (μ : PMF (Option α)) (d : α) (E : α → Prop) :
    Constants.avg μ (fun y => one (∃ x ∈ y, E x)) ≤ Constants.avg (given μ (·.isSome)) fun y => one (E (y.getD d)) := by
  refine ENNReal.tsum_le_tsum fun y => ?_
  cases y with
  | none => simp [one]
  | some x =>
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Option.getD_some]
    refine mul_le_mul_left ((Core.Mix.given_mul (E := fun y : Option α => y.isSome) rfl).trans (mul_le_of_le_one_left' ?_)) _
    rw [chance_avg]; exact (Constants.avg_le_avg _ (g := fun _ => 1) fun _ => by unfold one; split <;> simp).trans (by simp [Constants.avg])
theorem strings_le (v₁ v₂ : ℕ × ℕ) (E : Pair → Prop) :
    Constants.avg (unif Strings) (fun X => one (∃ x ∈ gaussianSample v₁ v₂ X, E x)) ≤ Constants.avg (sampLaw v₁ v₂) fun x => one (E x) := by
  rw [← Constants.avg_map (unif Strings) (gaussianSample v₁ v₂) fun y => one (∃ x ∈ y, E x), sampLaw, Constants.avg_map _ (fun y : Option Pair => y.getD 0)]
  exact given_le _ _ E
end Rime.Strict
