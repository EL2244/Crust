import Flurry.Proof.PoolTop
import Common.MLDSA
import Common.Basic
import Common.Dist
import Common.Prog
import Common.Tools.Mean
import Common.Oracle
import Common.Tools.GaussTheta
import Common.Tools.GaussVec
import Common.Laws
/-! # The first and last worlds of the pool -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal

theorem image_zero (A : Mat) : image A (0, 0) = 0 := by
  funext c; simp [image, Mat.app, ringMul, modq]
theorem card_vec : (Fintype.card (Vec 6 Fq) : ℝ≥0∞) = (q : ℝ≥0∞) ^ 1536 := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
theorem unif_zero : mean (unif (Vec 6 Fq)) (fun w => ind (w = 0)) ≤ ((q : ℝ≥0∞) ^ 1536)⁻¹ := by
  have := mean_unif_set ({0} : Set (Vec 6 Fq)) 1 (by simp)
  rwa [card_vec, Nat.cast_one, one_div] at this
theorem mean_ge {α : Type} (p : PMF α) (f : α → ℝ≥0∞) (a : α) : p a * f a ≤ mean p f :=
  ENNReal.le_tsum (f := fun x => p x * f x) a
namespace Pool
theorem starts : Starts := by
  intro I row D
  simp only [chance, Pr, law_sample, law_beside_true]
  refine congrArg _ (mean_congr _ fun A _ => worth_eq_of_rel
    (fun (s : Table × State I) (t : Table × (I → Pair)) => s.1 = t.1 ∧ s.2.sum = t.2 ∧ ∀ j, s.2.off j = 0 ∧ s.2.ahead j = none)
    (fun a _ _ _ => (rfl : ind a = ind a)) ?_ _ _ _ ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩)
  rintro c ⟨T, s⟩ ⟨T', t⟩ F F' ⟨h1, h2, h3⟩ hF
  dsimp only at h1 h2 h3
  subst h1 h2
  rcases c with y | i | i
  · simp only [both, mean_map]; exact mean_congr _ fun a _ => hF _ _ _ ⟨rfl, rfl, h3⟩
  · simp only [both, mean_map, world, drawn, Nat.not_lt_zero, if_false, mean_map']
    exact mean_congr _ fun a _ => hF _ _ _ ⟨rfl, rfl, h3⟩
  · simp only [both, mean_map, world, drawn, mean_map', h3 i, Option.elim, zero_add]
    refine mean_congr _ fun a _ => hF _ _ _ ⟨rfl, rfl, fun j => ?_⟩
    by_cases e : j = i
    · subst e; simp
    · simpa only [update_of_ne e] using h3 j
theorem ends_run {I α : Type} (row : I → Row) (A : Mat) (fin : α → ℝ≥0∞) (V : ℕ) (p : Beside (Call.Reply (I := I)) α) :
    ∀ n (T : Table) (s : State I), Law.Calls isEarly p n → s.turn + n ≤ V → (∀ j, s.sum j = 0 ∧ s.ahead j = none) →
    value fin (world row V A) p T s = worth (both (deferred row)) (fun a _ => fin a) p (T, s.off) := by
  induction p with
  | ret a => intro n T s _ _ _; simp [value]
  | draw q k ih =>
    intro n T s c h h'
    simp only [value, worth_draw] at ih ⊢
    exact mean_congr _ fun b hb => ih b n T s (c b hb) h h'
  | ask x k ih =>
    intro n T s c h h'
    rcases x with y | i | i
    · simp only [value_hash, worth_ask, both, mean_map]
      exact mean_congr _ fun a _ => ih _ _ _ _ (c.2 _) h h'
    · have c1 : 1 ≤ n := c.1
      simp only [value_ask, worth_ask, both, mean_map, world, deferred, if_pos (show s.turn < V by omega), mean_map']
      exact mean_congr _ fun a _ => ih _ (n - 1) _ _ (c.2 _) (show s.turn + 1 + (n - 1) ≤ V by omega) h'
    · simp only [value_ask, worth_ask, both, mean_map, world, deferred, mean_map', h' i, Option.elim, add_zero]
      refine mean_congr _ fun a _ => ih _ _ _ _ (c.2 _) h fun j => ?_
      by_cases e : j = i
      · subst e; simp
      · simpa only [update_of_ne e] using h' j
theorem ends : Ends := by
  intro I row D V h
  simp only [chance, Pr, law_sample, law_beside_true]
  exact congrArg _ (mean_congr _ fun A _ => ends_run row A ind V _ V _ .empty (h A) (Nat.zero_add V).le fun _ => ⟨rfl, rfl⟩)
theorem mass_zero : (64 : ℝ≥0∞)⁻¹ ≤ gauss (6 * √(1 : ℕ)) 0 0 := by
  have t := (Gauss.theta_mem (a := 2) (s := 6) two_pos (by norm_num) 0).2
  have d := Gauss.delta_lt_one (a := 2) (by norm_num)
  have d0 := Gauss.delta_nonneg 2
  have r : √(2 * Real.pi) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have r0 := Real.sqrt_nonneg (2 * Real.pi)
  rw [Nat.cast_one, Real.sqrt_one, mul_one, Gauss.gauss_apply (by norm_num),
    show (64 : ℝ≥0∞)⁻¹ = .ofReal (1 / 64) by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show Gauss.rho 6 (((0 : ℤ) : ℝ) - 0) = 1 by simp [Gauss.rho]]
  exact one_div_le_one_div_of_le (Gauss.theta_pos (by norm_num) 0) (by nlinarith)
end Pool
end Flurry
