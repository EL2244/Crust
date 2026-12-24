import CorrelatedParts.Statement.Parts
import Pingo.Game.Ramp.Vector
import Common.Tools.Given
import Common.Tools.GaussConv
/-! # The hidden sum given the known parts, for any two distributions -/
noncomputable section
namespace CorrelatedParts.Proof
open Classical Common Common.Gauss Finset
open Pingo.Game.Ramp (mean_indep_split indep_eq)
open scoped ENNReal
variable {α β X Y : Type} [AddCommGroup α] {N : ℕ} (p q : PMF α) (H : Finset (Fin N))

/-- The sum of `n` draws. -/
def total (q : PMF α) : ℕ → PMF α
  | 0 => pure 0
  | n + 1 => conv q (total q n)
theorem each_total : ∀ n, (each n fun _ => q).map (fun x => ∑ i, x i) = total q n
  | 0 => ext_mean fun g => by simp [each, total]
  | n + 1 => by rw [sum_each_succ, each_total n, total]
theorem indep_total (ι : Type) [Fintype ι] : (indep fun _ : ι => q).map (fun x => ∑ i, x i) = total q (Fintype.card ι) := by
  rw [← each_total, indep, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun x => (Fintype.equivFin ι).sum_comp x)
theorem mean_split (Ψ : (Fin N → α) → α → ℝ≥0∞) : mean (split N p q) (fun x => Ψ (outside H x) (∑ i ∈ H, x i)) =
    mean p fun g => mean (indep fun _ : {i // ¬ i ∈ H} => q) fun b => mean (total q #H) fun t =>
      Ψ (fun j => if h : j ∈ H then 0 else g + b ⟨j, h⟩) (t + #H • g) := by
  simp only [split, mean_bind', mean_pure']
  refine congrArg _ (funext fun g => ?_)
  rw [mean_indep_split _ (· ∈ H)]
  refine congrArg _ (funext fun b => ?_)
  have e := @indep_total _ _ q {i // i ∈ H} (Subtype.fintype _)
  rw [@Fintype.card_of_subtype _ _ H (fun _ => Iff.rfl) (Subtype.fintype _)] at e
  rw [← e, mean_map]
  refine congrArg _ (funext fun a => congrArg₂ Ψ (funext fun j => ?_) ?_)
  · unfold outside; split_ifs with h
    · rfl
    · simp only [dif_neg h]
  · rw [sum_add_distrib, sum_const, add_comm, @sum_subtype _ _ _ _ (Subtype.fintype _) H fun _ => Iff.rfl]
    exact congrArg (· + _) (sum_congr rfl fun i _ => dif_pos i.2)
variable {p q H}
/-- If the common value has the masses of `post` given `y`, up to a factor, the hidden sum is the sum of the own values plus `h` times a draw from `post`. -/
theorem hidden_eq {y : Fin N → α} {post : PMF α} {c : ℝ≥0∞} (c0 : c ≠ 0) (hc : ∀ g, p g * ∏ j ∈ Hᶜ, q (y j - g) = c * post g) :
    hidden p q H y = conv (total q #H) (post.map (#H • ·)) := by
  have key (φ : α → ℝ≥0∞) : mean (split N p q) (fun x => if ∀ j ∉ H, x j = y j then φ (∑ i ∈ H, x i) else 0) =
      c * mean (conv (total q #H) (post.map (#H • ·))) φ := by
    have e := mean_split p q H fun z s => if ∀ j ∉ H, z j = y j then φ s else 0
    have t (x : Fin N → α) : (∀ j ∉ H, outside H x j = y j) ↔ ∀ j ∉ H, x j = y j := forall₂_congr fun j h => by rw [outside, if_neg h]
    simp only [t] at e
    rw [e]
    simp only [conv, mean_bind', mean_pure', mean_map]
    rw [mean_comm (total q #H), mean, mean, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun g => ?_
    rw [← mul_assoc, ← hc, mul_assoc]
    refine congrArg _ ?_
    have u (b : {i // ¬ i ∈ H} → α) : (∀ j ∉ H, (if h : j ∈ H then 0 else g + b ⟨j, h⟩) = y j) ↔ b = fun j => y j.1 - g :=
      ⟨fun h => funext fun j => eq_sub_of_add_eq' (by simpa [j.2] using h j j.2), fun h j hj => by simp [hj, h]⟩
    simp only [u]
    have w (b : {i // ¬ i ∈ H} → α) : (mean (total q #H) fun t => if b = fun j => y j.1 - g then φ (t + #H • g) else 0) =
        ind (b = fun j => y j.1 - g) * mean (total q #H) fun t => φ (t + #H • g) := by
      by_cases h : b = fun j => y j.1 - g
      · rw [ind_pos h, one_mul]; simp only [if_pos h]
      · rw [ind_neg h, zero_mul]; simp only [if_neg h, mean_const]
    simp only [w]
    rw [mean_mul_const, mean_ind_eq, indep_eq, Subgaussian.pi_apply]
    exact congrArg (· * _) (prod_subtype Hᶜ (fun j => mem_compl) fun j => q (y j - g)).symm
  have mass : (split N p q).toOuterMeasure {x | ∀ j ∉ H, x j = y j} = c := by
    have := key fun _ => 1
    rw [mean_const, mul_one] at this
    rw [← this, ← mean_ind]; unfold ind; congr!
  refine ext_mean fun φ => ?_
  have := mul_mean_given (split N p q) (fun x => ∀ j ∉ H, x j = y j) fun x => φ (∑ i ∈ H, x i)
  rw [mass] at this
  rw [hidden, mean_map]
  exact (ENNReal.mul_right_inj c0 (mass ▸ event_ne_top _ _)).1 (this.trans (by convert key φ))
omit [AddCommGroup α] in
/-- A mean may be taken first over the draws with the same value of `f`. -/
theorem tower (P : PMF X) (f : X → Y) (Φ : Y → X → ℝ≥0∞) :
    mean P (fun x => Φ (f x) x) = mean P fun x => mean (given P (f · = f x)) (Φ (f x)) := by
  rw [← mean_map P f fun y => mean (given P (f · = y)) (Φ y), mean, mean]
  have e (y : Y) : P.map f y * mean (given P (f · = y)) (Φ y) = ∑' x, P x * if f x = y then Φ y x else 0 := by
    rw [← mean_ind_eq, mean_map, mean_ind]
    exact (mul_mean_given P (f · = y) (Φ y)).trans (by rw [mean])
  simp only [e]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (f x) fun y h => by rw [if_neg h.symm, mul_zero], if_pos rfl]
theorem mean_hidden (Ψ : (Fin N → α) → α → ℝ≥0∞) : mean (split N p q) (fun x => Ψ (outside H x) (∑ i ∈ H, x i)) =
    mean (split N p q) fun x => mean (hidden p q H (outside H x)) (Ψ (outside H x)) := by
  rw [tower (split N p q) (outside H) fun y x => Ψ y (∑ i ∈ H, x i)]
  refine congrArg _ (funext fun x => ?_)
  rw [hidden, mean_map]
  refine congrArg (mean · _) (congrArg _ (funext fun z => propext ⟨fun h j hj => ?_, fun h => funext fun j => ?_⟩))
  · rw [← h, outside, if_neg hj]
  · by_cases hj : j ∈ H
    · simp only [outside, if_pos hj]
    · rw [outside, if_neg hj, h j hj]
end CorrelatedParts.Proof
