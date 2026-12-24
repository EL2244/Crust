import Ml87.Quantum.Proof.SquaredStem
import Ml87.Common.Tools.Mean
import Common.Prog
-- A copy of `Quantum.Proof.SquaredCore` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The induction on the tree for Squared -/
noncomputable section
namespace Quantum.Telling
open Classical Common Matrix Finset
open scoped ENNReal
variable {W : Type} [Fintype W]

/-- The mean over the w that are not dead. -/
def alive (dead : W → Prop) (F : W → ℝ≥0∞) : ℝ≥0∞ := (∑ w, if dead w then 0 else F w) / Fintype.card W
theorem alive_tsum {β : Type} (dead : W → Prop) (p : β → ℝ≥0∞) (F : β → W → ℝ≥0∞) :
    ∑' b, p b * alive dead (F b) = alive dead fun w => ∑' b, p b * F b w := by
  unfold alive
  simp only [div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right, Finset.mul_sum]
  congr 1
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun w _ => ?_
  split <;> simp
theorem alive_sum {ι : Type} [Fintype ι] (dead : W → Prop) (F : ι → W → ℝ≥0∞) :
    ∑ i, alive dead (F i) = alive dead fun w => ∑ i, F i w := by
  unfold alive
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  split <;> simp
theorem alive_le {dead dead' : W → Prop} {F F' : W → ℝ≥0∞} (h : ∀ w, ¬ dead' w → ¬ dead w ∧ F' w = F w) :
    alive dead' F' ≤ alive dead F := by
  refine ENNReal.div_le_div_right (sum_le_sum fun w _ => ?_) _
  by_cases e : dead' w
  · simp [e]
  · simp [e, (h w e).1, (h w e).2]
theorem root_split {d q c : ℕ} {ν : ℝ} (hd : 1 ≤ d) (hc : c ≤ q) (hν : 0 ≤ ν) :
    √((d - 1 : ℕ) * (q - c : ℕ) * ν) + √(c * ν) ≤ √(d * q * ν) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hc
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  have a : (0 : ℝ) ≤ d * q * ν := by positivity
  have b : (0 : ℝ) ≤ c * ν := by positivity
  refine Real.le_sqrt_of_sq_le ?_
  have cross : √(d * q * ν) * √(c * ν) ≤ (q * ν + d * c * ν) / 2 := by
    rw [← Real.sqrt_mul a]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (q * ν - d * c * ν)]
  have := Real.sq_sqrt a; have := Real.sq_sqrt b
  push_cast; nlinarith

theorem tellCore (hL : LayerStep) (hA : ActStep) (hF : LeafStep) : TellCore := by
  intro Q W α σ R _ _ S t o ok q d n H H' val val' win hit dead μ ν γ r u ψ Ψ s caps hμ hν hr quiet moved vals hits room far
  change _ ≤ alive dead _ + _
  have pos (u ψ) (Ψ : W → S.Basis → ℂ) (hu : 0 ≤ u) : 0 ≤ slack u ψ Ψ :=
    (hF W S (fun _ => False) 0 u ψ Ψ (by rw [share_none fun _ => id]; simp) le_rfl hu).1
  induction t generalizing q d n dead u ψ Ψ s with
  | ret a =>
    simp only [Tree.form]
    by_cases e : win a s
    · simp [ind, e]
    have ru : r ≤ u := le_trans (le_add_of_nonneg_right (by positivity)) far
    have g : share (fun w => dead w ∨ hit w s) ≤ r ^ 2 := by
      have := share_le_add (P := fun w => dead w ∨ hit w s) fun _ h => h
      have := hits s
      have : (0 : ℝ) ≤ n * μ := by positivity
      linarith
    obtain ⟨h0, h1⟩ := hF W S _ r u ψ Ψ g hr ru
    have m (w) : 0 ≤ @ite ℝ (dead w ∨ hit w s) (propDecidable _) 0 (mass (Ψ w)) := by
      split; exacts [le_rfl, sum_nonneg fun _ _ => sq_nonneg _]
    have c : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
    refine le_trans (by simp only [ind, e, not_false_eq_true, if_true, one_mul]; exact ENNReal.ofReal_le_ofReal h1) ?_
    rw [ENNReal.ofReal_add (div_nonneg (sum_nonneg fun w _ => m w) c.le) h0, ENNReal.ofReal_div_of_pos c,
      ENNReal.ofReal_sum_of_nonneg fun w _ => m w, ENNReal.ofReal_natCast]
    refine add_le_add (le_of_eq ?_) le_rfl
    unfold alive
    congr 1
    refine sum_congr rfl fun w _ => ?_
    by_cases x : dead w <;> by_cases y : hit w s <;> simp [ind, x, y, e]
  | draw p k ih =>
    simp only [Tree.form]
    rw [← alive_tsum, ← one_mul (ENNReal.ofReal _), ← p.tsum_coe, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases hb : p b = 0
    · simp [hb]
    rw [← mul_add]
    exact mul_le_mul_right (ih b q d n dead u ψ Ψ s (caps b hb) room far) _
  | ask x k ih =>
    simp only [Tree.form, tsum_pure]
    by_cases hx : o x
    · have n1 : 1 ≤ n := by simpa [hx] using caps.1
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n1
      have c := caps.2 (H x s).1
      simp only [hx, Bool.toNat_true, Nat.add_sub_cancel] at c
      refine le_trans (ih _ q d n (fun w => dead w ∨ H' w x s ≠ H x s) u ψ Ψ _ c ?_ far) (add_le_add (alive_le fun w hw => ?_) le_rfl)
      · have := share_le_add (P := fun w => dead w ∨ H' w x s ≠ H x s) fun _ h => h
        have := moved x s
        push_cast at room; linarith
      · rw [not_or, not_not] at hw
        exact ⟨hw.1, by rw [hw.2]⟩
    · have c := caps.2 (H x s).1
      simp only [hx, Bool.toNat_false, Nat.sub_zero] at c
      refine le_trans (ih _ q d n dead u ψ Ψ _ c room far) (add_le_add (alive_le fun w hw => ⟨hw, by rw [quiet w x s hx]⟩) le_rfl)
  | act m op k ih =>
    simp only [Tree.form]
    have hu : 0 ≤ u := le_trans (by positivity) far
    refine le_trans (sum_le_sum fun i _ => ih i q d n dead u (op i *ᵥ ψ) (fun w => op i *ᵥ Ψ w) s (caps.2 i) room far) ?_
    rw [sum_add_distrib, alive_sum, ← ENNReal.ofReal_sum_of_nonneg fun i _ => pos u _ _ hu]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hA W S m op u ψ Ψ caps.1 hu))
  | layer l f k ih =>
    simp only [Tree.form]
    obtain ⟨hf, hq, hd, c⟩ := caps
    have sp := root_split hd hq hν
    have step := (hL W S l (fun x => val s (f x)) (fun w x => val' w s (f x)) ν ψ Ψ (fun x => vals s _ (hf x)) hν).2.2
      (u - 2 * √(l.card * ν)) (by nlinarith [Real.sqrt_nonneg (((d - 1 : ℕ) : ℝ) * (q - l.card : ℕ) * ν)])
    rw [sub_add_cancel] at step
    exact le_trans (ih _ _ n dead (u - 2 * √(l.card * ν)) _ (fun w => shift l (fun x => val' w s (f x)) (Ψ w)) s c room
      (by linarith)) (add_le_add le_rfl (ENNReal.ofReal_le_ofReal step))
end Quantum.Telling
