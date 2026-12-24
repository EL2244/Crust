import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Centred.Proof.Plants.Plan
-- A copy of `Glaze.Centred.Proof.Plants.MasksLaw` at the constants of ML-DSA-87.
/-! # Masked parts are uniform under their sum -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Masking
open Common hiding Vec
open Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {G β : Type}

theorem eq_of_le {p p' : PMF β} (h : ∀ b, p b ≤ p' b) : p = p' := by
  refine PMF.ext fun b => le_antisymm (h b) (not_lt.1 fun c => ?_)
  have := ENNReal.tsum_lt_tsum (p.tsum_coe.trans_ne ENNReal.one_ne_top) h c
  rw [p.tsum_coe, p'.tsum_coe] at this
  exact lt_irrefl _ this
/-- Two distributions that lie evenly on one set are equal. -/
theorem eq_of_even {S : β → Prop} {μ μ' : PMF β} (h : ∀ f ∈ μ.support, S f) (e : ∀ f f', S f → S f' → μ f = μ f')
    (h' : ∀ f ∈ μ'.support, S f) (e' : ∀ f f', S f → S f' → μ' f = μ' f') : μ = μ' := by
  obtain ⟨f₀, h₀⟩ := μ.support_nonempty
  have key {ν ν' : PMF β} (a : ∀ f ∈ ν.support, S f) (b : ∀ f f', S f → S f' → ν f = ν f') (b' : ∀ f f', S f → S f' → ν' f = ν' f')
      (l : ν f₀ ≤ ν' f₀) : ν = ν' := eq_of_le fun f => by
    by_cases c : S f
    · rw [b f f₀ c (h _ h₀), b' f f₀ c (h _ h₀)]; exact l
    · rw [(PMF.apply_eq_zero_iff ..).2 fun m => c (a f m)]; exact zero_le
  rcases le_total (μ f₀) (μ' f₀) with l | l
  exacts [key h e e' l, (key h' e' e l).symm]

variable [AddCommGroup G]
/-- The signed sum of the masks of `i` inside `H`. -/
def pads (H : Finset (Party Γ.ρ)) (w : Party Γ.ρ × Party Γ.ρ → G) (i : Party Γ.ρ) : G := signed H i fun l => w (min i l, max i l)
theorem pads_add (H) (w e : Party Γ.ρ × Party Γ.ρ → G) (i) : pads H (w + e) i = pads H w i + pads H e i := by
  simp only [pads, signed, ← sum_add_distrib, Pi.add_apply]
  exact sum_congr rfl fun _ _ => by split_ifs <;> abel
theorem sum_pads (H) (w : Party Γ.ρ × Party Γ.ρ → G) : ∑ i ∈ H, pads H w i = 0 := Keys.sum_signed H _ fun i l _ => by rw [min_comm, max_comm]
theorem pads_onto {H : Finset (Party Γ.ρ)} {r} (hr : r ∈ H) {d : Party Γ.ρ → G} (hd : ∑ l ∈ H, d l = 0) : ∃ e, ∀ i ∈ H, pads H e i = d i := by
  refine ⟨fun c => if c.2 = r then d c.1 else if c.1 = r then -d c.2 else 0, fun i hi => ?_⟩
  rw [pads, signed]
  by_cases c : i = r
  · subst c
    rw [← add_sum_erase _ _ hi, add_eq_zero_iff_eq_neg, ← sum_neg_distrib] at hd
    rw [hd]
    refine sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with a | a
    · simp [a.not_gt, a.le]
    · simp [a, a.le, a.ne']
  · rw [sum_eq_single_of_mem r (mem_erase.2 ⟨Ne.symm c, hr⟩) fun j _ hj => ?_]
    · rcases lt_or_gt_of_ne c with a | a
      · simp [a, a.le]
      · simp [a.not_gt, a.le, c]
    · rcases le_total i j with a | a <;> simp [a, hj, c]

variable [Fintype G]
/-- **Masked parts are uniform under their sum.** -/
theorem mean_pads (C : Finset (Party Γ.ρ)) {j} (hj : j ∉ C) (b : Party Γ.ρ → G) {test : (Party Γ.ρ → G) → Prop} (ht : ∀ p, test p ↔ ∑ l ∈ Cᶜ, p l = ∑ l ∈ Cᶜ, b l)
    (F : (Party Γ.ρ → G) → ℝ≥0∞) : mean (Common.unif (Party Γ.ρ × Party Γ.ρ → G)) (fun w => F fun i => if i ∈ C then 0 else b i + pads Cᶜ w i) =
      mean (given (Common.unif _) test) fun p => F fun i => if i ∈ C then 0 else p i := by
  let φ (w : Party Γ.ρ × Party Γ.ρ → G) (i) : G := if i ∈ C then 0 else b i + pads Cᶜ w i
  let ψ (p : Party Γ.ρ → G) (i) : G := if i ∈ C then 0 else p i
  let S (f : Party Γ.ρ → G) : Prop := (∀ l ∈ C, f l = 0) ∧ test f
  have inS (w) : S (φ w) := ⟨fun l hl => if_pos hl, (ht _).2 (by
    rw [sum_congr rfl fun l hl => if_neg (mem_compl.1 hl), sum_add_distrib, sum_pads, add_zero])⟩
  have mass : (Common.unif (Party Γ.ρ → G)).toOuterMeasure {p | test p} ≠ 0 := event_ne_zero_iff.2 ⟨φ 0, (inS 0).2, by simp [unif_apply]⟩
  have gap {f f'} (a : S f) (a' : S f') : ∑ l ∈ Cᶜ, (f - f') l = 0 := by simp [sum_sub_distrib, (ht _).1 a.2, (ht _).1 a'.2]
  have law : (Common.unif _).map φ = (given (Common.unif _) test).map ψ := by
    refine eq_of_even (S := S) (fun f hf => ?_) (fun f f' a a' => ?_) (fun f hf => ?_) fun f f' a a' => ?_
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hf
      exact inS w
    · obtain ⟨e, he⟩ := pads_onto (mem_compl.2 hj) (gap a a')
      rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map, ← mean_unif_equiv (Equiv.addRight e)]
      refine mean_congr _ fun w _ => ind_congr ?_
      have : φ (w + e) = φ w + (f - f') := funext fun i => by
        simp only [φ, pads_add, Pi.add_apply]
        split_ifs with c
        · simp [a.1 i c, a'.1 i c]
        · rw [he i (mem_compl.2 c), add_assoc]
      rw [Equiv.coe_addRight, this]
      exact ⟨fun h => by rw [eq_sub_of_add_eq h]; abel, fun h => by rw [h]; abel⟩
    · obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).1 hf
      exact ⟨fun l hl => if_pos hl, (ht _).2 ((sum_congr rfl fun l hl => if_neg (mem_compl.1 hl)).trans ((ht _).1 (given_passes mass hp)))⟩
    · rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map]
      refine (ENNReal.mul_right_inj mass (event_ne_top _ _)).1 ?_
      rw [mul_mean_given, mul_mean_given, ← mean_unif_equiv (Equiv.addRight (f - f'))]
      refine mean_congr _ fun p _ => ?_
      have t : test (p + (f - f')) ↔ test p := by simp only [ht, Pi.add_apply, sum_add_distrib, gap a a', add_zero]
      have : ψ (p + (f - f')) = ψ p + (f - f') := funext fun i => by
        simp only [ψ, Pi.add_apply, Pi.sub_apply]
        split_ifs with c
        · simp [a.1 i c, a'.1 i c]
        · rfl
      simp only [Equiv.coe_addRight, this, t]
      rw [ind_congr (p' := ψ p = f') ⟨fun h => by rw [eq_sub_of_add_eq h]; abel, fun h => by rw [h]; abel⟩]
  exact (mean_map _ φ F).symm.trans (law ▸ mean_map _ ψ F)

end Glaze.Game.Generated.Plants.Masking
