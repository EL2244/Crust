import Ml87.Glaze.Common.Tools.Product
import Ml87.Glaze.Moulin.Proof.First.Mean.Base
import Ml87.Glaze.Moulin.Proof.Games.Eng.Num
-- A copy of `Moulin.Proof.Engine.TailUnitMass`, cut to what is used here, with no constant changed.
open Common Common.Gauss Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Tail
open Classical Finset Real
open scoped ENNReal
open Common (gauss)
open Common.Subgaussian (pi)

theorem mean_fixed {κ β γ : Type} [Fintype κ] (p : PMF β) (f : β → γ) {c : ℝ≥0∞}
    (hc : ∀ r, mean p (fun b => if f b = r then 1 else 0) ≤ c) (S : Finset κ) (E : (κ → β) → Prop)
    (hE : ∀ x y, E x → E y → (∀ i ∉ S, x i = y i) → ∀ i ∈ S, f (x i) = f (y i)) :
    mean (Subgaussian.pi fun _ : κ => p) (fun x => if E x then 1 else 0) ≤ c ^ #S := by
  let e := (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ : κ => β).symm
  have e1 : ∀ u w (i : {i // i ∈ S}), e (u, w) i = u i := fun u w i => dif_pos i.2
  have e2 : ∀ u w (i : {i // i ∉ S}), e (u, w) i = w i := fun u w i => dif_neg i.2
  have hp : ∀ u w, Subgaussian.pi (fun _ : κ => p) (e (u, w)) = (∏ i, p (w i)) * ∏ i, p (u i) := fun u w => by
    rw [pi_apply, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ S), mul_comm]
    simp only [e1, e2]; congr!
  unfold mean
  rw [← e.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  calc _ ≤ ∑' w : {i // i ∉ S} → β, (∏ i, p (w i)) * c ^ #S := ENNReal.tsum_le_tsum fun w => ?_
    _ = _ := by
      rw [ENNReal.tsum_mul_right, tsum_pi fun _ b => p b, prod_eq_one fun _ _ => p.tsum_coe, one_mul]
  simp only [hp, mul_assoc, ENNReal.tsum_mul_left]
  gcongr
  by_cases h : ∃ u, E (e (u, w))
  · obtain ⟨u0, h0⟩ := h
    calc _ ≤ ∑' u : {i // i ∈ S} → β, ∏ i, (p (u i) * if f (u i) = f (u0 i) then 1 else 0) :=
          ENNReal.tsum_le_tsum fun u => ?_
      _ = ∏ i : {i // i ∈ S}, mean p fun b => if f b = f (u0 i) then 1 else 0 :=
          tsum_pi fun i b => p b * if f b = f (u0 i) then 1 else 0
      _ ≤ ∏ _i : {i // i ∈ S}, c := prod_le_prod' fun i _ => hc _
      _ = _ := by simp
    split_ifs with hu
    · rw [mul_one]
      refine prod_le_prod' fun i _ => ?_
      have := hE _ _ hu h0 (fun j hj => (e2 u w ⟨j, hj⟩).trans (e2 u0 w ⟨j, hj⟩).symm) i i.2
      rw [e1, e1] at this
      rw [if_pos this, mul_one]
    · simp
  · simp [not_exists.1 h]

theorem mass_ge {z : ℤ} (hz : z = 0 ∨ z = 1) : 1 / 16 ≤ gauss 4.2 0 z := by
  have hd : delta 2 ≤ 1 / 128 := delta_two_le.trans <| by
    calc (2 : ℝ) ^ (-(112.9 : ℝ)) ≤ 2 ^ (-(7 : ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by rw [rpow_neg (by norm_num)]; norm_num
  have ht := (theta_mem (a := 2) (s := 4.2) (by norm_num) (by norm_num) 0).2
  have hq := Shared.Games.Engine.root_mem.2
  have h0 := delta_nonneg 2
  have ht' : theta 4.2 0 ≤ 12 := ht.trans (by nlinarith [sqrt_nonneg (2 * π)])
  have hr : 15 / 16 ≤ rho 4.2 (z - 0) := by
    refine le_trans ?_ (add_one_le_exp _)
    rcases hz with rfl | rfl <;> norm_num
  rw [gauss_apply (by norm_num), show (1 / 16 : ℝ≥0∞) = .ofReal (1 / 16) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (theta_pos (by norm_num) 0)]
  linarith

theorem residue_le {p : ℕ} [Fact (1 < p)] (r : ZMod p) :
    mean (gauss 4.2 0) (fun b => if (b : ZMod p) = r then 1 else 0) ≤ 15 / 16 := by
  obtain ⟨z, hz, hr⟩ : ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ (z : ZMod p) ≠ r := by
    by_cases h : r = 0
    · exact ⟨1, .inr rfl, by simp [h]⟩
    · exact ⟨0, .inl rfl, by simpa using Ne.symm h⟩
  have h1 : mean (gauss 4.2 0) (fun b => if (b : ZMod p) = r then 1 else 0) + gauss 4.2 0 z ≤ 1 := by
    rw [← mean_point (gauss 4.2 0) z, ← Base.mean_add]
    refine Base.mean_le_one _ fun b => ?_
    by_cases hb : b = z
    · simp [hb, hr]
    · rw [if_neg hb, add_zero]; split_ifs <;> simp
  have h2 : (15 / 16 : ℝ≥0∞) + 1 / 16 = 1 := by
    rw [← ENNReal.add_div]; norm_num [ENNReal.div_self]
  exact (ENNReal.add_le_add_iff_right (a := 1 / 16) (by finiteness)).1 (((add_le_add_right (mass_ge hz) _).trans h1).trans h2.ge)

end Moulin.Engine.Tail
