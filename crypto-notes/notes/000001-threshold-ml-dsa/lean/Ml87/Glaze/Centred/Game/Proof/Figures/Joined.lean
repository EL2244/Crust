import Ml87.Glaze.Centred.Game.Proof.Figures.Reading
import Glaze.Proof.Cheaters
import Ml87.Glaze.Centred.Game.Proof.Top
-- A copy of `Glaze.Centred.Game.Proof.Figures.Joined` at the constants of ML-DSA-87.
/-! # The integer programs, a control, and the parts joined -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open JointTest MeasureTheory
open scoped RealInnerProductSpace ENNReal

theorem programmed : Programmed := by unfold Programmed; decide +kernel

theorem atSpec_of (toKeyOnly : ToKeyOnly) (hF : SpecFigured) : AtSpec := by
  intro Γ n C U j A row on rot dealer covers caps sub cnt
  obtain ⟨⟨z, t, f, l, a⟩, c⟩ := id caps
  have fit : Γ.Fits n := ⟨row, on, dealer, fun s => by rw [z, t, f, l, rot]; exact hF _ (on s), covers, by rw [a]; norm_num, by rw [a]; norm_num,
    lt_of_lt_of_le (by norm_num) c.2.2.1⟩
  exact (toKeyOnly Γ n C U j A fit sub cnt).trans
    (reading n _ _ caps ((by decide +kernel : ∀ ρ ∈ rows, ρ.m ≤ 9) _ row) (keyOnly_nonneg ..) (covers 0).1)

/-- The identity as a rotation. -/
def still : Rotation := ⟨Unit, pure (), fun _ => .refl ℝ _, fun _ i j => if i = j then 2 ^ 40 else 0⟩
theorem stillFails : StillFails := fun (h : still.NearHaar) => by
  have := Glaze.projLaw_prob 256 1
  let e : Vec 257 := EuclideanSpace.single 0 1
  have ne : ‖e‖ = 1 := by simp [e]
  have m : ∀ ω, still.mean ω e = e := fun ω => by
    ext i; simp [Rotation.mean, still, e, ite_div]; split <;> norm_num
  have t := h.tails e e ne ne 1
  have l : still.law.toOuterMeasure {ω | (1 : ℝ) ≤ ⟪e, still.mean ω e⟫} = 1 := by
    have : {ω | (1 : ℝ) ≤ ⟪e, still.mean ω e⟫} = Set.univ := by
      ext ω; simp [m, ne]
    rw [this]; exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  set c : ℝ := 1 - 2.1 / 10 ^ 5 with hc
  have c0 : 0 < c := by norm_num [hc]
  have s : projLaw 256 1 (Set.Ici c) = projLaw 256 1 (Set.Iic (-c)) := by
    conv_lhs => rw [← Glaze.projLaw_neg 256 1]
    rw [Measure.map_apply measurable_neg measurableSet_Ici]; congr 1; ext x; simp [le_neg]
  have u : projLaw 256 1 (Set.Ici c) + projLaw 256 1 (Set.Iic (-c)) ≤ 1 := by
    rw [← measure_union (by rw [Set.disjoint_left]; intro x hx hy; simp at hx hy; linarith) measurableSet_Iic]; exact prob_le_one
  have half : projLaw 256 1 (Set.Ici c) ≤ 2⁻¹ := by
    rw [← s, ← two_mul] at u
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact u
  have p1 : (2 : ℝ≥0∞) ^ (-21.5 : ℝ) ≤ 2 ^ (-2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have p2 : (2 : ℝ≥0∞) ^ (-169.9 : ℝ) ≤ 2 ^ (-2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have q : (2 : ℝ≥0∞) ^ (-2 : ℝ) = 4⁻¹ := by rw [ENNReal.rpow_neg]; norm_num
  rw [l] at t
  have w : (1 : ℝ≥0∞) ≤ (1 + 4⁻¹) * 2⁻¹ + 4⁻¹ := t.trans (by rw [← q]; gcongr)
  have := ENNReal.toReal_mono (by finiteness) w
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)] at this
  norm_num at this

end Glaze.Game.Qty
