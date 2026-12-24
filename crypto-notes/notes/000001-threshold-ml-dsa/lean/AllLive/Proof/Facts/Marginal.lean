import AllLive.Proof.Plan.Facts
import Common.Tools.Product
/-! # Values at chosen coordinates of independent draws -/
noncomputable section
namespace AllLive.Proof
open Common Function
open Finset hiding image
open scoped ENNReal
variable {d : ℕ} {τ : Type} [Fintype τ]

/-- The value fixed at a coordinate, if it is chosen. -/
def fixAt (sel : τ → Fin d × Fin (5 * 256)) (u : τ → ℤ) (p : Fin d × Fin (5 * 256)) : Option ℤ :=
  if h : ∃ t, sel t = p then some (u h.choose) else none
def massAt (P : ℤ → ℝ≥0∞) (f : Option ℤ) (z : ℤ) : ℝ≥0∞ := match f with | some v => if z = v then P z else 0 | none => P z

theorem tsum_massAt (P : ℤ → ℝ≥0∞) (hP : ∑' y, P y ≤ 1) (f : Option ℤ) : ∑' z, massAt P f z ≤ f.elim 1 P := by
  cases f with
  | none => exact hP
  | some v => simp only [massAt, Option.elim]; rw [tsum_ite_eq]

theorem tsum_prod_fun {ι : Type} [Fintype ι] (F : ι → ℤ → ℝ≥0∞) : ∑' y : ι → ℤ, ∏ i, F i (y i) = ∏ i, ∑' z, F i z :=
  Subgaussian.tsum_pi (B := fun _ => ℤ) F

theorem prod_fix (sel : τ → Fin d × Fin (5 * 256)) (hsel : Injective sel) (u : τ → ℤ) (P : ℤ → ℝ≥0∞) :
    ∏ p, (fixAt sel u p).elim 1 P = ∏ t, P (u t) := by
  have hf : ∀ t, fixAt sel u (sel t) = some (u t) := fun t => by
    have h : ∃ t', sel t' = sel t := ⟨t, rfl⟩
    simp only [fixAt, dif_pos h]; rw [hsel h.choose_spec]
  rw [← prod_subset (subset_univ (univ.image sel)) fun p _ hp => ?_, prod_image fun a _ b _ e => hsel e]
  · exact prod_congr rfl fun t _ => by rw [hf]; rfl
  · have : ¬ ∃ t, sel t = p := fun ⟨t, ht⟩ => hp (mem_image.2 ⟨t, mem_univ _, ht⟩)
    simp [fixAt, dif_neg this]

/-- If one draw has at most `c` times a product of masses of total at most one, the values of `d` independent draws at
chosen coordinates of the first part have at most `c^d` times the product of their masses. -/
theorem marginal_le (S : PMF Pair) (c : ℝ≥0∞) (P1 P2 : ℤ → ℝ≥0∞) (h1 : ∑' y, P1 y ≤ 1) (h2 : ∑' y, P2 y ≤ 1)
    (hS : ∀ x, S x ≤ c * ((∏ i, P1 (x.1 i)) * ∏ i, P2 (x.2 i)))
    (sel : τ → Fin d × Fin (5 * 256)) (hsel : Injective sel) (u : τ → ℤ) :
    (each d fun _ => S).map (fun G t => (G (sel t).1).1 (sel t).2) u ≤ c ^ d * ∏ t, P1 (u t) := by
  set F : Fin d → Pair → ℝ≥0∞ := fun j x => c * ((∏ i, massAt P1 (fixAt sel u (j, i)) (x.1 i)) * ∏ i, P2 (x.2 i))
  rw [PMF.map_apply]
  refine (ENNReal.tsum_le_tsum fun G => ?_).trans (b := ∑' G : Fin d → Pair, ∏ j, F j (G j)) ?_
  · split_ifs with hG
    · rw [each_apply]
      refine prod_le_prod' fun j _ => (hS (G j)).trans (mul_le_mul' le_rfl (mul_le_mul' (le_of_eq ?_) le_rfl))
      refine prod_congr rfl fun i _ => ?_
      unfold massAt fixAt
      split_ifs with h
      · dsimp only; rw [if_pos]; have := congrFun hG h.choose; rw [this, h.choose_spec]
      · rfl
    · exact zero_le
  rw [Subgaussian.tsum_pi (B := fun _ => Pair) F]
  have hj : ∀ j, ∑' x : Pair, F j x ≤ c * ∏ i, (fixAt sel u (j, i)).elim 1 P1 := by
    intro j
    simp only [F]
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_prod_fun]
    calc (∏ i, ∑' z, massAt P1 (fixAt sel u (j, i)) z) * ∏ _i : Fin (6 * 256), ∑' z, P2 z
        ≤ (∏ i, (fixAt sel u (j, i)).elim 1 P1) * 1 :=
          mul_le_mul' (prod_le_prod' fun i _ => tsum_massAt P1 h1 _) (prod_le_one' fun _ _ => h2)
      _ = _ := mul_one _
  refine (prod_le_prod' fun j _ => hj j).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← prod_fix sel hsel u P1, Fintype.prod_prod_type]
end AllLive.Proof
