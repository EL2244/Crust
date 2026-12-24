import Graupel.Proof.GateWitSpec
import Graupel.Proof.Rejection.FlatChk
open Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Gate.Wit
open MeasureTheory Matrix Finset Mldsa.LawG Mldsa.LawG.Lb Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000

theorem flat_reindex {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (e : m ≃ n) {U : Matrix n n ℝ}
    (h : Flat U) : Flat (U.submatrix e e) where
  orth := by rw [transpose_submatrix, submatrix_mul_equiv, h.orth, submatrix_one_equiv]
  flat a i := by rw [submatrix_apply, h.flat, Fintype.card_congr e]
theorem sized : Sized := by
  obtain ⟨h1, h2, h3⟩ := Mask.σm_shipped
  have s := FlatM.flat_Pm FlatM.chk_syl_5 FlatM.pm_syl_5
  have hU := FlatM.flat_kron (FlatM.flat_Pm FlatM.chk_p1_19 FlatM.pm_p1_19) (FlatM.flat_kron s s)
  refine ⟨h1, ⟨_, flat_reindex (Fintype.equivOfCardEq (h1.trans (by simp))) hU⟩,
    ⟨⟨fun j => {(.inl (j, 0, false), false)}, fun j j' h => by simp [h], _, fun _ => mem_singleton_self _⟩⟩, ⟨h2, h3⟩,
    fun _ => false, fun h => ?_⟩
  have : pairs.φ (fun _ => false) < 1 := by
    show ∏ p : Mask.Pr (Fin 7) (Fin 10072), _ < 1
    refine lt_of_lt_of_eq (prod_lt_prod_of_nonempty₀ (g := fun _ => (1 : ℝ)) (fun p _ => ?_) (fun p _ => ?_) univ_nonempty)
      prod_const_one <;> cases p <;> simp [Mask.φ1, Mask.φ2, Ad.SrcB.blk] <;> norm_num
  exact this.ne h

def clipped {Ξ : Type} [Fintype Ξ] (Y : Layout Co (Fin 7)) (S : Source Ξ Co) (top g t : ℝ) : Tests Y Unit Bool Ξ :=
  let p j ξ := g * Real.exp (min (Rejection.Abstract.logRatio (rho ^ 2) (Pi.single (Y.rep j) t) (S.x ξ)) top)
  { fixed (Ξ := Ξ) Y t 0 0 with g := fun _ _ _ => g, pa := fun j _ _ ξ => 1 / 2 * p j ξ, pr := fun j _ _ ξ => 1 / 2 * (1 - p j ξ) }
theorem clip_bounds {x y : ℝ} (h0 : 0 < x) (h : x ≤ y) : 1 / 2 * (0.56 * x) ≤ 1 / 2 * (0.56 * y * (1 + 33 / 2 ^ 38)) ∧
    1 / 2 * (0.56 * y - 5675 / 10000 * (y - x) - 33 / 2 ^ 38 * (0.56 * x)) ≤ 1 / 2 * (0.56 * x) := by
  constructor <;> norm_num <;> linarith
theorem live : Live := fun Y U σ => by
  have hs (j t) : normSq (Pi.single (Y.rep j) t : Co → ℝ) = t ^ 2 := by
    rw [normSq, sum_eq_single (Y.rep j) (fun a _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simp
  set top : ℝ := 43 / 5 * (6115 / 100000) with ht
  have hc : 0.56 * Real.exp top ≤ 9602 / 10000 := by
    have h := (abs_le.1 (Real.exp_bound (x := top) (by norm_num [ht, abs_le]) (n := 4) (by norm_num))).2
    norm_num [ht, sum_range_succ, Nat.factorial] at h ⊢; linarith
  have hm (s) : 0.56 * Real.exp (min s top) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (min_le_right s top)) (by norm_num)).trans (hc.trans (by norm_num))
  refine ⟨clipped Y (source U σ) top 0.56 (0.0611 * rho), fun j _ => ⟨hs j _, rfl⟩, 6115 / 100000, top, fun _ _ _ _ => 0,
    by norm_num, le_rfl, le_rfl, fun j _ => (hs j _).trans_le ?_, fun _ _ _ => by simp [clipped, fixed],
    fun _ _ => by simp [clipped, fixed], fun _ _ _ => by norm_num [clipped], fun _ _ _ => by norm_num [clipped],
    fun _ _ _ => hc, fun j a l ξ => ?_, fun j a l ξ => ?_, fun j a ξ => ?_, fun j a l ξ _ hS => ?_, fun j a l ξ _ hS => ?_,
    fun j a l ξ _ hS => ?_, fun _ _ _ => measurable_const, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => by simp,
    fun _ _ _ => by simp, fun _ _ => by simp <;> positivity, fun j a l ξ _ => ?_⟩
  · nlinarith [sq_nonneg rho]
  · simp only [clipped]; positivity
  · simp only [clipped]; linarith [hm (Rejection.Abstract.logRatio (rho ^ 2) (Pi.single (Y.rep j) (0.0611 * rho)) ((source U σ).x ξ))]
  all_goals simp only [clipped, fixed, Tests.theta] at *
  · simp only [Fintype.sum_bool]; ring
  · rw [min_eq_left hS, sub_self, abs_zero]; positivity
  · have e := Real.exp_le_exp.2 hS.le
    rw [min_eq_right hS.le]
    exact (clip_bounds (Real.exp_pos _) e).1
  · have e := Real.exp_le_exp.2 hS.le
    rw [min_eq_right hS.le]
    exact (clip_bounds (Real.exp_pos _) e).2
  · simp only [smooth, integral_zero]
    rw [abs_nonpos_iff.2 ?_ |> fun h => le_antisymm h (abs_nonneg _)]
    · positivity
    · ring

end Graupel.Proof.Gate.Wit
