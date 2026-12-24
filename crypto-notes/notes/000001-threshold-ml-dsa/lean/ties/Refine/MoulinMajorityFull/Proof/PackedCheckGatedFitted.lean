import Refine.MoulinMajorityFull.Proof.PackedCheckGatedOpen
import Refine.MoulinMajorityFull.Proof.PackedCheckGatedSlots
import Refine.MoulinMajorityFull.Proof.PointsSpecDivide
import Refine.MoulinMajorityFull.Proof.PointsSpecOpen
import Refine.MoulinMajorityFull.Proof.PointsSpecSymbols
open Moulin moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset Classical
variable [X : MoulinMajority.Rust.Ext]

def coefList (ps : List ℕ) (d n : ℕ) (rv : List Moulin.Fp) : List Moulin.Fp :=
  (List.range n).flatMap fun g => (List.range (d + 1)).map fun r =>
    weighL ((coefL ((numL ps : List Moulin.Fp).take (d + 1)) d).getD r []) ((colL rv n g).take (d + 1))

theorem over_slots_fitted_spec (seats : Slice U8) (degree : Usize) (hdeg : degree.val + 1 ≤ seats.val.length)
    (hsz : seats.val.length ≤ 256) (hnd : (numL (seats.val.map (·.val)) : List Moulin.Fp).Nodup)
    (rows : Slice field.Fp) (hrok : ∀ y ∈ rows.val, FpOk y) (hrl : rows.val.length = 16 * seats.val.length)
    (factors : Slice Kp) {n : ℕ} {F : ℕ → MoulinMajority.Check.Kp} (hf : Check.Tab Check.Is4 factors.val n F)
    (slots : Slice field.Fp) (hsok : ∀ y ∈ slots.val, FpOk y) (hsn : slots.val.length = n) :
    packed.check.over_slots_fitted seats degree rows factors slots ⦃ r =>
      (r.isSome ↔ ∀ g < 16, FitsL (numL (seats.val.map (·.val))) (colL (rows.val.map fpOf) 16 g) degree.val) ∧
      ∀ v, r = some v → ∃ cs : alloc.vec.Vec field.Fp,
        cs.val.map fpOf = coefList (seats.val.map (·.val)) degree.val 16 (rows.val.map fpOf) ∧
        Check.Is4 v (∑ s ∈ range n, F s * gateProd cs.val degree.val (fpOf (slots.val.getD s 0#u64))) ⦄ := by
  have hmx : seats.val.length ≤ Usize.max := by scalar_tac
  have ub : (2 : ℕ) ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold packed.check.over_slots_fitted
  step with points_Fit_coefficients_spec fpLaws seats degree hdeg (by omega) as ⟨F', hF'⟩
  have hFL := hF'
  obtain ⟨hs1, ho1, hw1, hwg, -, -⟩ := hF'
  have hsv : F'.parties.val = seats.val.length := by rw [hs1]; simp [FitL.coefficients, FitL.new]
  have hov : F'.opens.val = degree.val + 1 := by rw [ho1]; simp [FitL.coefficients, FitL.new, coefL]
  have hwl : F'.weights.val.length = seats.val.length := by
    have := congrArg List.length hw1; simp only [List.length_map] at this; rw [this]
    simp [FitL.coefficients, FitL.new, coefL, numL]; omega
  step with points_Fit_open_spec fpLaws F' _ hFL rows hrok (by omega) (by omega) (by omega)
    (by rw [hrl, hsv, Nat.mul_div_cancel _ (by omega)]) (by omega) (by
      rw [hrl, hwl]
      have h2 := Nat.mul_le_mul hsz hsz
      have e2 : 16 * seats.val.length * seats.val.length = 16 * (seats.val.length * seats.val.length) := by ring
      omega) as ⟨o, hoe, hog⟩
  have hrv : (rows.val.map fpOf).length = 16 * (seats.val.map (·.val)).length := by simp [hrl]
  simp only [fpLaws_val] at hoe
  rw [coefficients_open _ _ (by simpa using hdeg) hnd hrv] at hoe
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
    split_ifs at hoe with hall
    · simp at hoe
    · exact ⟨by simp [hall], fun v hv => by cases hv⟩
  | some val =>
    split_ifs at hoe with hall
    · simp only [Option.map_some, Option.some.injEq] at hoe
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
      have hvg : ∀ y ∈ val.val, FpOk y := hog val rfl
      have hvl : (degree.val + 1) * 16 ≤ val.val.length := by
        have := congrArg List.length hoe; simp [List.length_flatMap] at this; rw [this]; ring_nf; omega
      step with slot_outer_spec degree slots val hsok hvg hvl (by omega) (alloc.vec.Vec.with_capacity Kp (Slice.len slots))
        (by simp [alloc.vec.Vec.with_capacity]) as ⟨ps, hps⟩
      rw [hsn] at hps
      have hdps : (alloc.vec.Vec.deref ps).val = ps.val := by simp [alloc.vec.Vec.deref]
      step with over_slots_spec (items := alloc.vec.Vec.deref ps) hf (by rw [hdps]; exact hps) (le_refl _) as ⟨f1, hf1⟩
      refine ⟨iff_of_true rfl hall, fun v hv => ?_⟩
      simp only [Option.some.injEq] at hv
      subst hv
      exact ⟨val, hoe, by simpa [List.getD_eq_getElem?_getD] using hf1⟩
    · simp at hoe
end Refine.MoulinMajorityFull.Packed
