import AllLive.Proof.Box.FreshWorld
/-! # The points of a completion are new, up to the mass of a challenge input -/
noncomputable section
namespace AllLive.Proof.Fresh
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (B Cells)
open Rime.Core.Anew (Fits listOf)
variable {r : Row} {S : Type}

theorem fits_of (hI : InputMass) (ok : r.Ok) (A : Mat) (mu : Dig) (off : Pad r.bits) {q : PMF S} {w : S → Vec 6 Fq}
    (flat : RatioLe (.ofReal es) (q.map w) (unif _)) (keep : Fin 8 → Prop) :
    Fits inputMass q (fun z => Inner.points mu (Inner.cellsAt (r := r) A off (w z))) keep := by
  refine ⟨fun z => points_injective' mu A off _, fun y => ?_⟩
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  by_cases h : ∃ (X : Cells) (j : Fin 8), Inner.points mu X j = y
  · obtain ⟨X, j, rfl⟩ := h
    let E : Set (Vec 6 Fq) := {x | ∃ i, (Inner.cellsAt (r := r) A off x).w1 i = X.w1 j}
    refine ((q.toOuterMeasure.mono (s₂ := w ⁻¹' E) fun z hz => ?_).trans_eq (PMF.toOuterMeasure_map_apply ..).symm).trans ?_
    · obtain ⟨i, -, e⟩ := List.mem_map.1 (of_eq_true hz); exact ⟨i, (Rime.Core.points_eq e).2⟩
    have hE := hI r A off (X.w1 j) ok.bits
    have e0 : (0 : ℝ) ≤ es := zero_le_one.trans (by unfold es MomentMatching.e1r εs; rw [le_div_iff₀ (by norm_num)]; norm_num)
    have hE' : (unif (Vec 6 Fq)).toOuterMeasure E ≤ .ofReal (1 / 2 ^ 6096) := by
      refine hE.trans_eq ?_
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [inputMass, div_eq_mul_one_div, ENNReal.ofReal_mul e0]
    refine le_trans ?_ (mul_le_mul' le_rfl hE')
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases u : x ∈ E
    · exact ((Set.indicator_of_mem u _).trans_le (flat x)).trans_eq (congrArg _ (Set.indicator_of_mem u _).symm)
    · exact (Set.indicator_of_notMem u _).trans_le zero_le
  · refine (le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun z _ hz => h ?_))).trans zero_le
    obtain ⟨i, -, e⟩ := List.mem_map.1 (of_eq_true hz); exact ⟨_, i, e⟩
end AllLive.Proof.Fresh
