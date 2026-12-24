import Glaze.Committees.Witness.Statement
import Glaze.Committees.Proof.Rows.Sampled
import Glaze.Committees.Proof.Attempt.Stakes
/-! # The premises are met, and the controls -/
noncomputable section
namespace Glaze.Committees.Witness
open Classical Function Common Real Ogive
open Finset hiding image
open scoped ENNReal
open AllLive (wt shift)

theorem sizes : ∀ r ∈ rows, 0 < r.N ∧ -r.low < r.W := by decide +kernel
theorem met : Met := fun r h => by
  let T : Program := fun j k y c x => round (r.ρ.exactTotal (wt y (shift c x)) (wt (shift c x) (shift c x)) j (k / 2 ^ 64))
  let Γ : Setting := ⟨r.ρ, r.draws T, r.N, 3, ∅, ⟨0, (sizes r h).1⟩, 2 ^ 70⟩
  have a : At Γ r := ⟨rfl, ⟨T, fun _ _ _ _ _ _ _ _ _ _ _ => (abs_sub_comm ..).trans_le ((abs_sub_round _).trans (by norm_num)), rfl⟩, le_rfl⟩
  exact ⟨Γ, a, rfl, rfl, (rowsFit r h).1, (sampledNear.1 r h Γ a).1, fun S _ g => by simpa [Three.triple] using passes_zero (rowsFit r h).1.wide⟩
theorem both : Both := fun r h A c => by
  have F := (rowsFit r h).1
  have g5 := (sized r h).2.1
  obtain ⟨m, hm, range⟩ : ∃ m ∈ (r.ρ.normalCount 3).support, r.test.InRange m := by
    by_contra n
    have := (le_mean _ fun m hm => (ind_pos fun i => n ⟨m, hm, i⟩).ge).trans F.outside
    rw [ENNReal.one_le_ofReal] at this; norm_num at this
  obtain ⟨n, hn, rfl⟩ := (PMF.mem_support_map_iff ..).1 hm
  obtain ⟨y, hy⟩ := (each 3 fun _ => r.ρ.exactNonce A).support_nonempty
  have same (y : Pair) : r.ρ.exactCount y c 0 = r.ρ.single := by
    simp [Row.exactCount, Row.single, wt, shift, scale_zero, abs_of_pos F.B_pos, sqrt_sq_eq_abs]
  have mem (E : ℕ) (hE : E < 2 ^ 5 * (r.chain + 1)) : some (fun g => r.ρ.value (image A (y g)), E - (0 + ∑ g, n g),
      if r.test.Inside (E - (0 + ∑ g, n g)) then some y else none) ∈ (realAttempt r.ρ r.test 0 (numberLaw r.ρ r.test) A c fun _ : Fin 3 => 0).support :=
    (PMF.mem_support_bind_iff ..).2 ⟨y, hy, (PMF.mem_support_bind_iff ..).2 ⟨n, by simp only [same]; exact hn, (PMF.mem_support_bind_iff ..).2
      ⟨E, number_pos _ _ g5 hE, (PMF.mem_support_pure_iff ..).2 (if_pos (by rwa [zero_add])).symm⟩⟩⟩
  have top : r.high + r.W ≤ 2 ^ 5 * r.chain := g5 ▸ F.ranged.2.1
  have low := (sizes r h).2
  have l : r.low ≤ ∑ g, n g := range.1
  have u : ∑ g, n g ≤ r.high := range.2
  have z : r.low ≤ 0 := F.ranged.1
  refine ⟨⟨_, _, y, if_pos (show r.test.Inside _ from ⟨?_, ?_⟩) ▸ mem (∑ g, n g).toNat (by omega)⟩, _, _,
    if_neg (show ¬ r.test.Inside _ from fun i => ?_) ▸ mem (2 ^ 5 * r.chain) (by omega)⟩
  · omega
  · show _ < (r.W : ℤ); omega
  · have : _ < (r.W : ℤ) := i.2
    push_cast at this top; omega
theorem windowNeeds : WindowNeeds := by unfold WindowNeeds Test.Inside Test.Passes; decide +kernel
theorem ditherNeeds : DitherNeeds := by
  refine ⟨fun ρ e => ?_, fun ρ y c X => ?_, Pi.single 0 1, (Pi.single 0 20000, 0), ?_⟩
  · rw [show ⌊(1 / 2 : ℝ)⌋ = 0 by norm_num [Int.floor_eq_iff], zpow_zero] at e
    exact (rpow_lt_one ρ.ϱ_pos.le ρ.ϱ_lt_one (by norm_num)).ne' e
  · intro ν₂ θ h
    rw [Row.exactCount, ditherMean, Row.ϱ_rpow, mul_div_cancel₀ _ ρ.u₁_pos.ne', sqrt_eq_zero'.2 (sub_nonpos.2 h.le), ← exp_add, ENNReal.ofReal_lt_ofReal_iff (exp_pos _), exp_lt_exp]
    simp only [θ]; norm_num; linarith
  · have e : scale (Pi.single 0 1) (Pi.single 0 20000 : Vec 5 ℤ) 0 = 20000 := by decide +kernel
    have : 20000 * 20000 ≤ wt (shift (Pi.single 0 1) (Pi.single 0 20000, 0)) (shift (Pi.single 0 1) (Pi.single 0 20000, 0)) := by
      simp only [wt, shift, scale_zero, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
      generalize scale (Pi.single 0 1) (Pi.single 0 20000 : Vec 5 ℤ) = v at e
      rw [← e]; exact single_le_sum (f := fun j => v j * v j) (fun _ _ => mul_self_nonneg _) (mem_univ 0)
    have r : (400000000 : ℝ) ≤ wt (shift (Pi.single 0 1) (Pi.single 0 20000, 0)) (shift (Pi.single 0 1) (Pi.single 0 20000, 0)) := by exact_mod_cast this
    rw [lt_div_iff₀ (by norm_num [five, rows, line])]
    refine lt_of_lt_of_le ?_ r
    norm_num [five, rows, line, Row.B]
theorem masksNeed : MasksNeed := by
  refine ⟨fun e => ?_, ![1, 1, 0], 0, 0, 0, by decide, rfl, by decide⟩
  have := congrArg (mean · fun x => ind (x.1 = 1)) e
  simp only [masked, drawn, mean_map', mean_bind', mean_pure', mean_const, mean_ind_eq, unif_apply] at this
  simp at this
  exact absurd this.symm (by simp)
theorem orderNeeds : OrderNeeds := fun Γ τ A k x =>
  ⟨_, fun w => ⟨-(model Γ τ).mix A k x w, 0, by rw [Core.Model.sum, neg_add_cancel]⟩⟩
theorem tight : Tight := ⟨excess_tight, fun _ h => let ⟨_, _, f⟩ := line_of h; f.tight⟩
end Glaze.Committees.Witness
