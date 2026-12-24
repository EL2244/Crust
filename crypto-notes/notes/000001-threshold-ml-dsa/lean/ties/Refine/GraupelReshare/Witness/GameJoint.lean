import Refine.GraupelReshare.Witness.GameDeploy
import Refine.Graupel.Witness.Joint
/-! # A deployment of the game whose evaluator is correct -/
noncomputable section
namespace Refine.GraupelReshare.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
open Refine.Graupel.Witness.Joint (circuit returns right copy eval_eq passes_iff)

theorem shows {e e' u u'} (h : (kem.encaps e u).1 = (kem.encaps e' u').1) : u = u' := funext fun i => by
  have := congrFun h (i.castLE (by decide))
  simpa [kem, Fin.ofNat, Nat.mod_eq_of_lt i.2] using this
set_option exponentiation.threshold 600 in
theorem at_most (f : Key → Bool) (one : ∀ u u', f u → f u' → u = u') : odds (f <$> sample (unif Key)) ≤ 1 / 2 ^ 256 := by
  by_cases h : ∃ v, f v
  · obtain ⟨v, hv⟩ := h
    obtain rfl : f = fun u => decide (u = v) := funext fun u => Bool.eq_iff_iff.2 ⟨fun a => decide_eq_true (one _ _ a hv),
      fun a => (of_decide_eq_true a : u = v) ▸ hv⟩
    unfold odds; simp; norm_num
  · obtain rfl : f = fun _ => false := funext fun u => Bool.eq_false_iff.2 fun a => h ⟨u, a⟩
    unfold odds; simp
set_option maxRecDepth 20000 in
theorem rates : ∃ ρ : Rates kem.kem, ρ.δ = 0 ∧ ρ.δ' = 0 ∧ ρ.γ = 1 / 2 ^ 256 :=
  ⟨⟨0, 0, 1 / 2 ^ 256, by unfold Kem.Fails odds; simp [kem], fun k _ => by unfold odds; simp [kem],
    fun k _ c => at_most _ fun u u' a b => shows (e := k.1) (e' := k.1)
      ((@of_decide_eq_true _ (_) a).trans (@of_decide_eq_true _ (_) b).symm)⟩, rfl, rfl, rfl⟩
theorem deploys : Deploys := by
  obtain ⟨E, -, alike, passes, correct⟩ := _root_.Graupel.Evaluator.witnesses.2.1
  refine ⟨deploymentOf (circuit E) id (returns E), rfl, fun _ => ⟨rfl, rfl⟩, standard _ _ _, ⟨_, _, _, _, HEq.rfl⟩,
    le_trans (MeasureTheory.OuterMeasure.mono _ fun κ h r => h (right E alike r)) correct, fun T => ?_, ⟨?_, fun _ => ?_⟩, rates⟩
  · obtain ⟨α, h⟩ := passes T
    exact ⟨α, show (copy E).passes ((copy E).eval T α) by rwa [eval_eq, passes_iff]⟩
  · refine lt_of_le_of_lt (card_le_card (t := {2}) fun j hj => ?_) (show #{(2 : Party)} < 2 by simp)
    simpa [bad] using hj
  · exact show 0 < 2 ∧ 2 ≤ 3 ∧ 3 ≤ 128 by decide
end Refine.GraupelReshare.Witness
