import MoulinHelped.Proof.Check.Roots
import MoulinHelped.Witness.Controls.RunFitSix
import MoulinHelped.Witness.Controls.RunFitTau2
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

theorem P0_k1 : P0.k1 = 1 := by decide

theorem flows_nine_eq (T : Table G3) (hB : ¬ BadT T) (j : Party G3) : ∃ K : Unit → PreCommit G3 (PrepResult G3),
    walkFlows T 9 j = K () ∧ ∀ u, ∃ s k, K u = .send s k ∧ s = { echo := t3.parties, step := .commit } ∧
      ∀ r l, ∃ κ, k r l = .done κ := by
  obtain ⟨c3, hfit⟩ := fit_three T
  obtain ⟨c5, hfit5⟩ := fit_five T
  obtain ⟨c7, hfit7, hv⟩ := fit_seven T
  have h22 : ∀ e ∈ Icc 1 P0.k2, (wide (c7 0)).1 ≠ (e : Kp) := fun e he h => hB ⟨e, he, hv ▸ h⟩
  obtain ⟨cd, hcd⟩ := dealer_curves T
  have hφ : ∀ k, Check.Affine (phi T c3 c5 c7 k) := by
    intro k
    have h := P0.claim5_affine [] (wide (c3 0)).1 (tau2 T) (wide (c5 0)).1 (tau4 T) (wide (c7 0)).1
    fin_cases k
    · exact h.1 0
    · exact h.2.1 0
    · exact h.2.2
    · exact Aff.const 0
  obtain ⟨cv, hcv⟩ := Find.fourOf_curve (phi T c3 c5 c7) hφ 1 cd
  have hdealt : ∀ i ∈ t3.dealers.toFinset, vOf T i = Quad.onCurve 1 cd (G3.point i) := fun i hi => by
    funext b n; simp only [vOf, hcd b i hi]
  have hl : ∀ i ∈ t3.dealers.toFinset, skip (8, 16) ((walkReply T 8 (walkFlows T 8)).list i) = curve 1 cv (G3.point i) :=
    fun i hi => by
      show skip (8, 16) ((sentBody (walkFlows T 8 i) (ownAt T 8 i)).entry i) = _
      rw [entry_eight T hfit hfit5 hfit7 h22 i hi, hdealt i hi, hcv]
  have hex1 : ∃ c' : ℕ → Vals, ∀ i ∈ t3.dealers.toFinset,
      skip (8, 16) ((walkReply T 8 (walkFlows T 8)).list i) = curve t3.f c' (G3.point i) := ⟨cv, hl⟩
  have hfit1 : fit G3.point t3.dealers.toFinset t3.f (fun i => skip (8, 16) ((walkReply T 8 (walkFlows T 8)).list i)) =
      some hex1.choose := dif_pos hex1
  have hv0 : hex1.choose 0 = Find.fourOf (phi T c3 c5 c7) (fun b n => (cd b 0 n).1) := by
    have h0 := line_zero (fun i hi => hex1.choose_spec i hi) hl
    rw [h0, ← Find.curve_zero 1 cv, ← hcv 0, Quad.onCurve_zero]
  have hprod : (wide (hex1.choose 0)).1 * (wide (skip (8, 0) (hex1.choose 0))).1 = (wide (skip (16, 0) (hex1.choose 0))).1 := by
    rw [hv0, Find.fourOf_wide0, Find.fourOf_wide4, Find.fourOf_wide8]
    refine Plan.complete (P := P0) (hS := sized0) (v := fun b n => (cd b 0 n).1) (l := []) (hl := by simp [products])
      (r₀ := (wide (c3 0)).1) (τ₂ := tau2 T) (r₁ := (wide (c5 0)).1) (τ₄ := tau4 T) (r₂ := (wide (c7 0)).1)
      (h := fun y hy => by simp at hy) (h₂ := fun m hm => by rw [P0_k1] at hm; omega) (h₄ := fun m hm => ?_)
    have hm' : m < 6400 := by rw [P0_k2] at hm; omega
    show nth (tau4 T) m = _
    rw [show nth (tau4 T) m = tau4 T ⟨m, hm'⟩ from by unfold nth; rw [dif_pos hm']]
    exact tau4_true T hfit hfit5 hcd m (by rw [P0_k2] at hm; simp [Plan.fourth, P0_k2]; omega)
  obtain ⟨K, hK, hKf⟩ := flows_three_eq T j
  refine ⟨K, ?_, hKf⟩
  rw [flows_succ, flows_succ, flows_succ, flows_succ, flows_succ, flows_succ, hK]
  simp only [checkF, openCoin, listing, exchange, Functor.map, bind, PartySteps.bind, feed, fitted, Function.comp_apply]
  rw [hfit]
  simp only [Option.elim, PartySteps.bind, pure, foldRound, exchange, bind]
  rw [hfit5]
  simp only [PartySteps.bind]
  rw [hfit7]
  simp only [PartySteps.bind]
  rw [show require _ = (PartySteps.done () : PreCommit G3 Unit) from if_pos h22]
  simp only [PartySteps.bind]
  rw [hfit1]
  simp only [PartySteps.bind]
  rw [show require _ = (PartySteps.done () : PreCommit G3 Unit) from if_pos hprod]
  rfl
theorem flows_nine (T : Table G3) (hB : ¬ BadT T) (j : Party G3) : ∃ s k, walkFlows T 9 j = .send s k := by
  obtain ⟨K, h9, hK⟩ := flows_nine_eq T hB j
  obtain ⟨s, k, hs, -, -⟩ := hK ()
  exact ⟨s, k, h9.trans hs⟩

theorem flows_ten (T : Table G3) (hB : ¬ BadT T) (j : Party G3) : ∃ κ, walkFlows T 10 j = .done κ := by
  obtain ⟨K, h9, hK⟩ := flows_nine_eq T hB j
  obtain ⟨s, k, hs, -, hk⟩ := hK ()
  obtain ⟨κ, hκ⟩ := hk (walkReply T 9 (walkFlows T 9)) (walkReply T 9 (walkFlows T 9)).list
  refine ⟨κ, ?_⟩
  rw [flows_succ, h9, hs]
  exact hκ

theorem walkRuns_of : WalkRuns := by
  intro T hB
  refine ⟨fun n hn j => ?_, flows_ten T hB⟩
  interval_cases n
  · exact flows_zero T j
  · exact flows_one T j
  · exact flows_two T j
  · exact flows_three T j
  · exact flows_four T j
  · exact flows_five T j
  · exact flows_six T j
  · exact flows_seven T j
  · exact flows_eight T hB j
  · exact flows_nine T hB j
end MoulinHelped.Ablation.Game.Fit
