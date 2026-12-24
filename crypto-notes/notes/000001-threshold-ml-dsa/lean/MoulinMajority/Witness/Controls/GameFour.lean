import MoulinMajority.Witness.Controls.GameChain
import MoulinMajority.Witness.Controls.GameReach
import MoulinMajority.Witness.Controls.GameSame
import MoulinMajority.Witness.Controls.GameStart
open Common.Hop
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem worth_form (stop : Bool) (aim : Aim G4) (k₀ : ℕ) (σ : (U4 G4).σ) : ∃ L : Table G4 → ℝ≥0∞,
    worthC own true ρ0 (μ4 stop aim k₀) (pay4 G4) A4 σ = avg (unif (Table G4)) L ∧
    ∀ T, ∃ w m k a κ, Inv 9 T w m k a ∧ m.spread = false ∧
      k (lineC ((m.body (o4 T)).entry i4)) (lineOf G4.point i4 ((m.body (o4 T)).entry i4)) = .done κ ∧
      (∀ o, κ.out i4 o .keyMask 0 = ((P0.points t4 i4 o true 0).1, 0)) ∧
      L T = avg (step ρ0 (μ4 stop aim k₀) (.reply 0 (lineC ((m.body (o4 T)).entry i4)) p0) (w, σ))
        (fun y => pay4 G4 0 y.2.2) := by
  obtain ⟨-, h0⟩ := reach_next (n := 0) (by decide) (show Reach 0 (.send {} _) from reaches)
  have h1 := h0 0
  rw [show rep 0 0 = (r1, 0) from rfl, Reach, if_pos (by decide)] at h1
  obtain ⟨m1, k1, hk1, hsp1, hR1⟩ := h1
  have hR1' : Reach 1 (.send m1 k1) := by rw [Reach, if_pos (by decide)]; exact ⟨m1, k1, rfl, hsp1, hR1⟩
  refine ⟨fun T => Hop.val (step ρ0 (μ4 stop aim k₀)) (fun x z => pay4 G4 x z.2) (lines 9 (.sent (m1.body (o4 T))))
    (w1 T m1 k1, σ), ?_, fun T => ?_⟩
  · refine (worth_eq _ _ _ _ _).trans ?_
    unfold worth A4
    rw [val_ask, start4 stop aim k₀ _ rfl, ← pmf_pure', avg_pure_m, val_ask,
      reply1 stop aim k₀ _ hk1, Shared.Gauss.Tool.Hyb.avg_map]
  · obtain ⟨w9, m9, k9, a9, h9, hr9, hv⟩ := val_lines stop aim k₀ σ T 8 le_rfl _ m1 k1 _ (inv1 T m1 k1) hR1'
    obtain ⟨hsp9, h10⟩ := reach_next (by decide) hr9
    have h10e := h10 ((m9.body (o4 T)).entry i4)
    rw [show rep 9 ((m9.body (o4 T)).entry i4) = (lineC ((m9.body (o4 T)).entry i4),
      lineOf G4.point i4 ((m9.body (o4 T)).entry i4)) from rfl, Reach, if_neg (by decide)] at h10e
    obtain ⟨κ, hκ, hout⟩ := h10e
    refine ⟨w9, m9, k9, a9, κ, h9, hsp9, hκ, hout, ?_⟩
    show Hop.val _ _ (lines (8 + 1) _) _ = _
    rw [hv, lines, val_ask]
    simp only [lines, val_ret]
    rfl
end MoulinMajority.Ablation.Game
