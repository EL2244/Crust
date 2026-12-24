import Ml87.Glaze.Centred.Game.Proof.Honest.WholeSigns
import Ml87.Glaze.Centred.Game.Proof.Honest.Printed
import Ml87.Glaze.Centred.Game.Proof.Tame
import Ml87.Glaze.Centred.Game.Argument.Main
-- A copy of `Glaze.Centred.Game.Proof.Honest.Whole` at the constants of ML-DSA-87.
/-! # The honest run over the argument is near the plain experiment, and it signs -/
namespace Glaze.Game.Run
open Common Common.KeyOnly Prem Game.Path Finset

theorem runs₃_of (rare : FlagRare) : Runs₃ := runs₃_of_complete honestChecks rare
theorem runs₃ : Runs₃ := runs₃_of fun _ J last bad => flag_rare bad J last
/-- A table whose hash is constant and whose other answers over the check are zero. -/
def flatTable (Γ : Setting) (o : Out) : Table Γ := fun
  | .inl _ => o | .inr (.padCommit ..) | .inr (.cellPad ..) | .inr (.content ..) | .inr (.mask ..) => 0
/-- If the rests of the members pass, some table lets the pool with no parties give a signature. -/
theorem pool_signs {Γ : Setting} {J : Job Γ} (row : Γ.row J.B.row ∈ rows) (spec : Γ.R = .spec) (size : #J.S = (Γ.row J.B.row).T') (B : 0 < J.B.blocks)
    {k : Public} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) {d : Deal Γ.ρ} (ok : ∀ i ∈ J.S, let x := Γ.Δ.rest d J.S i
      Short (Γ.Δ.shape J.B.row x) ∧ ((Γ.row J.B.row).checked x (Γ.Δ.shape J.B.row x)).Passes 60 54.9 0.0159925) :
    ∃ o σ, JointTest.Fit (sampleInBall o) ∧ ∃ G : Table₄ Γ, (∀ y, G y ∈ (laws₃ y).support) ∧ Works G.three ∧ G.two.low = flatTable Γ o ∧
      ∀ P last, some σ ∈ (poolAt₃ G J k d P last).support := by
  obtain ⟨o, fit⟩ := exists_fit_out
  obtain ⟨σ, hσ⟩ := trial_mem row size (k := k) even fit (fun i hi => (ok i hi).2)
    (fun i hi => possible_of_fail row (signer row even (ok i hi).2 fit).honest.1.2.2.1 (spec ▸
      ((Qty.figured .spec Pingo.Scores.specNearHaar _ row).fail _ _ (ok i hi).1 fit (room row (ok i hi).2 fit)).trans
        (ENNReal.ofReal_le_ofReal (by norm_num)))) (g := flatTable Γ o) fun _ => rfl
  refine ⟨o, σ, fit, pool_mem (Witness.rows_block _ row).1 B ?_ hσ⟩
  rintro (_ | _ | _ | _ | _)
  exacts [PMF.mem_support_uniformOfFintype (α := Out) _, PMF.mem_support_uniformOfFintype (α := Dig) _,
    PMF.mem_support_uniformOfFintype (α := Pad 11) _, PMF.mem_support_uniformOfFintype (α := Dig) _, PMF.mem_support_uniformOfFintype (α := Response) _]
theorem signs₃ : Signs₃ := fun Γ _ _ _ _ J last _ row sized spec sound fits B cap hl good a even d hd => by
  obtain ⟨o, σ, -, G, sup, works, -, m⟩ := pool_signs (k := (a, image a.2 d.secret)) (sized _) spec fits.1 B even
    (sound.check d (given_passes (fun z => by simpa [z] using sound.rate) hd) J.S _ fits.1 fits.2.2.2.2)
  refine signs₃_pos (σ := σ) honestChecks row sized (spec ▸ nearHaarTame _ Pingo.Scores.specNearHaar) fits cap hl good sup works ?_
  simp only [fixed_called₃, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  exact ⟨a, PMF.mem_support_uniformOfFintype _, d, hd, 0, PMF.mem_support_uniformOfFintype _, _, m 0 last, rfl⟩

end Glaze.Game.Run
