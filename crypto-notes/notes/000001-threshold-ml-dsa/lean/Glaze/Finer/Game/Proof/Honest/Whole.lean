import Glaze.Finer.Game.Proof.Honest.WholeSigns
import Glaze.Finer.Game.Proof.Honest.Printed
import Glaze.Finer.Game.Proof.Tame
import Glaze.Finer.Game.Argument.Main
-- A copy of `Glaze.Game.Proof.Honest.Whole` for cells of 11 bits and more signers.
/-! # The honest run over the argument is near the plain experiment, and it signs -/
namespace Glaze.Game.Run
open Common Prem Game.Path

theorem runs₃_of (rare : FlagRare) : Runs₃ := runs₃_of_complete honestChecks rare
theorem runs₃ : Runs₃ := runs₃_of fun _ J last bad => flag_rare bad J last
theorem signs₃ : Signs₃ := fun Γ _ _ _ _ J _ _ row spec sound fits B cap hl good a even d hd => by
  obtain ⟨o, fit⟩ := exists_fit_out
  have ok := sound.check d (given_passes (fun z => by simpa [z] using sound.rate) hd) J.S fits.1 fits.2.2.2.2
  let g : Table Γ := fun | .inl _ => o | .inr z => z.law.support_nonempty.some
  obtain ⟨σ, hσ⟩ := trial_mem row fits.1 (k := (a, image a.2 d.secret)) even fit (fun i hi => (ok i hi).2)
    (fun i hi => possible_of_fail row (signer row even (ok i hi).2 fit).honest.1.2.2.1 (spec ▸
      ((Qty.figured .spec Pingo.Scores.specNearHaar _ row).fail _ _ (ok i hi).1 fit (room row (ok i hi).2 fit)).trans
        (ENNReal.ofReal_le_ofReal (by norm_num)))) (g := g) fun _ => rfl
  obtain ⟨G, sup, works, m⟩ := signed_mem (Witness.rows_block _ row).1 B hd
    (fun | .inl _ => PMF.mem_support_uniformOfFintype (α := Out) _ | .inr z => z.law.support_nonempty.some_mem) hσ
  exact signs₃_pos honestChecks row (spec ▸ nearHaarTame _ Pingo.Scores.specNearHaar) fits cap hl good sup works m

end Glaze.Game.Run
