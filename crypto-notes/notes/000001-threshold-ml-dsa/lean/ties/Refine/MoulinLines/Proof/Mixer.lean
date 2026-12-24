import Refine.MoulinLines.Proof.Apply
import Refine.MoulinLines.Proof.Windows
/-! # The claims on the mixer -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

theorem mixer (h64 : Words64) : Mixer where
  character := character_spec h64
  made M order ho hp h4 hc := by
    rw [← ho] at hp h4 hc
    exact ⟨spec_mono (paley_new_spec h64 order hp h4 hc) fun U h => mixes h64 (ho ▸ h), fun n hn piece e =>
      spec_mono (with_piece_spec h64 order piece hp h4 hc hn e) fun U h => mixes h64 (ho ▸ h)⟩
  made_stops := made_stops
  apply_stops := apply_stops
end Refine.MoulinLines
