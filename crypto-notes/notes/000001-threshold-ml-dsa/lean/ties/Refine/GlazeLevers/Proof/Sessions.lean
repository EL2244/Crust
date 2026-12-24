import Refine.GlazeLevers.Proof.Class
import Refine.GlazeLevers.Proof.Ring
import Refine.GlazeLevers.Proof.Matrix
import Refine.GlazeLevers.Proof.Session
import Refine.GlazeLevers.Proof.Session.Erase
import Refine.GlazeLevers.Proof.Check
import Refine.GlazeSamples.Main
/-! # Plans, sessions and Check on the laws below -/
namespace Refine.GlazeLevers

theorem sessions [glaze_lasting_levers.Ext] (w : Glaze.Words64) : Plan.Laws ∧ Session.Base ∧ Session.Laws Session.text ∧ Check.Sized ∧ Check.Laws Check.text := by
  obtain ⟨⟨_, _⟩, -⟩ := GlazeLasting.Main.field; obtain ⟨_, -, _, _, -⟩ := GlazeLasting.Main.streamed w
  have := GlazeLasting.Many.claim w; have : Class.Laws := Class.claim; have : Ring.Laws := Ring.claim; have : Matrix.Laws := Matrix.claim
  have W := GlazeSamples.Wide.claim.1 w; have := W.onQ; have := GlazeSamples.Packed.claim.1 w; have : GlazeSamples.Vector.Laws := GlazeSamples.Vector.claim
  have : GlazeSamples.Tags.Laws GlazeSamples.modQ GlazeSamples.onQ GlazeLasting.IsZ := GlazeSamples.Tags.claim.1 _ _ _ _; have : GlazeSamples.Tags.Joins := GlazeSamples.Tags.claim.2.1
  have := GlazeSamples.Inner.claim w; have := GlazeSamples.Inner.Columns.claim w; have := GlazeSamples.Beside.claim w; have : GlazeSamples.Load.Laws := GlazeSamples.Load.claim
  have b := GlazeSamples.Bits.holds
  have s := Session.small w
  exact ⟨Plan.claim w b, s, Session.claim w b, (Check.computes w).1, (Check.computes w).2⟩

end Refine.GlazeLevers
