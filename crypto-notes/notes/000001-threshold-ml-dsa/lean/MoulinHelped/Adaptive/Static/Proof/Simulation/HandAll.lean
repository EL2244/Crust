-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.HandAll`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagDraw
import MoulinHelped.Adaptive.Static.Proof.Fast.TagEnter
import MoulinHelped.Adaptive.Static.Proof.Fast.TagJoin
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLast
import MoulinHelped.Adaptive.Static.Proof.Fast.TagNoted
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPass
import MoulinHelped.Adaptive.Static.Proof.Fast.TagTop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
variable (parts : Parts) (fronts : Fronts) (firsts : Firsts) (enters : Enters) (truth : Truth) (kept : Kept')
include parts fronts firsts enters truth kept
theorem Tags.retags : Tags.Retags := Tags.retags_of Tags.stays
  (Tags.laters_of Tags.stays Tags.turns (Tags.blinds_of enters) (Tags.draws_of enters) Tags.bumps truth kept)
  (Tags.entries_of Tags.stays (Tags.blinds_of enters) enters kept) (Tags.passes firsts kept) parts fronts firsts kept
theorem tagsHop_of : Tags :=
  Tags.tags_of (Tags.retags parts fronts firsts enters truth kept) (Tags.lasts_of enters)
theorem handsSplit_of : HandsSplit :=
  Tags.handsSplit_of (Tags.retags parts fronts firsts enters truth kept) (Tags.lasts_of enters)
end MoulinHelped.Adaptive
