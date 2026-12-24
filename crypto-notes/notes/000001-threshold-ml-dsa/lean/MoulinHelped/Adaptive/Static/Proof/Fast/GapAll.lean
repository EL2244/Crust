-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapAll`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxAll
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxPads
import MoulinHelped.Adaptive.Static.Proof.Fast.GapCalmAll
import MoulinHelped.Adaptive.Static.Proof.Fast.GapCalmEnter
import MoulinHelped.Adaptive.Static.Proof.Fast.GapFirst
import MoulinHelped.Adaptive.Static.Proof.Fast.GapRuleAll
import MoulinHelped.Adaptive.Static.Proof.Fast.GapSend
import MoulinHelped.Adaptive.Static.Proof.Fast.GapTop
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap

theorem briefs_given (parts : Parts) (fronts : Fronts) (firsts : Firsts) (enters : Enters) (truth : Truth) (kept : Kept') : Briefs :=
  briefs_of (factor_of parts) (rules_of fronts firsts kept)
    (moves_of parts fronts firsts kept (calm_of truth) (entering_of enters) sending firstly) Brief.pads Brief.veils
end MoulinHelped.Adaptive.Gap
