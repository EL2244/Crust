import MoulinHelped.Proof.Fast.BoxAll
import MoulinHelped.Proof.Fast.BoxPads
import MoulinHelped.Proof.Fast.GapCalmAll
import MoulinHelped.Proof.Fast.GapCalmEnter
import MoulinHelped.Proof.Fast.GapFirst
import MoulinHelped.Proof.Fast.GapRuleAll
import MoulinHelped.Proof.Fast.GapSend
import MoulinHelped.Proof.Fast.GapTop
namespace MoulinHelped.Gap

theorem briefs_given (parts : Parts) (fronts : Fronts) (firsts : Firsts) (enters : Enters) (truth : Truth) (kept : Kept') : Briefs :=
  briefs_of (factor_of parts) (rules_of fronts firsts kept)
    (moves_of parts fronts firsts kept (calm_of truth) (entering_of enters) sending firstly) Brief.pads Brief.veils
end MoulinHelped.Gap
