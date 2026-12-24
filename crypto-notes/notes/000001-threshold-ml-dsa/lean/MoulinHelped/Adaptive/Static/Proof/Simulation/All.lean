-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.All`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapAll
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefAll
import MoulinHelped.Adaptive.Static.Proof.Fast.UpCutJoin
import MoulinHelped.Adaptive.Static.Proof.Fast.UpTagAll
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstBatchAll
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstHand
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstMake
import MoulinHelped.Adaptive.Static.Proof.Simulation.HandAll
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkTop
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkWins
import MoulinHelped.Adaptive.Static.Proof.Simulation.WellAll
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive

theorem fronts_holds : Fronts := fronts_of keeps planned
theorem firsts_holds : Firsts := firsts_of passed planned
theorem enters_holds : Enters := enters_of passed planned
theorem kept_holds : Kept' := kept_of keeps planned firsts_holds enters_holds
theorem links_given (tags : SaysTags) (stores : Stores) (bumps : Bumps) (shorts : ShortLinks) : Links :=
  links_of parts fronts_holds firsts_holds enters_holds truth kept_holds (says_of tags) stores befores shorts bumps firstMake firstBatch
    firstHand wins
theorem saysTags_holds : SaysTags := UpTag.says_tags enters_holds
theorem stores_holds : Stores := UpTag.stores_tags enters_holds
theorem bumps_holds : Bumps := UpTag.bumps_of enters_holds
theorem shortLinks_holds : ShortLinks := UpBrief.shortLinks_of kept_holds
theorem links_holds : Links := links_given saysTags_holds stores_holds bumps_holds shortLinks_holds
theorem upper_given (briefs : Briefs) (tags : Tags) (hands : HandsSplit) : Simulation := upper_of_parts briefs tags hands links_holds
theorem briefs_holds : Briefs := Gap.briefs_given parts fronts_holds firsts_holds enters_holds truth kept_holds
theorem tagsHop_holds : Tags := tagsHop_of parts fronts_holds firsts_holds enters_holds truth kept_holds
theorem handsSplit_holds : HandsSplit := handsSplit_of parts fronts_holds firsts_holds enters_holds truth kept_holds
theorem upper_holds : Simulation := upper_given briefs_holds tagsHop_holds handsSplit_holds
end MoulinHelped.Adaptive
