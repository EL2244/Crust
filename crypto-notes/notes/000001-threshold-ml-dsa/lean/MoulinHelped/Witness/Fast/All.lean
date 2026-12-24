import MoulinHelped.Witness.Fast.Complete
import MoulinHelped.Witness.Fast.DuoShort
import MoulinHelped.Witness.Fast.HandTags
import MoulinHelped.Witness.Fast.KeyTags
import MoulinHelped.Witness.Fast.Reach
noncomputable section
namespace MoulinHelped.Fast.Witness

theorem all : All := ⟨ready, short_signs false, short_signs true, key_tags, hand_tags, complete, reaches⟩
end MoulinHelped.Fast.Witness
