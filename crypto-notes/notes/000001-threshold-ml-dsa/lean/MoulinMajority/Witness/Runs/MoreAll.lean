import MoulinMajority.Witness.Runs.MoreDealt
import MoulinMajority.Witness.Runs.MoreHandAll
import MoulinMajority.Witness.Runs.MoreJudgeAll
import MoulinMajority.Witness.Runs.MoreSigAll
namespace MoulinMajority.Witness.More

theorem all : All := ⟨whole_key, verifies, whole_hand, key_wins, key_beside, dealt_to, judged⟩
end MoulinMajority.Witness.More
