import MoulinMajority.Witness.NonzeroKey.Batch
import MoulinMajority.Witness.NonzeroKey.KeyGeneration
import MoulinMajority.Witness.NonzeroKey.Run
import MoulinMajority.Witness.NonzeroKey.Verify
namespace MoulinMajority.Witness.Keyed
theorem _root_.MoulinMajority.Correct.nonzeroKey : Correct.NonzeroKey := signs_of key_made batch_made key_facts verifies
end MoulinMajority.Witness.Keyed
