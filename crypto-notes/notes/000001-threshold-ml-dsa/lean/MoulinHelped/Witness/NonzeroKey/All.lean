import MoulinHelped.Witness.NonzeroKey.Batch
import MoulinHelped.Witness.NonzeroKey.KeyGeneration
import MoulinHelped.Witness.NonzeroKey.Run
import MoulinHelped.Witness.NonzeroKey.Verify
namespace MoulinHelped.Witness.Keyed
theorem _root_.MoulinHelped.Correct.nonzeroKey : Correct.NonzeroKey := signs_of key_made batch_made key_facts verifies
end MoulinHelped.Witness.Keyed
