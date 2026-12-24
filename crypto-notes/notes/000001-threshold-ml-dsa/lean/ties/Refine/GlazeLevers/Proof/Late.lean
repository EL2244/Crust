import Refine.GlazeLevers.Proof.Late.Prove
import Refine.GlazeLevers.Proof.Late.Weigh
import Refine.GlazeLevers.Proof.Late.Answer
/-! # The late steps compute their texts -/
namespace Refine.GlazeLevers.Sign
open _root_.Refine.GlazeLevers.Late

theorem Late.claim : Late.Claim := fun w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  { prove := fun m u E h a b c => prove_runs w E h a b c m u, weigh := fun m h a b c => weigh_runs w h a b c m
    test := fun b m E h _ y z i q t => test_runs w E h y t z i b q m }

end Refine.GlazeLevers.Sign
