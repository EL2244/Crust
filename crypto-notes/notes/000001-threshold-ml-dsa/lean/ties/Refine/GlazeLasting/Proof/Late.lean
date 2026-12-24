import Refine.GlazeLasting.Proof.Late.Prove
import Refine.GlazeLasting.Proof.Late.Tossed
import Refine.GlazeLasting.Proof.Late.Respond
/-! # The late steps compute their texts -/
namespace Refine.GlazeLasting.Sign
open _root_.Refine.GlazeLasting.Late

theorem Late.claim : Late.Claim := fun w _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  { prove := fun m u E h => prove_runs w E h m u, fix := fun m u E h t => fix_runs w E h t m u, call := fun m h => call_runs w h m
    weigh := fun m h a b c => weigh_runs w h a b c m, «open» := fun m h a b c => open_runs w h a b c m
    test := fun b m h x y z q t => test_runs w h x y z b q t m, respond := fun b x E h q r t => respond_runs w E h b q r t x }

end Refine.GlazeLasting.Sign
