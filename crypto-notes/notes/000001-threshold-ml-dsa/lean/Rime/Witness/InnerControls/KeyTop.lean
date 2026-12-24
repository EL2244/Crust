import Rime.Witness.InnerControls.KeyEarly
import Rime.Witness.InnerControls.KeyFourth
import Rime.Witness.InnerControls.KeyName
noncomputable section
namespace Rime.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
theorem holds_all {z : Tri} (hy : z.y.Fit) (T : Signer z.y.G) (hT : ∀ msg x, ¬ T.Released [] msg x) (r : Rule)
    (h : r = .ids → z.pairs = true) : Holds T r := by
  have hs := fun x => (T.law x).support_nonempty.some_mem
  cases r
  exacts [holds_own hs hy, holds_round hs hy, holds_coins hs hy, holds_deals hs hy, holds_tag hs hy, holds_di hs hy,
    holds_images hs hy, holds_ids hs hy (h rfl), holds_certs hs hy, holds_mac hs hy, holds_bare hs hy, holds_again hs hy, holds_away hs hT,
    holds_keys hs hT]
end Rime.Control
