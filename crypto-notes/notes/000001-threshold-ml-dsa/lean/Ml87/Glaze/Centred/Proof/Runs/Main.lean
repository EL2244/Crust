import Ml87.Glaze.Centred.Proof.Runs.Controls
import Ml87.Glaze.Centred.Game.Proof.Honest.Shares
-- A copy of `Glaze.Centred.Proof.Runs.Main` at the constants of ML-DSA-87.
/-! # Honest key generation and its controls: the theorems -/
namespace Glaze.Game.Generated

example : Completes := completes
example : NeedsOwnPlace := needsOwnPlace
example : NeedsBinding := needsBinding
example : NeedsSignatures := needsSignatures
theorem sharesAdd : SharesAdd := fun _ row d _ => sum_share row d
theorem imagesFit : ImagesFit := fun _ row => Keys.atZero_held (Keys.sizes row)

end Glaze.Game.Generated
