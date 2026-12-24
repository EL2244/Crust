import Graupel.Keygen.Joins.Proof.Moving.Top
import Graupel.Keygen.Joins.Proof.OneKey.Back
import Graupel.Keygen.Joins.Proof.OneKey.Top
import Graupel.Keygen.Joins.Proof.OneKeyCounts.All
import Graupel.Keygen.Joins.Proof.Sides.Top
/-! # One ML-KEM key for key generation and the later game: the theorems -/
namespace Graupel.Keygen.Joins.OneKey.Main
theorem carries : Links.Joins.OneKey.Carries := Links.Joins.OneKey.carries_of Links.Joins.OneKey.back_le
theorem beside : Reshare.Joins.Sides.Unforgeable := Reshare.Joins.Sides.unforgeable
theorem same_step : Reshare.Joins.Moving.Same := Reshare.Joins.Moving.same
theorem resharing_staged : Reshare.Joins.Moving.Staged := Reshare.Joins.Moving.staged
theorem resharing : Reshare.Joins.Moving.Unforgeable := Reshare.Joins.Moving.unforgeable carries
theorem solvers : Links.Joins.OneKey.Named ∧ Links.Joins.OneKey.Solvers ∧ Links.Joins.OneKey.Returns ∧ Reshare.Joins.Sides.Counted ∧
    Reshare.Joins.Moving.Light := ⟨Links.Joins.OneKey.Tally.named_counts, Links.Joins.OneKey.Tally.solvers, Links.Joins.OneKey.Tally.returns,
  Reshare.Joins.Sides.Tally.asked, Reshare.Joins.Moving.Tally.light⟩
theorem priced : Links.Joins.OneKey.Priced := Links.Joins.OneKey.Tally.priced
end Graupel.Keygen.Joins.OneKey.Main
