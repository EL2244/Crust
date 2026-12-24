import Graupel.Keygen.Joins.Main
import Graupel.Keygen.Joins.Proof.Staged.Signing
import Graupel.Keygen.Joins.Proof.Turns.Top
import Graupel.Keygen.Joins.Proof.Flat.Top
import Graupel.Keygen.Joins.Proof.Resharing.Top
import Graupel.Keygen.Joins.Proof.Solvers.All
/-! # The forms of Graupel after the protocol of key generation: the theorems -/
namespace Graupel.Keygen.Joins.Forms.Main
theorem signing_staged : Signing.Staged := Signing.staged
theorem unforgeable : Signing.Unforgeable := Signing.unforgeable Joins.Main.carries
theorem lists : Signing.Lists := Signing.lists Joins.Main.carries
theorem form_zero_staged : Crews.Staged := Crews.staged
theorem form_zero : Crews.Unforgeable := Crews.unforgeable Joins.Main.carries
theorem tokens_staged : Tokens.Staged := Tokens.staged
theorem tokens : Tokens.Unforgeable := Tokens.unforgeable Joins.Main.carries
theorem flat_staged : Flat.Tamper.Joins.Staged := Flat.Tamper.Joins.staged_step
theorem flat : Flat.Tamper.Joins.Unforgeable := Flat.Tamper.Joins.unforgeable_of Joins.Main.carries
theorem resharing_staged : Reshare.Joins.Staged := Reshare.Joins.staged_step
theorem resharing : Reshare.Joins.Unforgeable := Reshare.Joins.unforgeable_of Joins.Main.carries
theorem resharing_hashes : Reshare.Joins.Hashes := Reshare.Joins.hashes
theorem clash_calls : Reshare.Joins.ClashCalls := Reshare.Joins.clashCalls
theorem solvers : Links.Joins.Solvers ∧ Links.Joins.Own.Solvers ∧ Later.Counts :=
  ⟨Links.Joins.solvers, Links.Joins.Own.solvers, Later.counts⟩
theorem priced : Links.Joins.Own.Priced := Links.Joins.Own.priced
theorem light : Light ∧ FlatLight ∧ MovingLight := ⟨Joins.light, flatLight, movingLight⟩
theorem keeps : Signing.Keeps ∧ Crews.Keeps ∧ Tokens.Keeps ∧ FlatKeeps ∧ MovingKeeps := ⟨Signing.keeps_of Joins.Main.counts signing_staged,
  Crews.keeps_of Joins.Main.counts form_zero_staged, Tokens.keeps_of Joins.Main.counts tokens_staged,
  flatKeeps_of Joins.Main.counts flat_staged, movingKeeps_of Joins.Main.counts resharing_staged⟩
end Graupel.Keygen.Joins.Forms.Main
