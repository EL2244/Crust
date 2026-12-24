import ExactSeeds.Robust.Proof.Join.Final
/-! # The claims on the robust signer with batches in rounds -/
namespace ExactSeeds.Robust.Join

theorem described : Described := Proof.described
theorem unfolds : Unfolds := Proof.unfolds
theorem reduces : Reduces := Proof.reduces
theorem quiet_reduces : QuietReduces := Proof.quietReduces
theorem counted : Counted := Proof.counted
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem as_written : AsWritten := Proof.asWritten
theorem at_design : AtDesign := Proof.atDesign
theorem sizes : Size := Proof.size
theorem approved : Approved := Proof.approved
theorem given_signed : GivenSigned := Proof.givenSigned
end ExactSeeds.Robust.Join
