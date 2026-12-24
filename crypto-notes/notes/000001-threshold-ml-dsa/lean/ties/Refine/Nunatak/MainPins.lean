import Refine.Nunatak.Proof.Apart
import Refine.Nunatak.Witness.JoinedSignedPlay
import Refine.Nunatak.Witness.Range
/-! # The tops that pin the hashes, the second stage of the game with signed replies, and the range of the bounds -/
namespace Refine.Nunatak

theorem hashesSponged : Sponged := sponged bodies
theorem hashesApart : Apart := apart
theorem signedHosts : Joined.Signed.Witness.Hosts := Joined.Signed.Witness.hosts
theorem signedAnswers : Joined.Signed.Witness.Answers := Joined.Signed.Witness.answers
theorem signedBudgets : Joined.Signed.Witness.Budgets := Joined.Signed.Witness.budgets
theorem pairedLateRange : Keygen.Collision.Range := Keygen.Collision.range
theorem signedSpared : Joined.Signed.Witness.Spared := Joined.Signed.Witness.spared
theorem signedLosesUpTo : Joined.Signed.Witness.LosesUpTo := Joined.Signed.Witness.losesUpTo

end Refine.Nunatak
