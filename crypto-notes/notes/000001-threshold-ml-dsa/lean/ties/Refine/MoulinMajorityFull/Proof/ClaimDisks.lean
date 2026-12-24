import Refine.MoulinMajorityFull.Proof.ClaimWider
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.StreamHash
/-! # More of the event on disks

At level 0 the event of the combined game holds unless each party stored at most one share, the disks hold exactly the
stored shares, and each file is a true share of its key on its committee. Unwritten (Proof.ClaimCombined) reads one
part of this on code, and Misfiled reads four more. A run writes only stored shares, each under its committee's
hash and at its own index (store in key.rs). It reports only after the disk has confirmed its write (keyed_store in
key.rs, join_on in resharing.rs). Signer::step then writes a mark, which the model's disk does not hold
(Rust.MoulinMajorityFull.Models.Host), so a file here is a file other than a mark.

*Not read.* The key, origin and committee of a stored share beside the task of the run that wrote it, shares that the
game stored and no host reported, and reports whose bytes do not read. A disk is a map from hashes of committees, so
by its form it holds at most one file for each. Main.Disks proves the claim for the translated Signer, and the lists
of Proof.ClaimCombined hold. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games
variable {G : Setup} {P : Program G} {g : Tables}

/-- A file on a host's disk reads as no stored share, or lies under another address than its committee's hash. Or a stored
share is on a committee that the game does not hold, or at an index that is no party of its host. Or a host gave a
report and its disk holds no stored share with that report at the end. -/
def Misfiled (k : Kit G) (w : World P g) : Prop :=
  (∃ h a b, k.host h = h ∧ w.disk h a = some b ∧
    ((∀ nm r, savedIn g nm b ≠ some r) ∨ ∃ nm r, savedIn g nm b = some r ∧ List.ofFn a ≠ hashOf g r.committee)) ∨
  (∃ h a r, w.HoldsShare k h a r ∧ ∀ x ∈ w.committees, x.2 = r.committee → ¬ ∃ j ∈ G.members x.1, k.host j = h ∧ r.party = G.point j) ∨
  ∃ e ∈ w.log, ∃ rb rep, e.shown = .report rb ∧ reportIn rb = some rep ∧ ¬ ∃ a r, w.HoldsShare k e.host a r ∧ r.report g = rep
/-- Lost or Misfiled holds. -/
def LostDisks (k : Kit G) (g : Tables) (o : Named G) (w : World P g) : Prop := Lost k g o w ∨ Misfiled k w
/-- The claim at level 0 for the verdict LostDisks. -/
abbrev CombinedOnCodeDisks : ℕ → ((G : Setup) → Program G) → Prop := CombinedOnCodeFor fun {G} k {P} g o w => LostDisks (G := G) (P := P) k g o w

end Refine.MoulinMajorityFull
