import Refine.MoulinMajorityFull.Proof.ClaimWider
/-! # Names and pair keys, read on the disks

At level 0 the event of the combined game also holds if the names of stored shares do not match their numbers in the
steps (MoulinMajority.ByteMove.Matches), or if two honest holders of one name keep unequal pair keys
(MoulinMajority.ByteMove.Unequal). This module reads both on the hosts' disks. NamesDiffer reads only that one name has one
report. It does not read one key or one number under two names, or the match of the wire's list with the shares that
the steps stored. PairKeysDiffer asks for no common committee, as in the game. Main.Keys proves the claim for the
translated Signer, and the lists of Proof.ClaimCombined hold. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games
variable {G : Setup} {P : Program G} {g : Tables}

/-- Hosts hold two stored shares of one name whose reports differ, in the committee, the key or the origin. -/
def NamesDiffer (k : Kit G) (w : World P g) : Prop := ∃ h a r h' a' r', w.HoldsShare k h a r ∧ w.HoldsShare k h' a' r' ∧ r.called = r'.called ∧
  r.report g ≠ r'.report g
/-- Two hosts hold stored shares of one name whose pair keys for each other differ. -/
def PairKeysDiffer (k : Kit G) (w : World P g) : Prop := ∃ h a r h' a' r', w.HoldsShare k h a r ∧ w.HoldsShare k h' a' r' ∧ r.called = r'.called ∧
  h ≠ h' ∧ r.pair r'.party ≠ r'.pair r.party
/-- Lost, NamesDiffer or PairKeysDiffer holds. -/
def LostKeys (k : Kit G) (g : Tables) (o : Named G) (w : World P g) : Prop := Lost k g o w ∨ NamesDiffer k w ∨ PairKeysDiffer k w
/-- The claim at level 0 for the verdict LostKeys. -/
abbrev CombinedOnCodeKeys : ℕ → ((G : Setup) → Program G) → Prop :=
  CombinedOnCodeFor fun {G} k {P} g o w => LostKeys (G := G) (P := P) k g o w
end Refine.MoulinMajorityFull
