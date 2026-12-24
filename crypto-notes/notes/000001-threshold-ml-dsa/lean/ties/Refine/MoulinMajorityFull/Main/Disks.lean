import Refine.MoulinMajorityFull.Main.Signer
import Refine.MoulinMajorityFull.Proof.ClaimDisksTie
import Refine.MoulinMajorityFull.Proof.ClaimWiderTop
/-! # Disks on the translated Signer

bound_signer_disks widens the verdict of bound_signer, under the same premises and bound. The attacker also wins if a
file other than a mark reads as no stored share, or if a stored share lies under another address than its committee's hash, on a
committee that the game does not hold, or at a party of another host. It also wins if a host gave a report and its
disk holds no stored share with that report. -/
open MoulinMajority moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common

/-- The event on disks reads alike on worlds that differ only in their processes. -/
theorem misfiled_same {G : Setup} {P Q : Program G} {g : Tables} {w : World P g} {v : World Q g} (k : Kit G)
    (hs : World.Same w v) : Misfiled k w ↔ Misfiled k v := by
  unfold Misfiled World.HoldsShare
  rw [hs.disk, hs.committees, hs.log]
/-- So does the wider verdict. -/
theorem lostDisks_same {G : Setup} {P Q : Program G} {g : Tables} {w : World P g} {v : World Q g} (k : Kit G) (o : Named G)
    (hs : World.Same w v) : LostDisks k g o w ↔ LostDisks k g o v := by
  unfold LostDisks; rw [lost_same k o hs, misfiled_same k hs]

/-- The translated Signer keeps step with the game beside it, for the wider verdict. -/
theorem keeps_signer_disks (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, ring.HeldLaws (E g)) {G : Setup} (k : Kit G) (ok : k.Ok) (tk : k.Takes) (N : ℕ) (r : Rest) (M : ℕ)
    (hR : Reach k M) :
    Keeps k N (signerProgram (G := G) E) r M (besideFedCombined k (relayPlain k N finEnd) outEnd) (fun g o w => LostDisks k g o w) :=
  keeps_of_refines (signerProgram_refines hw E hE laws) (fun d s => keyFits hw k tk s)
    (fun g a w v hs h => (lostDisks_same k a hs).1 h)
    (keepsF_Q k N (qParts E) r M ok.1 ok (fun y h => (tk.1 y).2 h) hw (partyQParts_sound hw E hE laws) hR)

/-- The bound at level 0 holds for the verdict with disks. -/
theorem bound_signer_disks (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, ring.HeldLaws (E g)) (N : ℕ) : CombinedOnCodeDisks N (fun G => signerProgram (G := G) E) :=
  combinedOnCodeFor_of_keepsCombined (fun G k ok tk r M hR => keeps_signer_disks hw E hE laws k ok tk N r M hR)
    (fun G k ok => beside_sourced k ok N)
end Refine.MoulinMajorityFull
