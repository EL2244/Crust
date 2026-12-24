import Refine.MoulinMajorityFull.Main.Signer
import Refine.MoulinMajorityFull.Proof.ClaimKeysKeeps
import Refine.MoulinMajorityFull.Proof.ClaimWiderTop
/-! # Names and pair keys on the translated Signer

bound_signer_keys widens the verdict of bound_signer, under the same premises and bound. The attacker also wins if two
stored shares of one name have different reports, or if two hosts with stored shares of one name keep different pair
keys for each other. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common

/-- A host holds the same stored shares on worlds that differ only in their processes. -/
theorem holdsShare_same {G : Setup} {P Q : Program G} {g : Tables} {w : World P g} {v : World Q g} (k : Kit G)
    (hs : World.Same w v) (h : Party G) (a : Dig) (r : Saved) : w.HoldsShare k h a r ↔ v.HoldsShare k h a r := by
  unfold World.HoldsShare; rw [hs.disk]
/-- The wider verdict reads alike on such worlds. -/
theorem lostKeys_same {G : Setup} {P Q : Program G} {g : Tables} {w : World P g} {v : World Q g} (k : Kit G) (o : Named G)
    (hs : World.Same w v) : LostKeys k g o w ↔ LostKeys k g o v := by
  unfold LostKeys NamesDiffer PairKeysDiffer
  simp only [holdsShare_same k hs, lost_same k o hs]

/-- The bound at level 0 holds for the verdict with names and pair keys. -/
theorem bound_signer_keys (hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (N : ℕ) : CombinedOnCodeKeys N (fun G => signerProgram (G := G) E) :=
  combinedOnCodeFor_of_keepsCombined
    (fun G k ok tk r M hR => keeps_of_refines (signerProgram_refines hw E hE laws) (fun d s => keyFits hw k tk s)
      (fun g a w v hs h => (lostKeys_same k a hs).1 h)
      (keeps_lostKeys k N (qParts E) r M ok.1 ok (fun y h => (tk.1 y).2 h) hw (partyQParts_sound hw E hE laws) hR))
    (fun G k ok => beside_sourced k ok N)
end Refine.MoulinMajorityFull
