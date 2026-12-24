import Refine.MoulinMajorityFull.Main.Signer
import Refine.MoulinMajorityFull.Proof.ClaimUnsignedKeeps
import Refine.MoulinMajorityFull.Proof.ClaimWiderTop
/-! # Forgeries on unsigned messages, on the translated Signer

bound_signer_unsigned widens the verdict of bound_signer, under the same premises and bound. A forgery also wins if,
for each run on a stored share of that key, some honest signer has started no signing session on the message with
these signers. So a message counts as signed once each honest signer has sent its first message on it, in one session
or in several. This is narrower than the game's event (Proof.ClaimUnsigned). In a packed batch the signers are the
parties that keep the output. Sessions under another key on the same parties do not count. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common

/-- The wider verdict reads alike on worlds that differ only in their processes. -/
theorem lostUnsigned_same {G : Setup} {P Q : Program G} {g : Tables} {w : World P g} {v : World Q g} (k : Kit G) (o : Named G)
    (hs : World.Same w v) : LostUnsigned k g o w ↔ LostUnsigned k g o v := by
  unfold LostUnsigned
  rw [lost_same k o hs]
  rcases o with o | c | x
  · simp only [unsigned_same k o hs]
  · simp
  · simp

/-- The bound at level 0 holds for the verdict with forgeries on unsigned messages. -/
theorem bound_signer_unsigned (hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (N : ℕ) :
    CombinedOnCodeFor (fun {G} k {P} g o w => LostUnsigned (G := G) (P := P) k g o w) N (fun G => signerProgram (G := G) E) :=
  combinedOnCodeFor_of_keepsCombined
    (fun G k ok tk r M hR => keeps_of_refines (signerProgram_refines hw E hE laws) (fun d s => keyFits hw k tk s)
      (fun g a w v hs h => (lostUnsigned_same k a hs).1 h)
      (keeps_lostUnsigned k N (qParts E) r M ok.1 ok (fun y h => (tk.1 y).2 h) hw (partyQParts_sound hw E hE laws) hR))
    (fun G k ok => beside_sourced k ok N)
end Refine.MoulinMajorityFull
