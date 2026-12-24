import Refine.MoulinMajorityFull.Main.Disks
import Refine.MoulinMajorityFull.Main.Keys
import Refine.MoulinMajorityFull.Main.Unsigned
import Refine.MoulinMajorityFull.Proof.HeldClaims
/-! # The claims on a party's code, with no premise on the reductions mod P

The four bounds on the translated Signer hold at the class heldExt, whose tables are the game's and whose reductions
mod P are the values that the translated ring/integer.rs returns (Proof.HeldLaws). The other premises of Main.Signer
stay. These bounds are cases of the claims with the premise, and the new fact is Follows. The program still calls the
hand-written model of Held. Follows says that each call of this model that returns gives what the translated call
gives, and no theorem puts that code in the place of the model. Proof.HeldClaims states the claims. -/
noncomputable section
namespace Refine.MoulinMajorityFull
open moulin_majority_full.ring (heldExt heldExt_tables heldExt_laws)

/-- bound_signer at heldExt. -/
theorem bound_signer_held (hw : System.Platform.numBits = 64) (C : ∀ g, Calls g) (N : ℕ) :
    CombinedOnCode N (fun G => signerProgram (G := G) (heldExt C)) :=
  bound_signer hw _ (heldExt_tables C) (heldExt_laws C) N

/-- bound_signer_keys at heldExt. -/
theorem bound_signer_keys_held (hw : System.Platform.numBits = 64) (C : ∀ g, Calls g) (N : ℕ) :
    CombinedOnCodeKeys N (fun G => signerProgram (G := G) (heldExt C)) :=
  bound_signer_keys hw _ (heldExt_tables C) (heldExt_laws C) N

/-- bound_signer_disks at heldExt. -/
theorem bound_signer_disks_held (hw : System.Platform.numBits = 64) (C : ∀ g, Calls g) (N : ℕ) :
    CombinedOnCodeDisks N (fun G => signerProgram (G := G) (heldExt C)) :=
  bound_signer_disks hw _ (heldExt_tables C) (heldExt_laws C) N

/-- bound_signer_unsigned at heldExt. -/
theorem bound_signer_unsigned_held (hw : System.Platform.numBits = 64) (C : ∀ g, Calls g) (N : ℕ) :
    CombinedOnCodeFor (fun {G} k {P} g o w => LostUnsigned (G := G) (P := P) k g o w) N (fun G => signerProgram (G := G) (heldExt C)) :=
  bound_signer_unsigned hw _ (heldExt_tables C) (heldExt_laws C) N

/-- These four bounds, and that the model of Held follows ring/integer.rs call by call. -/
theorem signer_held : SignerHeld :=
  ⟨bound_signer_held, bound_signer_keys_held, bound_signer_disks_held, bound_signer_unsigned_held, moulin_majority_full.ring.heldExt_follows⟩
end Refine.MoulinMajorityFull
