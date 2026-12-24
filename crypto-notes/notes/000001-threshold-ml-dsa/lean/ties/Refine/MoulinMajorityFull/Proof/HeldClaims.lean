import Refine.MoulinMajorityFull.Proof.ClaimDisks
import Refine.MoulinMajorityFull.Proof.ClaimKeys
import Refine.MoulinMajorityFull.Proof.ClaimUnsigned
import Refine.MoulinMajorityFull.Proof.HeldLaws
import Refine.MoulinMajorityFull.Proof.SignerProgram
/-! # The claims on a party's code at heldExt

The class heldExt C has the game's tables, and its reductions mod P are what the translated ring/integer.rs gives. The
premises on the tables and on HeldLaws are gone, and the word size stays. C packs the oracle calls as functions, which
the tables fix. The main translation still calls the model of Held, which follows the crate call by call. All else
that the claims leave out stands as their own headers list it. -/
noncomputable section
namespace Refine.MoulinMajorityFull
open moulin_majority_full.ring (heldExt)

/-- The four bounds on the translated Signer at heldExt, and that the model of Held follows the crate. -/
structure SignerHeld : Prop where
  bound : System.Platform.numBits = 64 → ∀ (C : ∀ g, Calls g) (N : ℕ), CombinedOnCode N (fun G => signerProgram (G := G) (heldExt C))
  keys : System.Platform.numBits = 64 → ∀ (C : ∀ g, Calls g) (N : ℕ), CombinedOnCodeKeys N (fun G => signerProgram (G := G) (heldExt C))
  disks : System.Platform.numBits = 64 → ∀ (C : ∀ g, Calls g) (N : ℕ), CombinedOnCodeDisks N (fun G => signerProgram (G := G) (heldExt C))
  unsigned : System.Platform.numBits = 64 → ∀ (C : ∀ g, Calls g) (N : ℕ),
    CombinedOnCodeFor (fun {G} k {P} g o w => LostUnsigned (G := G) (P := P) k g o w) N (fun G => signerProgram (G := G) (heldExt C))
  follows : ∀ (C : ∀ g, Calls g) g, moulin_majority_full.ring.Follows (heldExt C g)
end Refine.MoulinMajorityFull
