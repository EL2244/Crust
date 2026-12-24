import Refine.MoulinMajorityFull.Main.Disks
import Refine.MoulinMajorityFull.Main.Keys
import Refine.MoulinMajorityFull.Witness.Top.Control
import Refine.MoulinMajorityFull.Witness.Top.Packed
import Refine.MoulinMajorityFull.Witness.Top.StartKeeps
/-! # The claims on a party's code, with their witnesses

The fields are separate claims. A message is a move of the attacker that calls no oracle.
- bound, keys, disks: the bounds of Main.Signer, Main.Keys and Main.Disks. The bound on forgeries of unsigned messages
is bound_signer_unsigned in Main.Unsigned, and is not a field here.
- stops: the stops cost at most 2^-93 at 2^180 quantum calls in depth 2^32 with 2^180 classical calls, and 2^-145 at
2^128 calls of each kind. Against classical programs of 2^180 and 2^128 calls they cost at most 2^-128 and 2^-157.
These values need the game's caps, Reach, and a chance of at most 2^-200 that two host keys collide. No theorem
shows this last premise for ML-KEM, whose key depends on 32 bytes of the seed.
- premises: the premises but the word size hold together at 2^52 - 1 messages, on three parties, with a stand-in for
ML-KEM-1024 that has its lengths and no security. The bound on colliding host keys is not among them.
- control: on that setup some program loses with a chance above 0. The statement names no program and counts a call
that does not return as a loss, so it does not show alone that a verdict can hold. controlGranted in
Witness.Top.ControlGranted names a small program written by hand, which stores a share at its first call with no
approval, and shows Granted for it in a play where each call returns.
- start: on that setup, for 64-bit words and a cap of at least 2 calls on a process, the start of a key generation on
the translated Signer shows a handle with a chance above 0.
- packed: for 64-bit words, at one state written by hand, which no play is shown to reach, a helper's start of a
packed batch passes, and code and game show the same handle and first message.

No witness plays past the first message of a run, and none approves or starts a resharing. No witness bounds the
solvers' advantages Y or Z, so none shows a bound below 1. -/
open Refine.MoulinMajorityFull.TopWitness
open MoulinMajority moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull

/-- The claims on a party's code and their witnesses. -/
structure SignerClaims : Prop where
  bound : ∀ (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext), (∀ g, (E g).toTables = g) →
    (∀ g, ring.HeldLaws (E g)) → ∀ N : ℕ, CombinedOnCode N (fun G => signerProgram (G := G) E)
  keys : ∀ (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext), (∀ g, (E g).toTables = g) →
    (∀ g, ring.HeldLaws (E g)) → ∀ N : ℕ, CombinedOnCodeKeys N (fun G => signerProgram (G := G) E)
  disks : ∀ (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext), (∀ g, (E g).toTables = g) →
    (∀ g, ring.HeldLaws (E g)) → ∀ N : ℕ, CombinedOnCodeDisks N (fun G => signerProgram (G := G) E)
  stops : StopValues
  premises : TopMet
  control : Control
  start : System.Platform.numBits = 64 → ∀ N : ℕ, 2 ≤ N → ∀ r : Rest, 0 < startChance N r
  packed : System.Platform.numBits = 64 → PackedAdmits

/-- All of them hold. -/
theorem signer_claims : SignerClaims :=
  ⟨bound_signer, bound_signer_keys, bound_signer_disks, stopValues, topMet, TopWitness.control,
    fun hw N hN r => start_shows' hw N hN r, packed_admits⟩
end Refine.MoulinMajorityFull
