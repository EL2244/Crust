import Refine.MoulinMajorityFull.Main.Held
import Refine.MoulinMajorityFull.Stock.Proof.Size
import Refine.MoulinMajorityFull.Stock.Proof.Streams
import Refine.MoulinMajorityFull.Stock.Statement.Claim
/-! # The translated Signer of majority Moulin against forgery by the verifier of FIPS 204

Statement.Verdict and Statement.Plain state the bounds, their terms and their limits. Statement.Claim gathers them on the
translated code. The witnesses are in the folders Witness and Controls, and the folder Circuits reads the bounds at named
circuits. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open moulin_majority_full.ring (heldExt heldExt_tables heldExt_laws)

/-- The bound on a forgery that Verify of FIPS 204 accepts on bytes. -/
theorem bound_signer (hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (N : ℕ) : OnCode N fun G => signerProgram (G := G) E :=
  onCode hw E hE laws N
/-- The same bound when the streams of SHAKE128 under ExpandA are uniform and the attacker reads them. -/
theorem bound_signer_streams (hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (N : ℕ) : OnStreams N fun G => signerProgram (G := G) E :=
  onStreams_holds hw E hE laws N
/-- The tables of that claim hold the drawn streams and their matrices. -/
theorem streams_read : StreamsRead := streamsRead
/-- How the standard's verifier stands to the game's. -/
theorem verifiers_agree : Agree := ⟨key_bytes, accepts_iff, fun _ _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ => Iff.rfl,
  fun _ k _ _ w r m => not_consented k w r m⟩
/-- The plain form, with no premise on the reductions mod P (Main.Held says in what sense). -/
theorem forgery_bound (hw : System.Platform.numBits = 64) (C : ∀ g, Calls g) (N : ℕ) :
    Plain N fun G => signerProgram (G := G) (heldExt C) := plain_of (onCode hw _ (heldExt_tables C) (heldExt_laws C) N)
/-- Values of the bounds. -/
theorem bound_sizes : Sizes := sizes
/-- All of these, as one claim on the translated code. -/
theorem claims : Claim :=
  have h (hw E hE laws N) : OnTranslated E N := ⟨onCode hw E hE laws N, onStreams_holds hw E hE laws N, plain_of (onCode hw E hE laws N)⟩
  ⟨fun hw => ⟨h hw, fun C N => h hw _ (heldExt_tables C) (heldExt_laws C) N⟩, streams_read, verifiers_agree, bound_sizes⟩
end Refine.MoulinMajorityFull.Stock
