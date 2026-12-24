import Refine.MoulinMajorityFull.Proof.HeldClaims
import Refine.MoulinMajorityFull.Stock.Statement.Plain
/-! # The claim on the translated code

This file names the program of the bounds and gathers them in one claim. signerProgram E (Proof.SignerProgram) runs the
translated signer::Signer at the class E of outside functions (MoulinMajority.Rust.Ext).

*Premises.* Words have 64 bits. E has the game's tables, and its reductions mod P meet HeldLaws. The class heldExt meets
both, and Main.Held says in what sense. The other premises stand in OnCode, OnStreams and PlainFor, and the headers of
Statement.Verdict and Main.Signer list them.

*Trusted.* The translation stops at functions that Rust.MoulinMajorityFull.Models defines by hand, and Rust.Std models Rust's
library. A panic, or a call that does not return, is one of the translated code over these models. The Signer rests on:
- Line, Chain and ChainNew, for the executor of a run, which the model replays from its start at each step;
- Host, for the random source, the disk and ML-KEM;
- Hash and HashTypes, which Main.Base holds against the translated Keccak code;
- Ring, for the lazy integers, which Main.Held holds against the translated code;
- Guard, Secret and Types, for guards, secret vectors and the class of outside functions.

The bodies of Host, Line and Chain lie in Proof.AbsLine. The tables that the hashes read lie in Proof.AbsTables, HashTables,
StreamXof and FipsShake.

Two of them lack a panic of Rust. A step after the end of a run panics in Rust and returns in Chain, and by reading no
caller makes one. Allocation succeeds. A source that panics
and a poisoned lock have no model in Host. The translators and the crate's translate/prepare.py are trusted too,
and the wiping list Tidy is read as Vec.
Signer::new and Signer::withdraw are not translated, and the program makes their inner calls. -/
namespace Refine.MoulinMajorityFull.Stock
open MoulinMajority moulin_majority_full.ring

/-- The bound on bytes, the bound on uniform streams and the plain bound, for the translated Signer at the class E. -/
def OnTranslated (E : Tables → Rust.Ext) (N : ℕ) : Prop := let P (G : Setup) := signerProgram (G := G) E
  OnCode N P ∧ OnStreams N P ∧ Plain N P
/-- With 64-bit words the three bounds hold at each class with the game's tables and lawful reductions mod P, and at heldExt.
Beside them stand the tables of uniform streams, the agreement of the two verifiers and the sizes of the bounds. -/
def Claim : Prop := (System.Platform.numBits = 64 →
    (∀ E, (∀ g, (E g).toTables = g) → (∀ g, HeldLaws (E g)) → ∀ N, OnTranslated E N) ∧
    ∀ (C : ∀ g, Calls g) N, OnTranslated (heldExt C) N) ∧ StreamsRead ∧ Agree ∧ Sizes
end Refine.MoulinMajorityFull.Stock
