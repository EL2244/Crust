import Refine.Nunatak.Statement.JoinedLink
import Refine.Nunatak.Statement.Bodies
import Nunatak.Whole.Bytes.Kmac.Statement
/-!
# The bounds from key generation on, with the PRF terms at KMAC

Statement.JoinedLink bounds a forger on the code with four PRF terms in each run for joint K kg, which is no PRF as one record.
Here the streams under shared secrets and pair keys are those of KMACXOF256 under the crate's labels. The records that the crate
reads are then the design's, and each of these terms is at most the larger advantage of two written solvers against KMAC as a
PRF under many keys, plus d / 2^307 for samplers that run past the bytes read, for d deliveries
(Nunatak.Whole.Bytes.Kmac). A solver asks for 2,040,992 bytes at a name of key generation, and for 2,154,704,256 bytes
(2^31) at the name of a batch or of its pad. An ask that reads seeds makes at most 138 such queries under the honest pair's key,
or 2^38.1 bytes. The model counts these reads for oneRun (RunReads of Nunatak.Whole.Bytes.Kmac, with Counted of
Statement.Joined), and ForgedReads counts them for forgedRun. A call of a batch counts as three asks that read seeds
(Whole.budget), and the hand-over reads two records. Under the cap of 2^20 calls this gives under 2^28.7 reads and 2^59.7 bytes.
Statement.JoinedReads counts the solvers' queries.

**Under one key.** SecureOneKey states the same bounds with each PRF term of key generation in the standard game under one key,
and 20 / 2^306 for the samplers. A run pays these terms twice, so it has 62 of them: 2 for KMAC under the shared secret, 4 under
the pair keys and 56 for the links' MAC. Each sum for KMAC is the larger of the two signed solvers' sums. A solver under one key
keeps a table of the random bytes that it gives under the keys before its own, and computes the function under those after it.
The MAC of signing keeps its term under many keys. If a search for the key is the best attack on KMAC, which is a heuristic,
these terms lead the terms that are numbers, in each run, at the counts of Statement.Joined. A solver draws 2^29 bytes for each
new call of the oracles of weights and coins, so at 2^128 calls the 62 terms give 2^-93 by bytes of work, or 2^-100 by blocks
of the hash, against 2^-103.5 for the terms that are numbers (Nunatak.Whole.Bytes.Kmac). They do not lead the bound. The
forger against the MAC of signing makes the same draws, and at the generic price of one term a key, which is by hand, its term
is 2^-79 by bytes or 2^-86 by blocks at 2^20 keys, and 2^-85 or 2^-92 at the 2^14 keys of honest batches under the cap on
calls. At the estimate of 181 bits that Nunatak.Whole.Bytes takes, with the advantage linear in the work, the stock
term is 2^-53 and the 3 N terms of MLWE are over 2^-26 at the forger's 2^128 calls. At the solvers' work of 2^157 the stock term is
2^-24, or 2^-18 at the simulator's factor 2^35, and the terms of MLWE pass 1. At the masks' own distribution, estimated at 257 bits,
they stay under 2^-72 or 2^-66, and the stock term then leads.

**What stays.** ML-KEM, the MAC of key generation's links and the MAC of signing keep their terms, for any functions in their
place. ML-KEM's terms are for coins hashed with the key, one step from stock, and the matrix term is a premise on ExpandA. The
streams under a party's own seed are uniform draws, and KMAC's digests and keyed hashes stay random oracles; no term pays for
either. The solvers compute KMAC themselves under all keys but those of their challenge. The crate reads one more stream under a
pair key, nunatak/nonce-hedge at the name 0, for the hedge of a fresh string. The game's hedge is ideal, so no solver asks for that
stream and no term pays for it. That no two keys give one seed's bytes at the name 0 is a premise on KMAC, and the premises are
met only under further premises on its streams and on ML-KEM. All other limits are those of Statement.Joined and
Statement.JoinedLink.
-/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Labels (kmac wireDesign)
open _root_.Nunatak.Whole (Raw rawOf)
open _root_.Nunatak.Whole.Bytes (joint)
open _root_.Nunatak.Whole.Bytes.Kmac (design kmacLoss oneKeyLoss)
open Refine.Nunatak.Keygen (kem field expandA fqOf fqCoeffs)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen)

/-- An element of the field of key generation's proofs, from its eleven coefficients. -/
def coefficients : (Fin 11 → Fq) ≃ field.E := ⟨fqOf, fqCoeffs, Keygen.fqCoeffs_fqOf, Keygen.fqOf_fqCoeffs⟩
/-- The records of both games, read from KMAC. -/
def kmacJoint (B : Keygen.Hashes) : Prf B := joint padLen kmac (design padLength coefficients kmac)
/-- The streams under shared secrets and pair keys are KMAC's, ML-KEM takes its own keys and takes or refuses a key whatever the coins, the names of pads have
64 bytes, and no two keys give one
seed's bytes at the name 0. -/
def AtKmac (B : Keygen.Hashes) (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) : Prop :=
  (∀ k s : Bytes, k.length = 32 → s.length = 64 → B.str k s = prf k s) ∧ D.Fw = wireDesign e e' padLen kmac ∧
    Keygen.Game.Takes B ∧ (∀ x : Bytes, x.length = 96 → (B.sha x).length = 64) ∧ Injective fun k => (rawOf padLen kmac k 0).1
/-- **The bounds from key generation on, at KMAC**: those of SecurePrf, with both PRF terms of key generation at KMAC wherever
they stand. -/
def SecureKmac : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes)
  (C : Keygen.Game.Outside B) (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (A : Adversary B)
  (n d r m b o P T : ℕ), AtKmac B D e e' → A.Short → A.Makes n d r m b o → (∀ x key, Carries (A.rest x key true) T) → 6 ≤ P →
  let loss (X : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Raw padLen)) :=
    kmacLoss coefficients kmac c (Keygen.Game.code g) (padName B) (linkMac B) expandA X d r
  Bounds C D c (kmacJoint B) e e' h g A n m b o P loss (linkCost D (kmacJoint B) c e e' h g A loss n m b o T)
/-- **The same bounds with each PRF term of key generation under one key**: in each run, one term for KMAC under the shared
secret, two under the pair keys and 28 for the links' MAC, with 20 / 2^306 for the samplers, each paid twice. -/
def SecureOneKey : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes)
  (C : Keygen.Game.Outside B) (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (A : Adversary B)
  (n d r m b o P T : ℕ), AtKmac B D e e' → A.Short → A.Makes n d r m b o → (∀ x key, Carries (A.rest x key true) T) → 6 ≤ P →
  let loss (X : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Raw padLen)) :=
    oneKeyLoss coefficients kmac c (Keygen.Game.code g) (padName B) (linkMac B) expandA X d r
  Bounds C D c (kmacJoint B) e e' h g A n m b o P loss (linkCost D (kmacJoint B) c e e' h g A loss n m b o T)
/-- **The reads of the second adversary.** For b calls of a batch after both shares are kept, forgedRun, a program over the model,
asks for at most 138 (3 b) + 2 records of batches. The claim counts asks, and not their bytes. -/
def ForgedReads : Prop := ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (D : Whole.Outside) (F : Prf B)
  (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (A : Adversary B) (b j : ℕ),
  (∀ x key, (A.rest x key true).Calls (Sum.elim (fun _ => false) Whole.Move.batch) b) →
  (forgedRun D F c e e' h g j A).Calls (· matches .inr (.batch ..)) (138 * (3 * b) + 2)

end Refine.Nunatak.Joined
