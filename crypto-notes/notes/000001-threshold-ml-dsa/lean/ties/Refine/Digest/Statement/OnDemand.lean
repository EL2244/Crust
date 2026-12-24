import Aggregate.Statement.LazyShown
import Refine.Digest.Statement.Games

/-!
# The bounds with the crate's calls, with streams on demand

The reductions of Statement.Games draw the table of 2^64 streams whole. Here a classical adversary reads the table by
calls (Aggregate.Statement.Lazy). The forger draws the coins of from_coins once, and programs a stream with matrix_of,
encrypt and plant at the first read of its address. The testers ask for two samples of Module-LWE for each read.
Lazy.Same counts the reads, and Lazy.Counts the signatures. Salts are drawn whole, so they must be short. The challenger of the inner game is as before.
-/

noncomputable section
namespace Refine.Digest

open Aeneas Aeneas.Std aggregate_digest _root_.Digest Common Classical
open Aggregate (Form Signed mldsa65)
open Aggregate.Form (Hashes advantage)
open Aggregate.Lazy (Pointwise Reader Local Bounds AtTables streams overStreams tester forger forging)

variable (Addr : Type) [Fintype Addr]

/-- The code's planted table, entry by entry. The mark is set by the model's shift of one stream. -/
def entries : Pointwise (codeDigest Addr) where
  Secret := Fin 2048 → Fin 256
  Coins := AddressCoins
  trapdoor := keyOf
  make c z := programmed (keyOf c) false z
  bump y := streamDraws.symm ((streams Addr).bump (streamDraws y))
variable {Addr} in
/-- Reduction r to Module-LWE on demand, for a test that reads streams of bytes. -/
def toSamples (test : Prog Addr (fun _ => StreamBytes) Prop) (r : Fin Family.module.width) :=
  Aggregate.Lazy.mix Family.module r (overStreams (test.via fun β => streamDraws.symm <$> call (R := fun _ => Stream) β))
variable {Addr} in
/-- The advantages of the two reductions. -/
def lweOnBytes (test : Prog Addr (fun _ => StreamBytes) Prop) : ℝ := ∑ r, Aggregate.Lazy.lwe Family.module (toSamples test r)

/-- These entries describe the code's world and shift. With the trapdoor at a, the entry at β is the stream that the code
programs, marked if β is a. A test with m reads gives reductions with at most 2 m samples. -/
def Entrywise : Prop := (entries Addr).Lawful ∧
  (∀ a β c z, (entries Addr).at a β ((entries Addr).make c z) = programmed (keyOf c) (β = a) z) ∧
  ∀ (test : Prog Addr _ Prop) m r, test.Calls (fun _ => true) m → (toSamples test r).Calls (fun _ => true) (2 * m)
/-- **All bounds with a digest,** for each form on the code's scheme that reads only the streams that a submission names:
from extraction or soundness, and from extraction at each table. -/
def BoundsOnDemand : Prop := ∀ X b U (F : Form (mldsa65 X b) (codeDigest Addr)) names (B : Reader F U),
  Bounds (entries Addr) names B lweOnBytes ∧ AtTables (entries Addr) names B lweOnBytes
/-- **One proof that shows the digest,** with the error for each key, or paid once if the testers extract. For an adversary
that reads t streams, each tester asks for at most 2 (t + 4096) samples, and each forger programs at most t + 4096
streams. -/
def ShownOnDemand : Prop := ∀ b U n ε S (B : Reader (codeShown b S) U),
  (∀ x w, S.rel x w → ∃ digits, Signed Fips204.real b x digits) → (∀ T s, ((codeShown b S).at T s).Extracts ε) →
  Hashes B.whole n →
  let names (o : List (Slice U8 × Slice U8) × digest.Digest) := o.1.map fun e => addressOf (Rust.bytes e.1.val)
  let aim (u : Fin U) (pk : Fin U → Bytes) := addressOf (pk u)
  let test u good := tester (entries _) names B (aim u) (· = u) good
  let uf (u : Fin U) := (mldsa65 Fips204.real b).euf .closed (forger (entries _) names B (aim u) (· = u) u)
  (advantage B.whole.machine ≤ U * ε n + ∑ u, (lweOnBytes (test u ⊤) + uf u)) ∧
  (advantage B.whole.machine ≤ ε n + ∑ u, (lweOnBytes (test u S.rel) + uf u)) ∧
  ∀ t, B.Reads names t 4096 → ∀ u, (∀ good r, (toSamples (test u good) r).Calls (fun _ => true) (2 * (t + 4096))) ∧
    ∀ pk k, (forging (entries _) names B (aim u) (· = u) u pk k).Calls (·.isRight) (t + 4096)

/-- All claims of this file. -/
def OnDemand : Prop := ShownOnDemand ∧ ∀ (Addr : Type) [Fintype Addr], Entrywise Addr ∧ BoundsOnDemand Addr

end Refine.Digest
