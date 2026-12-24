import Refine.Nunatak.Statement.JoinedLateLink
/-!
# The queries of the solvers against KMAC and the MAC of key generation's links

The bounds under one key pay 31 PRF terms at each of two adversaries of key generation: oneRun, which tests for a forgery, and
forgedRun, forgedPair or forgedLate, which tests for a forged MAC of signing. In the paired bounds oneRun stands on atPair or latePair. All are programs over the model and run no call of the crate.
For b calls of a batch each asks for at most 138 (3 b) + 2 records of batches. Each solver against KMAC then asks its challenge
for the bytes of at most 20,000 records of key generation, those for the pair keys for the bytes of these records of batches
more, and each solver against the links' MAC for at most 28 tags (Queried). The claims leave out the values that a solver computes
itself, its own draws and tables, the forger against the MAC of signing, and time.
-/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Common Common.Channels Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Keygen.Wire (toPrfShared toPrfPair toPrfMac)
open _root_.Nunatak.Engine.Labels (kmac)
open _root_.Nunatak.Whole (Raw)
open _root_.Nunatak.Whole.Bytes (oneRun)
open _root_.Nunatak.Whole.Bytes.Kmac (toKmac)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac code)
open Refine.Nunatak.Keygen.Linked (Identity)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)

/-- The adversary X asks for at most r records of batches, and the solvers that oneKeyLoss names at X keep to these counts. -/
def Queried {B : Keygen.Hashes} (g : Keygen.Game.Coded) (c : Party)
    (X : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Raw padLen)) (r : ℕ) : Prop :=
  let run := (270656 + 864 + 27 * padLength) * 20000
  X.Calls (· matches .inr (.batch ..)) r ∧ ∀ (i : ℕ) (sign : Bool),
    (toOneKey kmac i (toKmac coefficients sign (toPrfShared (code g) (padName B) (linkMac B) (kmacJoint B) c expandA X))).Calls
      Sum.isRight run ∧
    (toOneKey kmac i (toKmac coefficients sign (toPrfPair (code g) (padName B) (linkMac B) (kmacJoint B) c expandA X))).Calls
      Sum.isRight (run + (5123456 + 2050 * padLen) * r) ∧
    (toOneKey (linkMac B) i (toPrfMac (code g) (padName B) (linkMac B) (kmacJoint B) c expandA X)).Calls Sum.isRight 28
/-- **The queries in SecureOneKey**, at both adversaries of each run. -/
def Queries : Prop := ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (D : Whole.Outside)
  (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (A : Adversary B) (n d r m b o j : ℕ), A.Makes n d r m b o →
  letI := EarlyRule.specified
  Queried g c (forgedRun D (kmacJoint B) c e e' h g j A) (138 * (3 * b) + 2) ∧
  ∀ strong, Queried g c (oneRun c e e' D.Fw (code g) (padName B) (linkMac B) (kmacJoint B) expandA H (crateCode h) strong j
    (toJoined c D.O.mac A)) (138 * (3 * b) + 2)
/-- **The queries in SecurePrf of Statement.JoinedBound**, at both adversaries of each pair. -/
def Bound.Queries : Prop := ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (D : Whole.Outside)
  (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity) (A : Bound.Adversary B) (n₁ n d r m b o k : ℕ),
  A.Makes n₁ n d r m b o →
  letI := EarlyRule.specified
  Queried g c (Bound.forgedPair D c keys (kmacJoint B) e e' h g k A) (138 * (3 * b) + 2) ∧
  ∀ strong, Queried g c (oneRun c e e' D.Fw (code g) (padName B) (linkMac B) (kmacJoint B) expandA H (crateCode h) strong 0
    (Bound.atPair D c keys (kmacJoint B) g k A)) (138 * (3 * b) + 2)
/-- **The queries in SecureInstances of Statement.JoinedLateLink**, at both adversaries of each pair. -/
def Bound.LateQueries : Prop := ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (D : Whole.Outside)
  (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity) (A : Bound.Adversary B) (n₁ n d r m b o k : ℕ),
  A.Makes n₁ n d r m b o →
  letI := EarlyRule.specified
  Queried g c (Bound.forgedLate D c keys (kmacJoint B) e e' h g k A) (138 * (3 * b) + 2) ∧
  ∀ strong, Queried g c (oneRun c e e' D.Fw (code g) (padName B) (linkMac B) (kmacJoint B) expandA H (crateCode h) strong 0
    (Bound.latePair D c keys (kmacJoint B) g k A)) (138 * (3 * b) + 2)

end Refine.Nunatak.Joined
