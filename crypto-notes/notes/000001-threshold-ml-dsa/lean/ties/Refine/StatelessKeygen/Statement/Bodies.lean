import Rust.NunatakStatelessIdentity.Funs
import Refine.Stateless.Statement.Bodies
import Refine.StatelessKeygen.Statement.Values
/-!
# What the crate's own outside calls compute

The other claims hold for all outside calls that meet Laws. Joins says that the crate's own bodies, with the sampler uniform of the three-party crate, meet Laws: those of
src/oracle.rs, which are KMACXOF256 and cSHAKE256 under their labels (Refine.Stateless.Statement.Bodies), and the four calls of
src/ext.rs on identity keys, which are FIPS 204 under the context of section 14.1 of specs/nunatak-stateless.md, from a seed. It rests on two premises. The calls of
ML-KEM return values of the right lengths (KemRuns), and the streams that are read by rejection hold enough values (PlentyKeygen).
No proof shows the second of KMAC or cSHAKE. The model has no faults, so it shows nothing of the second run of a signature or of the comparison of both runs.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless
open Refine.Stateless (Words64 ascii prfAt viewAt coinFlow lastingFlow realOracles)
open Refine.Nunatak (Rule)
open Fips204 (ml65 real)
open Refine.Mldsa (used)

/-- The four functions of ML-KEM. -/
structure Kem where
  (key : Bytes → Bytes) (valid : Bytes → Bool) (encaps : Bytes → Bytes → Option (Bytes × Bytes))
  (decaps : Bytes → Bytes → Option Bytes)
structure KemRuns [Outside] (k : Kem) : Prop where
  key : ∀ s, ext.kem_public s ⦃ r => bytes r.val = k.key (bytes s.val) ∧ r.val.length = 1568 ⦄
  valid : ∀ e, ext.kem_valid e ⦃ r => r = k.valid (bytes e.val) ⦄
  encaps : ∀ e c, ext.encapsulate e c ⦃ r =>
    r.map (fun y => (bytes y.1.val, bytes y.2.val)) = k.encaps (bytes e.val) (bytes c.val) ∧ ∀ y ∈ r, y.1.val.length = 1568 ⦄
  decaps : ∀ s c, ext.decapsulate s c ⦃ r => r.map (bytes ·.val) = k.decaps (bytes s.val) (bytes c.val) ⦄
/-- The keys that an identity secret gives. It is a seed of 32 bytes for Algorithm 6 of FIPS 204, under the loop bounds used. -/
def keysOf (secret : Bytes) : Option (Bytes × Bytes) := if secret.length = 32 then Fips204.keyGen ml65 real used secret else none
def publicOf (secret : Bytes) : Option Bytes := (keysOf secret).map (·.1)
/-- Algorithm 3 of FIPS 204 under the context of key generation accepts a signature of 3309 bytes. -/
def Verifies (pk d s : Bytes) : Prop :=
  s.length = 3309 ∧ Fips204.verify ml65 real used pk d s (ascii "nunatak-stateless/keygen") = some (some true)
/-- The calls of version 1 of the rules: a name is H(key, 64), a secret bears the name of the key that it gives, and a signature
is that of Algorithm 2 of FIPS 204 in its deterministic form, under the loop bounds used, if it verifies under the key that the caller passes. -/
def realCalls (k : Kem) : Calls where
  rules := 1
  view v p x i := viewAt v p x i
  prf := prfAt 1
  mac := realOracles.mac
  coin := coinFlow
  lasting := realOracles.lasting
  kemKey := k.key
  kemValid := k.valid
  encaps := k.encaps
  decaps := k.decaps
  nameOf pk := real.h pk 64
  secretName sk := (publicOf sk).map (real.h · 64)
  sign sk pk d := (keysOf sk).bind fun x =>
    (Fips204.sign ml65 real used x.2 d (ascii "nunatak-stateless/keygen") (zeros 32)).join.filter (Verifies pk d ·)
  verify pk d s := Verifies pk d s
/-- **The premise on KMAC and cSHAKE.** -/
structure PlentyKeygen : Prop where
  lasting : ∀ k d v w, Rule.modq.Serves (lastingFlow k d v w) 0 50688
  rand : ∀ k x, Rule.modq.Serves (prfAt 1 k (ascii "rand") x) 0 5635
  coin : ∀ h, Rule.modq.Serves (coinFlow h) 0 16
/-- The crate's own bodies as its outside calls, beside the calls of ML-KEM of X. -/
@[reducible] def made (X : Outside) : Outside :=
  { X with
    toSigning := Stateless.made X.toExt
    coin_stream := nunatak_stateless_oracle.oracle.coin_stream
    identity_hash := nunatak_stateless_identity.ext.identity_hash
    secret_hash := nunatak_stateless_identity.ext.secret_hash
    sign := nunatak_stateless_identity.ext.sign
    verify := nunatak_stateless_identity.ext.verify }
/-- **The bodies meet Laws.** -/
def Joins : Prop := Words64 → PlentyKeygen → ∀ X k, @KemRuns X k → @Laws (made X) (realCalls k)

end Refine.StatelessKeygen
