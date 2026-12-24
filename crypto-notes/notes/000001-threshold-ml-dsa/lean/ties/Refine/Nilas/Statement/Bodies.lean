import Refine.Nilas.Statement.Verifier
import Refine.Nilas.Statement.Calls
import Rust.NilasHash.Funs
import Fips204.Statement.Keccak
import Fips204.Statement.Model
import Refine.Mldsa.Abs
import Refine.Mldsa.Statement.Listed
/-!
# What the crate's hashes compute

The claims of the tie hold for every answer of the calls that `Runs` names. `Bodies` says what the crate's own bodies of
these calls answer. In `src/hash.rs`, `h` is the first 256 bytes of SHAKE256, `g` is cSHAKE256 with the label as
customization string, `g_mod_q` reads 64 bytes of that stream and then six polynomials by rejection, each from at most
six blocks, and `matrix` is ExpandA. In `src/ext.rs`, the calls are FIPS 204's, but KeyGen and Verify under listed keys refuse a key that fails the test on listed keys. Here ExpandA and FIPS 204 run at
mldsa's bounds on their loops (`Mldsa.used`, each at least that of Appendix C). Past a bound KeyGen and Sign give nothing,
Verify refuses, and the entries of the matrix are not fixed by these claims. `Joins` says that these bodies meet `Runs`,
so each claim under `Runs` holds for the crate with its own hashes. As in all translated code, allocation does not fail.
-/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Result Common Rust Fips204 Fips204.Keccak
open Refine.Mldsa (par)

/-- The values that `k` blocks of 168 bytes give by CoeffFromThreeBytes, from place `i` of the stream `f` on. -/
def gathered (f : ℕ → Fin 256) (i k : ℕ) : List Fq := (List.range (56 * k)).filterMap fun t =>
  coeffFromThreeBytes (f (i + 3 * t)) (f (i + (3 * t + 1))) (f (i + (3 * t + 2)))
/-- The blocks that rejection reads from place `i` on: the fewest that give 256 values, and at most six. -/
def blocks (f : ℕ → Fin 256) (i : ℕ) : ℕ := ((List.range 6).find? fun k => 256 ≤ (gathered f i k).length).getD 6
/-- Polynomial `j` begins after the digest and the blocks that the polynomials before it read. -/
def starts (f : ℕ → Fin 256) : ℕ → ℕ
  | 0 => 64
  | j + 1 => starts f j + 168 * blocks f (starts f j)
/-- The digest and the six polynomials that the stream `f` gives. Zeros fill a polynomial whose six blocks fall short. -/
def padOfStream (f : ℕ → Fin 256) : Dig × Vec 6 Fq := (fix 64 (first f 64), fun i =>
  (gathered f (starts f i.divNat) (blocks f (starts f i.divNat))).getD i.modNat 0)

/-- The keys, if the public key passes the test on listed keys. -/
def screened (p : Params) (k : Option (Bytes × Bytes)) : Option (Bytes × Bytes) := k.filter fun x => Mldsa.Filled p x.1
/-- **The bodies of the hashes and of stock ML-DSA.** -/
def Bodies : Prop :=
  (∀ x : Slice U8, nilas_hash.hash.h x ⦃ o => fixed 256 o.val = fun i => real.H (bytes x.val) i.val ⦄) ∧
  (∀ (l x : Slice U8) (n : Usize), IsLabel l →
    nilas_hash.hash.g l x n ⦃ v => bytes v.val = first (cshake256 (bytes l.val) (bytes x.val)) n.val ⦄) ∧
  (∀ l x : Slice U8, IsLabel l →
    nilas_hash.hash.g_mod_q l x ⦃ r => fixed 64 r.1.val = (padOfStream (cshake256 (bytes l.val) (bytes x.val))).1 ∧
      Within q 6 r.2.val ∧ modQ 6 r.2.val = (padOfStream (cshake256 (bytes l.val) (bytes x.val))).2 ⦄) ∧
  (∀ ρ : Std.Array U8 32#usize, nilas_hash.hash.matrix ρ ⦃ m => (∃ A, IsMat m A) ∧
    ∀ A ∈ expandA ml65 real Mldsa.used (bytes ρ.val), IsMat m (toMat A) ⦄) ∧
  (∀ s (seed : Std.Array U8 32#usize), nilas_hash.ext.keygen s seed ⦃ r =>
    r.map (fun k => (bytes k.1.val, bytes k.2.val)) = screened (par s) (keyGen (par s) real Mldsa.used (bytes seed.val)) ⦄) ∧
  (∀ s (sk ctx M : Slice U8) (rnd : Std.Array U8 32#usize), nilas_hash.ext.sign s sk ctx M rnd ⦃ r =>
    r.map (fun σ => bytes σ.val) = if sk.val.length = (par s).skLen then
      (Fips204.sign (par s) real Mldsa.used (bytes sk.val) (bytes M.val) (bytes ctx.val) (bytes rnd.val)).join
    else none ⦄) ∧
  (∀ s (pk ctx M σ : Slice U8), nilas_hash.ext.verify s pk ctx M σ ⦃ b => b = true ↔ Mldsa.Filled (par s) (bytes pk.val) ∧
    Fips204.verify (par s) real Mldsa.used (bytes pk.val) (bytes M.val) (bytes σ.val) (bytes ctx.val) =
      some (some true) ⦄) ∧
  ∀ pk ctx M σ : Slice U8, nilas_hash.ext.verify_stock pk ctx M σ ⦃ b => b = true ↔
    Fips204.verify ml65 real Mldsa.used (bytes pk.val) (bytes M.val) (bytes σ.val) (bytes ctx.val) = some (some true) ⦄

/-- Oracles whose `H`, ExpandA, KeyGen, Sign and Verify are FIPS 204's on the two hash functions `X`, at mldsa's bounds, with
`mat` fixed where ExpandA ends. KeyGen and Verify under listed keys refuse a key that fails the test on listed keys. -/
structure IsStandard (X : Xof) (O : Oracles) : Prop where
  h : ∀ x i, O.h x i = X.H x i.val
  mat : ∀ ρ, ∀ A ∈ expandA ml65 X Mldsa.used (List.ofFn ρ), O.mat ρ = toMat A
  keygen : ∀ s seed, O.keygen (setNo s) seed = screened (par s) (keyGen (par s) X Mldsa.used (List.ofFn seed))
  sign : ∀ s sk M' rnd, O.sign (setNo s) sk M' rnd =
    if sk.length = (par s).skLen then signInternal (par s) X Mldsa.used sk M' (List.ofFn rnd) else none
  verify : ∀ s pk M' σ, O.verify (setNo s) pk M' σ = true ↔
    Mldsa.Filled (par s) pk ∧ verifyInternal (par s) X Mldsa.used pk M' σ = some true
  stock : ∀ pk M' σ, O.verify 0 pk M' σ = true ↔ verifyInternal ml65 X Mldsa.used pk M' σ = some true
/-- Oracles that are the standards' functions on SHAKE and cSHAKE. -/
structure IsReal (O : Oracles) : Prop extends IsStandard real O where
  g : O.g = cshake256
  gq : ∀ l x, O.gq l x = padOfStream (cshake256 l x)
/-- The crate's bodies as its outside calls. -/
@[reducible] def made : nilas.Ext where
  ext_keygen := nilas_hash.ext.keygen
  ext_sign := nilas_hash.ext.sign
  ext_verify := nilas_hash.ext.verify
  ext_verify_stock := nilas_hash.ext.verify_stock
  hash_h := nilas_hash.hash.h
  hash_matrix := nilas_hash.hash.matrix
  hash_g := nilas_hash.hash.g
  hash_g_mod_q := nilas_hash.hash.g_mod_q
/-- **The bodies meet `Runs`** on the standards' functions, so each claim under `Runs` holds for `made`. -/
def Joins : Prop := ∀ domain, ∃ O : Oracles, O.domain = domain ∧ IsReal O ∧ Runs made O

def Returns {α : Type} (r : Result α) : Prop := ∃ v, r = ok v
/-- **One consequence.** With the crate's own hashes, a new group, the steps of a party that read a request and the test of a
certificate return on all bytes, from each state that holds a state of the model. The premises `RealH` and `RealA` of the
claims on the coordinator hold too. -/
def OnBodies : Prop := ∀ domain, ∃ O : Oracles, O.domain = domain ∧ IsReal O ∧ RealH O ∧ RealA O ∧
  (∀ x (d : Std.Array U8 32#usize), fixed 32 d.val = domain → Returns (@nilas.list.Group.new made x d)) ∧
  ∀ set P L grp (request : Slice U8), GroupIs O grp P L set → request.val.length + 256 ≤ Usize.max →
    (∀ x r τ, HoldsOffer O set P L x r → Returns (@nilas.party.Offer.open made x grp request τ)) ∧
    (∀ x r, HoldsOpened O set P L x r → Returns (@nilas.party.Opened.finish made x grp request)) ∧
    (∀ x r o n e, HoldsSigner O set P L x r → r.opened = some o → r.nonces n = some e →
      (∀ c ctx M, HoldsNonce P c o.kid x.share.place.val e → Returns (@nilas.party.Signer.reveal made x grp c request ctx M)) ∧
      ∀ c, HoldsBound O set P c o.kid x.share.place.val e → Returns (@nilas.party.Signer.answer made x grp c request)) ∧
    ∀ v, ListHolds O set L v → Returns (@nilas.certificate.check made v request)

end Refine.Nilas
