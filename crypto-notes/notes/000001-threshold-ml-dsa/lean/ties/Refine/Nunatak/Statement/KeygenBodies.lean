import Refine.Nunatak.Statement.EngineBodies
import Refine.Nunatak.Statement.KeygenCalls
/-!
# The crate's own hashes meet the laws of key generation

With any ML-KEM calls that return values of their lengths, the crate's own bodies of src/hash.rs meet Keygen.Runs, at the
design's KMAC, SHA3-512 and cSHAKE. The premise AmpleKeygen is that the streams hold enough values for their rejection loops. No
proof shows it of KMAC or cSHAKE. A uniform stream refuses a digit with chance 1/4 and a value modulo q with chance under
2^-10, so uniform streams meet it with chance 1. If Keccak-f is one to one, each stream is periodic, and one kept digit gives
as many as a run needs (Witness.Ample). That ML-KEM returns is a premise too, since its sampler has a loop with no bound.
-/
noncomputable section
namespace Refine.Nunatak.Keygen
open Aeneas Aeneas.Std Result Common Rust
open Fips204.Keccak (kmacXof256 cshake256 sha3)
open Mldsa (read)

/-- The calls of ML-KEM-1024 return, and give these values. -/
structure KemRuns [nunatak.Ext] (pk : Bytes → Bytes) (en : Bytes → Bytes → Option (Bytes × Bytes)) (de : Bytes → Bytes → Bytes) :
    Prop where
  sizes : nunatak.ext.EK_LEN = ok 1568#usize ∧ nunatak.ext.CT_LEN = ok 1568#usize
  publicKey : ∀ seed, nunatak.ext.public_key seed ⦃ r => bytes r.val = pk (bytes seed.val) ∧ r.val.length = 1568 ⦄
  encaps : ∀ ek c, nunatak.ext.encapsulate ek c ⦃ r =>
    r.map (fun y => (bytes y.1.val, bytes y.2.val.val)) = en (bytes ek.val) (bytes c.val) ∧ ∀ y ∈ r, y.1.val.length = 1568 ⦄
  decaps : ∀ seed ct, ct.val.length = 1568 → nunatak.ext.decapsulate seed ct ⦃ r =>
    ∃ k ∈ r, bytes k.val.val = de (bytes seed.val) (bytes ct.val) ⦄
/-- **The premise on the streams**: each stream of the oracle H' holds a point, and after a first digest 704 weights, and the
streams of digits and of values under keys, names and numbers of the crate's lengths do not run dry. -/
structure AmpleKeygen : Prop where
  coins : ∀ s x : Bytes, s.length = 64 →
    (∃ m, ResiduePoint (coinFlow s x) 0 m) ∧ (x.length = 64 → Rule.modq.Serves (coinFlow s x) 0 (11 * 704))
  keys : ∀ k s : Bytes, ∀ n < 2 ^ 32, k.length = 32 → s.length = 64 → ∀ m, digitRule.Serves (prf k s (label "digit") n) 0 m ∧
    ∀ l ∈ ["dealt", "piece", "proof", "split"], Rule.modq.Serves (prf k s (label l) n) 0 m
/-- The hashes H are the design's, with the ML-KEM of pk, en and de. -/
structure IsDesign (H : Hashes) (pk : Bytes → Bytes) (en : Bytes → Bytes → Option (Bytes × Bytes)) (de : Bytes → Bytes → Bytes) :
    Prop where
  str : ∀ k s : Bytes, k.length = 32 → s.length = 64 → H.str k s = prf k s
  sha : H.sha = sha3 64
  digest : ∀ k x, H.digest k x = read (kmacXof256 k x (ascii "nunatak/digest")) 0 64
  mac : H.mac = realOracles.mac
  weights : ∀ s g j, H.weights s g j = fqOf fun c => (Rule.modq.kept (coinFlow s g) 0 (11 * j + c.val) : Fq)
  head : ∀ s g, H.head s g = read (coinFlow s g) 0 32
  point : ∀ s x m, ResiduePoint (coinFlow s x) 0 m →
    H.point s x = fqOf fun c => (Rule.modq.kept (coinFlow s x) 0 (11 * m + c.val) : Fq)
  hedge : ∀ seed clock k, H.hedge seed clock k = read (cshake256 (ascii "nunatak/hedge")
    (seed ++ le 8 clock ++ read (flow "nonce-hedge" k (List.replicate 64 0) 0) 0 32)) 0 32
  coins : ∀ own ek, H.coins own ek = read (cshake256 (ascii "nunatak/kem-coins") (own ++ ek)) 0 32
  kem : H.publicKey = pk ∧ H.encaps = en ∧ H.decaps = de
/-- **The bodies meet Runs.** -/
def KeygenJoins : Prop := AmpleKeygen → ∀ kem pk en de, @KemRuns kem pk en de → ∃ H, @Runs (made kem) H ∧ IsDesign H pk en de

end Refine.Nunatak.Keygen
