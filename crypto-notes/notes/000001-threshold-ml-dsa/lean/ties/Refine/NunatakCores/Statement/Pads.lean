import Refine.SeedEngine.Statement.Plan
import Rust.NunatakCores.Funs.Sign
/-! # Pads after the message

Section 4 of specs/nunatak-cores.md. A draw modulo q gives none if its stream holds too few strings under q. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Rust seed_engine nunatak_cores Refine.SeedEngine Fips204
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read rq)

/-- What the pads of one step read: kid, the layer keys, the own number j, the signers S and the digest d. -/
structure Pads where
  kid : Bytes
  layer : List Bytes
  j : ℕ
  S : ℕ
  d : Bytes

namespace Pads
variable (P : Pads)
/-- The other signers, rising. -/
def others : List ℕ := (listed P.S).filter (· ≠ P.j)
/-- The stream of pads with signer l. The number i is that of the step, or of the receiver of a tag. -/
def tape (label : String) (i l : ℕ) : Tape :=
  prf P.layer[l]! label (P.kid ++ P.d ++ le 1 i ++ le 1 (min P.j l) ++ le 1 (max P.j l))
/-- The pad with l is added if j < l, and else subtracted. -/
def sign (l : ℕ) : ℤ := if P.j < l then 1 else -1
/-- Residues with their pads, in 23 bits each. -/
def residues (label : String) (i : ℕ) (x : List SeedEngine.Fq) : Option Bytes :=
  (P.others.foldlM (fun x l => (manyBelowQ (P.tape label i l) x.length 0).map fun π =>
    List.zipWith (fun (v : SeedEngine.Fq) (p : ℕ) => v + P.sign l * p) x π.1) x).map fun y => pack 23 (y.map ZMod.val)
/-- Values modulo 2^w with their pads, which are read as packed vectors. -/
def values (label : String) (i w : ℕ) (x : List ℤ) : Bytes :=
  pack w ((P.others.foldl (fun x l => List.zipWith (fun (v : ℤ) (p : ℕ) => v + P.sign l * p) x
    (split w x.length (number (read (P.tape label i l) 0 (x.length * w / 8))))) x).map fun v => (v % 2 ^ w).toNat)
/-- The bits of x with their pads, in n bytes. -/
def bits (label : String) (i n x : ℕ) : Bytes := le n (P.others.foldl (fun x l => x ^^^ number (read (P.tape label i l) 0 n)) x)
/-- The terms of the tags of signer v with their pads, an element of F and then one of K from each stream. -/
def tags (v : ℕ) (x : F × K) : Option (F × K) :=
  P.others.foldlM (fun x l => let t := P.tape "nunatak-cores/tag" v l
    (manyBelowQ t 11 0).map fun π => (x.1 + P.sign l * fOf π.1, x.2 + kOf (read t π.2 32))) x
end Pads

/-- The pads of a holder at a step. -/
def padsOf (sh : key.Share) (layer : List Bytes) (S : ℕ) (d : Bytes) : Pads := ⟨bytes sh.group.kid.val, layer, sh.me.val, S, d⟩
/-- The name of the pads of step i, with n stages. -/
def stepName (n i : ℕ) : String :=
  if i = 0 then "nunatak-cores/top" else if i ≤ n then "nunatak-cores/block" else if i = n + 1 then "nunatak-cores/nonce"
  else "nunatak-cores/release"
/-- L (ξ + a c s) at each place, for points of ξ and the transforms of the polynomials of s. -/
def shifted (ξ : List U32) (c : Rq) (s : List Mldsa.Poly) (a L : SeedEngine.Fq) : List SeedEngine.Fq :=
  ξ.mapIdx fun i x => L * (res x + a * (intt (multiplyNTT (ntt c) (rq s[i / 256]!)))[i % 256]!)
/-- pr(L W) digit by digit, for the weight L l at place l and the points of the four digits of W in m planes. -/
def topBits (m : ℕ) (L : ℕ → K) (W : List (alloc.vec.Vec U64)) : ℕ :=
  Nat.ofBits fun i : Fin 6144 => pr m (L (i % 1536) * lane m 24 (W[i.val / 1536]!).val (i % 1536))
/-- The values w at the listed places fill whole elements of K, 256 to an element, the last with zeros. -/
def bar (places : List ℕ) (w : ℕ → K) : List K :=
  (List.range ((places.length + 255) / 256)).map fun i => ∑ a ∈ Finset.range 256, places[256 * i + a]?.elim 0 w * gen ^ a
/-- The terms of the tags of signer v before their pads, with the weights L modulo q and L' in E. -/
def tagTerms (sh : key.Share) (a : items.Attempt) (c : Rq) (S : ℕ) (L : SeedEngine.Fq) (L' : K) (v : ℕ) : F × K :=
  let i := (listed S).idxOf v
  ((elF a.zeta.val[i]! + dot (elsF ((sh.sigmas.val.drop (256 * v)).take 256)) ((ntt c).toList.map inF)) * inF L, elK a.bit_zeta.val[i]! * L')
/-- What follows the sums of the nonce, the terms for all other signers, and the own terms with the private replies. -/
def tagged (P : Pads) (terms : ℕ → F × K) (shown : F × K) : Option (Bytes × F × K) := do
  let sent ← P.others.mapM fun v => P.tags v (terms v)
  let own ← P.tags P.j (terms P.j)
  pure (sent.flatMap fun x => fBytes x.1 ++ kBytes x.2, own.1 + shown.1, own.2 + shown.2)
/-- 8 m + u at each place. -/
def released (a : items.Attempt) (u : Bytes) : List ℤ := List.zipWith (fun (m : I32) (x : Fin 256) => 8 * m.val + x.val) a.mask.val u
/-- A pair of terms as elements. -/
def IsPair (r : fq.F × k.K) (x : F × K) : Prop := IsF r.1 x.1 ∧ elK r.2 = x.2
/-- Keys as bytes. -/
def keyBytes (l : List (Array U8 32#usize)) : List Bytes := l.map fun a => bytes a.val

end Refine.NunatakCores
