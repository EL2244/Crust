import Fips204.Statement.Interface
import Rust.Mldsa.Funs
import Rust.Std.Bytes
/-!
# How values of the crate mldsa read as values of FIPS 204

A polynomial is an array of 256 words, a vector is the first n arrays of a slice, and bytes are read by Rust.bytes.
-/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Result mldsa Fips204 Fips204.Keccak Rust

/-- The parameter set that a value of Set names. -/
def par : params.Set → Fips204.Params | .MlDsa44 => ml44 | .MlDsa65 => ml65 | .MlDsa87 => ml87
/-- The structure Params holds the numbers of P. -/
structure ParamsIs (p : params.Params) (P : Fips204.Params) : Prop where
  (stock : Stock P) (k : p.k.val = P.k) (l : p.l.val = P.l) (eta : p.eta.val = P.eta) (tau : p.tau.val = P.tau)
  (beta : p.beta.val = P.beta) (gamma1 : p.gamma1.val = P.gamma1) (gamma2 : p.gamma2.val = P.gamma2)
  (omega : p.omega.val = P.omega) (hash : p.hash.val = P.lambda / 4) (eta_bits : p.eta_bits.val = bitlen (2 * P.eta))
  (z_bits : p.z_bits.val = 1 + bitlen (P.gamma1 - 1)) (w_bits : p.w_bits.val = bitlen ((q - 1) / (2 * P.gamma2) - 1))
  (cells : p.cells.val = (q - 1) / (2 * P.gamma2)) (cell_inverse : p.cell_inverse.val = 2 ^ 44 / (2 * P.gamma2) + 1)

/-- The bounds of the code's rejection loops: 256 bytes for SampleInBall, 481 for RejBoundedPoly, 336 candidates for
RejNTTPoly and 1,000 attempts. Each is at least the bound of Appendix C. -/
def used : Bound := ⟨256, 481, 336, 1000⟩

/-! ## Polynomials, vectors and matrices -/

abbrev Poly := Array U32 256#usize
abbrev SignedPoly := Array I32 256#usize
abbrev Hint := Array Bool 256#usize
/-- Each word is below m. -/
def Under (m : ℕ) (a : Poly) : Prop := ∀ j < 256, (a.val[j]!).val < m
/-- Each word is below q. -/
abbrev Red (a : Poly) : Prop := Under q a
/-- The words as residues. -/
def rq (a : Poly) : Rq := Vector.ofFn fun j => ((a.val[j.val]!).val : Fq)
/-- The words as whole numbers. -/
def ri (a : Poly) : R := Vector.ofFn fun j => ((a.val[j.val]!).val : ℤ)
def si (a : SignedPoly) : R := Vector.ofFn fun j => (a.val[j.val]!).val
def r2 (h : Hint) : R2 := Vector.ofFn fun j => h.val[j.val]!
/-- One polynomial mod± q. -/
def centre1 (w : Rq) : R := w.map fun x => modpm x.val q
/-- The infinity norm of one polynomial. -/
def norm1 (w : R) : ℕ := w.foldl (fun m x => max m x.natAbs) 0
/-- The product in Z[X]/(X^256 + 1). Here k - e is taken modulo 256. -/
def intProduct (a b : R) : R := Vector.ofFn fun k => ∑ e : Fin 256, (if e ≤ k then a[k - e] else -a[k - e]) * b[e]

/-- v holds at least n polynomials, and the words of the first n are below m. -/
def AllUnder (m : ℕ) (v : List Poly) (n : ℕ) : Prop := n ≤ v.length ∧ ∀ i < n, Under m v[i]!
abbrev AllRed (v : List Poly) (n : ℕ) : Prop := AllUnder q v n
def vq (v : List Poly) (n : ℕ) : Vector Rq n := Vector.ofFn fun i => rq v[i.val]!
def vi (v : List Poly) (n : ℕ) : Vector R n := Vector.ofFn fun i => ri v[i.val]!
def v2 (h : List Hint) (n : ℕ) : Vector R2 n := Vector.ofFn fun i => r2 h[i.val]!
/-- w has the length of v and equals it from place n on. -/
def SameFrom {α : Type} (n : ℕ) (w v : List α) : Prop := w.length = v.length ∧ w.drop n = v.drop n
/-- w is v with the bytes x written from place i on. -/
def Written (w v : List U8) (i : ℕ) (x : Bytes) : Prop :=
  bytes w = (bytes v).take i ++ x ++ (bytes v).drop (i + x.length) ∧ i + x.length ≤ v.length
/-- The matrix m holds A. -/
def IsMatrix {k l : ℕ} (m : ring.Matrix) (A : Vector (Vector Rq l) k) : Prop :=
  m.k.val = k ∧ m.l.val = l ∧ k ≤ 8 ∧ l ≤ 7 ∧ ∀ r : Fin k, AllRed (m.rows.val[r.val]!).val l ∧ vq (m.rows.val[r.val]!).val l = A[r]

/-! ## Keys -/

/-- The parts hold the fields of s, mod q. -/
def IsSecret {P : Fips204.Params} (x : encode.SecretParts) (s : Secret P) : Prop :=
  bytes x.rho.val = s.rho ∧ bytes x.key.val = s.K ∧ bytes x.tr.val = s.tr ∧
  AllRed x.s1.val P.l ∧ vq x.s1.val P.l = modq s.s1 ∧ AllRed x.s2.val P.k ∧ vq x.s2.val P.k = modq s.s2 ∧
  AllRed x.t0.val P.k ∧ vq x.t0.val P.k = modq s.t0
/-- key is the expansion of the public key pk. -/
def IsPublic (key : verify.PublicKey) (pk : Bytes) : Prop :=
  let P := par key.set
  pk.length = P.pkLen ∧ (∃ A ∈ expandA P real used (pkDecode P pk).1, IsMatrix key.a A) ∧ AllRed key.t1_hat.val P.k ∧
  vq key.t1_hat.val P.k = (modq ((pkDecode P pk).2.map (·.map (· * 2 ^ d)))).map ntt ∧ bytes key.tr.val = real.h pk 64
/-- key holds the matrix A, the transform of 2^13 t1 of pk, and tr, and pk has the length of the set. No hash occurs.
IsPublic is the case of the matrix of ExpandA and the hash of pk. -/
def IsPublicOn {k l : ℕ} (key : verify.PublicKey) (pk : Bytes) (A : Vector (Vector Rq l) k) (tr : Bytes) : Prop :=
  let P := par key.set
  pk.length = P.pkLen ∧ IsMatrix key.a A ∧ AllRed key.t1_hat.val P.k ∧
  vq key.t1_hat.val P.k = (modq ((pkDecode P pk).2.map (·.map (· * 2 ^ d)))).map ntt ∧ bytes key.tr.val = tr
/-- key is the expansion of the secret key sk. -/
def IsSigning (key : sign.SigningKey) (sk : Bytes) : Prop :=
  let P := par key.set
  let s := skDecode P sk
  sk.length = P.skLen ∧ (∃ A ∈ expandA P real used s.rho, IsMatrix key.a A) ∧
  bytes key.parts.key.val = s.K ∧ bytes key.parts.tr.val = s.tr ∧
  AllRed key.parts.s1.val P.l ∧ vq key.parts.s1.val P.l = (modq s.s1).map ntt ∧
  AllRed key.parts.s2.val P.k ∧ vq key.parts.s2.val P.k = (modq s.s2).map ntt ∧
  AllRed key.parts.t0.val P.k ∧ vq key.parts.t0.val P.k = (modq s.t0).map ntt

/-- Assemble after its two samplers, on the matrix A and the challenge c. -/
def assembleOn (P : Fips204.Params) (A : Vector (Vector Rq P.l) P.k) (c : R) (pk ct : Bytes) (z : Vector Rq P.l)
    (w1 : Vector R P.k) : Option Bytes :=
  let v := approximation P A (Fips204.centre z) c (pkDecode P pk).2
  let h := hintFor P w1 v
  if Vector.zipWith (Vector.zipWith (useHint P)) h v = w1 ∧ Fips204.norm (Fips204.centre z) < P.gamma1 - P.beta ∧
    weight h ≤ P.omega then some (sigEncode P ct (Fips204.centre z) h) else none

/-! ## The sponge -/

/-- What cSHAKE256(X, L, N, S) absorbs before X, unless N and S are both empty. -/
def cshakeHead (N S : Bytes) : Bytes := bytepad (encodeString N ++ encodeString S) 136
/-- What KMAC256 absorbs before its message. The name is the string KMAC. -/
def kmacHead (K S : Bytes) : Bytes := cshakeHead [0x4b, 0x4d, 0x41, 0x43] S ++ bytepad (encodeString K) 136

def st (a : Array U64 25#usize) : State := Vector.ofFn fun i => (a.val[i.val]!).bv
/-- A rate is a whole number of lanes inside the state. -/
def Rate (r : ℕ) : Prop := 0 < r ∧ r % 8 = 0 ∧ r ≤ 200
/-- x is the sponge of rate r, with n rounds and the suffix d, after the input M. -/
def Took (x : keccak.Xof) (r n : ℕ) (d : Fin 256) (M : Bytes) : Prop :=
  Rate r ∧ n ≤ 24 ∧ d.val < 128 ∧ x.rate.val = r ∧ x.rounds.val = n ∧ byte x.suffix = d ∧ x.pos.val = M.length % r ∧
  st x.state = xorBlock (absorbP r n M) (M.drop (r * (M.length / r)))
/-- s has given the first i bytes of the stream f. -/
def Gives (s : keccak.Stream) (f : ℕ → Fin 256) (i : ℕ) : Prop :=
  Rate s.rate.val ∧ s.rounds.val ≤ 24 ∧ s.pos.val ≤ s.rate.val ∧ ∃ Z k,
    (∀ j, f j = readByte ((keccakP s.rounds.val)^[j / s.rate.val] Z) (j % s.rate.val)) ∧
    st s.state = (keccakP s.rounds.val)^[k] Z ∧ i = s.rate.val * k + s.pos.val
/-- The n bytes of the stream f from place i on. -/
def read (f : ℕ → Fin 256) (i n : ℕ) : Bytes := List.ofFn fun j : Fin n => f (i + j)

end Refine.Mldsa
