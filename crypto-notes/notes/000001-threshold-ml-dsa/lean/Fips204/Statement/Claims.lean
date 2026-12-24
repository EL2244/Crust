import Mathlib
import Fips204.Statement.Algorithms
/-!
# What is proved of the definitions of FIPS 204

The claims of this file hold for every pair of hash functions and read no probability. Fips204.Main proves them.
-/
namespace Fips204
open Finset
variable {α : Type} {n k l : ℕ}

/-- The three parameter sets of the standard. -/
def Stock (p : Params) : Prop := p = ml44 ∨ p = ml65 ∨ p = ml87

/-- The lengths of Table 2. -/
def Lengths : Prop := (ml44.pkLen, ml44.skLen, ml44.sigLen) = (1312, 2560, 2420) ∧
  (ml65.pkLen, ml65.skLen, ml65.sigLen) = (1952, 4032, 3309) ∧ (ml87.pkLen, ml87.skLen, ml87.sigLen) = (2592, 4896, 4627)

/-! ## Bounds on loops do not change values -/

def Bound.Le (b b' : Bound) : Prop := b.ball ≤ b'.ball ∧ b.bounded ≤ b'.bounded ∧ b.ntt ≤ b'.ntt ∧ b.tries ≤ b'.tries
/-- Each value that f gives under a bound it also gives under each larger bound. -/
def Keeps (f : Bound → Option α) : Prop := ∀ b b', b.Le b' → ∀ a, f b = some a → f b' = some a
/-- A larger bound keeps a result, so two bounds never give two values. -/
def Monotone : Prop := ∀ p X (k M s ctx oid : Bytes), Keeps (keyGen p X · k) ∧
  Keeps (sign p X · k M ctx s) ∧ Keeps (verify p X · k M s ctx) ∧
  Keeps (hashSign p X · k ctx oid M s) ∧ Keeps (hashVerify p X · k s ctx oid M) ∧
  Keeps (signMu p X · k M s) ∧ Keeps (verifyMu p X · k M s)

/-! ## The transform computes the product of the ring -/

/-- The product in Z_q[X]/(X^256 + 1), by coefficients. Here k - e is taken modulo 256. -/
def ringProduct (a b : Rq) : Rq := Vector.ofFn fun k => ∑ e : Fin 256, (if e ≤ k then a[k - e] else -a[k - e]) * b[e]
open Polynomial in
/-- The class of the polynomial with coefficients a. -/
noncomputable def classOf (a : Rq) : AdjoinRoot (X ^ 256 + 1 : Fq[X]) := AdjoinRoot.mk _ (∑ k : Fin 256, monomial k a[k])
/-- The product of a matrix and a vector over the ring. -/
def matrixVector (A : Vector (Vector Rq l) k) (v : Vector Rq l) : Vector Rq k :=
  A.map fun row => Vector.ofFn fun c => ∑ j : Fin l, (ringProduct row[j] v[j])[c]
/-- The matrix whose transform is A. ExpandA gives the transform. -/
def untransform (A : Vector (Vector Rq l) k) : Vector (Vector Rq l) k := A.map (·.map intt)
/-- ringProduct is the product of the quotient ring. NTT evaluates at the roots of X^256 + 1 in the order of equation (7.1)
as NIST's erratum corrects it (w evaluated once),
its inverse is Algorithm 42, and products may be taken on transforms. -/
def Transform : Prop := (∀ a b, classOf (ringProduct a b) = classOf a * classOf b) ∧
  (∀ (w : Rq) (i : Fin 256), (ntt w)[i] = ∑ j : Fin 256, w[j] * (1753 ^ (2 * bitRev8 i + 1)) ^ (j : ℕ)) ∧
  (∀ w, intt (ntt w) = w) ∧ (∀ w, ntt (intt w) = w) ∧
  (∀ a b, intt (multiplyNTT (ntt a) (ntt b)) = ringProduct a b) ∧
  ∀ (k l : ℕ) (A : Vector (Vector Rq l) k) (v : Vector Rq l),
    (matrixVectorNTT A (v.map ntt)).map intt = matrixVector (untransform A) v

/-! ## Encodings -/

/-- The number of ones in a hint. -/
def weight (h : Vector R2 n) : ℕ := (h.toList.map (·.count true)).sum
/-- Each coefficient of v lies in (lo, hi]. -/
def Within (lo hi : ℤ) (v : Vector R n) : Prop := ∀ (i : Fin n) (j : Fin 256), lo < v[i][j] ∧ v[i][j] ≤ hi
/-- Each decoder undoes its encoder on values in range, and the encodings have the lengths of Table 2. -/
def RoundTrips : Prop := ∀ p, Stock p →
  (∀ rho t1, rho.length = 32 → Within (-1) 1023 t1 →
    (pkEncode p rho t1).length = p.pkLen ∧ pkDecode p (pkEncode p rho t1) = (rho, t1)) ∧
  (∀ s : Secret p, s.rho.length = 32 → s.K.length = 32 → s.tr.length = 64 → norm s.s1 ≤ p.eta → norm s.s2 ≤ p.eta →
    Within (-4096) 4096 s.t0 → (skEncode p s).length = p.skLen ∧ skDecode p (skEncode p s) = s) ∧
  ∀ ct z h, ct.length = p.lambda / 4 → Within (-p.gamma1) p.gamma1 z → weight h ≤ p.omega →
    (sigEncode p ct z h).length = p.sigLen ∧ sigDecode p (sigEncode p ct z h) = (ct, z, some h)
/-- A public key and a signature that decode have one encoding alone, which strong unforgeability needs. A decoded hint has
at most omega ones. -/
def Canonical : Prop := ∀ p, Stock p →
  (∀ pk, pk.length = p.pkLen → pkEncode p (pkDecode p pk).1 (pkDecode p pk).2 = pk) ∧
  ∀ sig ct z h, sig.length = p.sigLen → sigDecode p sig = (ct, z, some h) → sigEncode p ct z h = sig ∧ weight h ≤ p.omega

/-! ## Ranges of the samplers -/

/-- A challenge has tau coefficients of size 1 and no other, key parts have size at most eta, and a nonce lies in
(-gamma1, gamma1]. -/
def Ranges : Prop := ∀ p, Stock p → ∀ X b (rho : Bytes),
  (∀ ch : R, ch ∈ sampleInBall p X b rho → (∀ j : Fin 256, ch[j].natAbs ≤ 1) ∧ ∑ j : Fin 256, ch[j].natAbs = p.tau) ∧
  (∀ s ∈ expandS p X b rho, norm s.1 ≤ p.eta ∧ norm s.2 ≤ p.eta) ∧
  ∀ kappa, Within (-p.gamma1) p.gamma1 (expandMask p X rho kappa)

/-! ## Correctness -/

/-- pk and sk are as lines 3 and 5 to 10 of Algorithm 6 make them from rho, and from any s1 and s2 in range (line 4, ExpandS,
is not required). -/
def Paired (p : Params) (X : Xof) (b : Bound) (pk sk : Bytes) : Prop :=
  let s := skDecode p sk
  ∃ A ∈ expandA p X b s.rho, norm s.s1 ≤ p.eta ∧ norm s.s2 ≤ p.eta ∧
    let t := add ((matrixVectorNTT A ((modq s.s1).map ntt)).map intt) (modq s.s2)
    s.t0 = t.map (·.map fun r => (power2Round r).2) ∧ pk = pkEncode p s.rho (t.map (·.map fun r => (power2Round r).1)) ∧
      s.tr = X.h pk 64
/-- KeyGen gives paired keys of Table 2's lengths, and Verify accepts each signature that Sign gives under a paired key, in each form, under one
bound b for both. This is correctness where Sign returns; it says nothing on how often Sign passes its bound (a signer
with b.tries = 0 meets it). No claim gives the rate at which an attempt passes: the designers' figure for its test on the low bits of w - c s2
is heuristic (Dilithium specification 3.1, section 3.4); proofs/exact-tests.md bounds the rate for ML-DSA-65, with uniform matrix and nonce. -/
def Correct : Prop := ∀ p, Stock p → ∀ X b pk sk,
  (∀ xi, keyGen p X b xi = some (pk, sk) → pk.length = p.pkLen ∧ sk.length = p.skLen ∧ Paired p X b pk sk) ∧
  (sk.length = p.skLen → Paired p X b pk sk → ∀ M rnd ctx oid s,
    (signMu p X b sk M rnd = some s → verifyMu p X b pk M s = some true) ∧
    (signInternal p X b sk M rnd = some s → verifyInternal p X b pk M s = some true) ∧
    (sign p X b sk M ctx rnd = some (some s) → verify p X b pk M s ctx = some (some true)) ∧
    (hashSign p X b sk ctx oid M rnd = some (some s) → hashVerify p X b pk s ctx oid M = some (some true)))

/-! ## What the verifier checks, and what a threshold signer must deliver -/

variable (p : Params)
/-- The vector A z - c t1 2^d, from which Verify recovers the high bits of the commitment. -/
def approximation (A : Vector (Vector Rq p.l) p.k) (z : Vector R p.l) (c : R) (t1 : Vector R p.k) : Vector Rq p.k :=
  sub (matrixVector (untransform A) (modq z)) ((modq (t1.map (·.map (· * 2 ^ d)))).map (ringProduct (toRq c)))
/-- Verify in the terms of the ring, where ExpandA and SampleInBall end within b. It accepts exactly if the lengths fit, the
hint decodes, z is short and the hash of mu and UseHint(h, A z - c t1 2^d) is the commitment hash. -/
def Checks : Prop := ∀ p X b pk mu sig A c, A ∈ expandA p X b (pkDecode p pk).1 → c ∈ sampleInBall p X b (sigDecode p sig).1 →
  ∃ v, verifyMu p X b pk mu sig = some v ∧ (v = true ↔ pk.length = p.pkLen ∧ sig.length = p.sigLen ∧
    ∃ ct z h, sigDecode p sig = (ct, z, some h) ∧ norm z < p.gamma1 - p.beta ∧ ct = X.h (mu ++ w1Encode p
      (Vector.zipWith (Vector.zipWith (useHint p)) h (approximation p A z c (pkDecode p pk).2))) (p.lambda / 4))
end Fips204
