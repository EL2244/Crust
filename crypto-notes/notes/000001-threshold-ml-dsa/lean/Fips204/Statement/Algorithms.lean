import Mathlib.Data.Nat.Size
import Fips204.Statement.Keccak
import Standards.Fips204
/-!
# FIPS 204 (ML-DSA) over any hashes, with bounded loops

Note 000014 holds FIPS 204 (August 2024) with unbounded loops and with inputs of the stated lengths and ranges. Games and
code need more: hashes as streams of bytes, loops that give up, and strings that an adversary chooses. Algorithms 9 to 28 and 35 to 48 use no hash, and all but Algorithm 11 are those of note 000014 in the types of this note.
Algorithms 1 to 8 and 29 to 34 are written over two functions H and G and a bound on each loop, and Algorithm 7 is cut
into one attempt, the loop and the rest. They agree with note 000014 (Fips204.Statement.Standard).

The modulus q, the field Fq, Bytes and modpm (mod±) stand in Common.Basic.

**Hashes.** H and G are streams of bytes on an input, and H(x, n) is the first n bytes. Messages are whole bytes.

**Unbounded loops.** Four loops of the standard have no bound. Here they take one from a Bound, and the outer none means
that a bound was passed. The standard's function gives x where some bound gives some x, and a larger bound keeps a
result (claim Monotone). Bound.least holds the least bounds that Appendix C allows.

**Errors.** The standard's error value is none in Algorithms 14, 15, 21 and 27, some none in Algorithms 2 to 4, and false
in Algorithms 5 and 8. In Verify, a key or signature of another length gives false (sections 3.6.2 and 6.3), but a context of more than
255 bytes is tested first, as in line 1 of Algorithm 3. Where the standard restricts an input of Algorithms 15 to 28, it says nothing on
other inputs. There the second branch of an encoder gives some value, and a decoder reads missing bytes as zero and cuts
the strings that it returns to the bytes that are there.

**Left out.** The random bytes of Algorithms 1, 2 and 4 are arguments, so the error of a failed generator does not occur.
Algorithms 4 and 5 start from the identifier and the digest of the pre-hash function, and the caller owes a function
of enough strength (section 5.4). Algorithm 49 (Montgomery reduction) is used by no other algorithm. The duties of section 3.6
on randomness, on clearing values and on floating point have no place in a function on values.
-/
namespace Fips204

/-! ## Parameters (Tables 1 to 3), types and hashes -/

/-- A parameter set (Table 1), within the ranges that note 000014 asks of one. -/
structure Params where
  (tau lambda gamma1 gamma2 k l eta omega : ℕ)
  range : tau ≤ 64 ∧ 4 ∣ lambda ∧ (gamma1 = 2 ^ 17 ∨ gamma1 = 2 ^ 19) ∧ (gamma2 = (q - 1) / 88 ∨ gamma2 = (q - 1) / 32) ∧
    (eta = 2 ∨ eta = 4) ∧ 0 < omega ∧ omega < 256
abbrev ml44 : Params := ⟨39, 128, 2 ^ 17, (q - 1) / 88, 4, 4, 2, 80, by decide⟩
abbrev ml65 : Params := ⟨49, 192, 2 ^ 19, (q - 1) / 32, 6, 5, 4, 55, by decide⟩
abbrev ml87 : Params := ⟨60, 256, 2 ^ 19, (q - 1) / 32, 8, 7, 2, 75, by decide⟩
/-- The same numbers as a parameter set of note 000014. -/
@[reducible] def Params.set (p : Params) : Standards.Fips204.ParameterSet :=
  ⟨p.tau, p.lambda, p.gamma1, p.gamma2, p.k, p.l, p.eta, p.omega, p.range⟩
def d : ℕ := 13
def Params.beta (p : Params) : ℕ := p.tau * p.eta
/-- The number of binary digits of a. -/
def bitlen (a : ℕ) : ℕ := a.size
/-- The lengths of keys and signatures in bytes (Table 2). -/
def Params.pkLen (p : Params) : ℕ := 32 + 32 * p.k * (bitlen (q - 1) - d)
def Params.skLen (p : Params) : ℕ := 32 + 32 + 64 + 32 * ((p.l + p.k) * bitlen (2 * p.eta) + d * p.k)
def Params.sigLen (p : Params) : ℕ := p.lambda / 4 + p.l * 32 * (1 + bitlen (p.gamma1 - 1)) + p.omega + p.k
/-- Elements of R, of R_q or T_q, and of R_2, by their 256 coefficients. -/
abbrev R := Vector ℤ 256
abbrev Rq := Vector Fq 256
abbrev R2 := Vector Bool 256
abbrev Bits := List Bool
/-- The two extendable-output functions. Byte i of H on the input x is H x i. -/
structure Xof where (H G : Bytes → ℕ → Fin 256)
/-- H(x, n). -/
def Xof.h (X : Xof) (x : Bytes) (n : ℕ) : Bytes := List.ofFn fun i : Fin n => X.H x i
/-- The bytes that SampleInBall and RejBoundedPoly may read, and the turns of RejNTTPoly's and Sign_internal's loops. -/
structure Bound where (ball bounded ntt tries : ℕ)
/-- The least bounds that Appendix C allows (Table 3). SampleInBall's bound counts bytes; Table 3's separate limit of 121
turns of its inner loop is left out. -/
def Bound.least : Bound := ⟨221, 481, 298, 814⟩
variable (p : Params) (X : Xof) (b : Bound) {n : ℕ} {α : Type}
def toRq (w : R) : Rq := w.map Int.cast
def modq (v : Vector R n) : Vector Rq n := v.map toRq
/-- v mod± q. -/
def centre (v : Vector Rq n) : Vector R n := v.map (·.map fun x => modpm x.val q)
/-- The infinity norm on R^n. On R_q^n it is that of centre v. -/
def norm (v : Vector R n) : ℕ := v.foldl (fun m w => w.foldl (fun m x => max m x.natAbs) m) 0
def add (v w : Vector Rq n) : Vector Rq n := Vector.zipWith (Vector.zipWith (· + ·)) v w
def sub (v w : Vector Rq n) : Vector Rq n := Vector.zipWith (Vector.zipWith (· - ·)) v w
def neg (v : Vector Rq n) : Vector Rq n := v.map (·.map (-·))

/-- A list as a vector of its own length, and a string as n bytes of note 000014: bytes that are missing read as zero. -/
def Adapt.whole (y : List α) : Vector α y.length := ⟨y.toArray, rfl⟩
def Adapt.fit (n : ℕ) (x : Bytes) : Vector Standards.Byte n :=
  Standards.first n (bytesOut x ++ .replicate n 0) (by simp)

section
open Adapt
open Standards.Fips204 hiding q d bitlen R Rq

/-! ## Conversion between data types (7.1) -/

/-- Algorithm 9. -/
@[irreducible] def integerToBits (x α : ℕ) : Bits := (IntegerToBits x α).toList
/-- Algorithm 10, on all of y. -/
@[irreducible] def bitsToInteger (y : Bits) : ℕ := BitsToInteger (whole y)
/-- x in α bytes, low end first. This is Algorithm 11 (Fips204.Statement.Standard), in a form in which the kernel writes
out long strings. -/
def integerToBytes (x α : ℕ) : Bytes := (List.range α).map fun i => .ofNat 256 (x / 256 ^ i)
/-- Algorithm 12. -/
@[irreducible] def bitsToBytes (y : Bits) : Bytes := bytesIn (BitsToBytes (whole y)).toList
/-- Algorithm 13. -/
@[irreducible] def bytesToBits (z : Bytes) : Bits := (BytesToBits (bytesOut z)).toList
/-- Algorithm 14. -/
@[irreducible] def coeffFromThreeBytes (b0 b1 b2 : Fin 256) : Option Fq :=
  CoeffFromThreeBytes (.ofFin b0) (.ofFin b1) (.ofFin b2)
/-- Algorithm 15. -/
@[irreducible] def coeffFromHalfByte (x : ℕ) : Option ℤ :=
  if h : x < 16 then (@CoeffFromHalfByte p.set ⟨x, h⟩).map (·.val) else none
/-- Algorithm 16. -/
@[irreducible] def simpleBitPack (w : R) (y : ℕ) : Bytes := Seal.wrap <|
  if h : 0 < y ∧ Within 0 y w then bytesIn (SimpleBitPack w y h.2).toList
  else bitsToBytes (w.toList.flatMap fun x => integerToBits x.toNat (bitlen y))
/-- Algorithm 17. -/
@[irreducible] def bitPack (w : R) (a y : ℕ) : Bytes := Seal.wrap <|
  if h : 0 < a + y ∧ Within (-a) y w then bytesIn (BitPack w a y h.2).toList
  else bitsToBytes (w.toList.flatMap fun x : ℤ => integerToBits (y - x).toNat (bitlen (a + y)))
/-- Algorithm 18. -/
@[irreducible] def simpleBitUnpack (v : Bytes) (y : ℕ) : R := Seal.wrap <|
  if 0 < y then SimpleBitUnpack y (fit _ v) else .replicate _ 0
/-- Algorithm 19. -/
@[irreducible] def bitUnpack (v : Bytes) (a y : ℕ) : R := Seal.wrap <|
  if 0 < a + y then BitUnpack a y (fit _ v) else .replicate _ 0
/-- Algorithm 20. -/
@[irreducible] def hintBitPack (h : Vector R2 p.k) : Bytes := Seal.wrap <|
  if w : ones h ≤ p.omega then bytesIn (@HintBitPack p.set h w).toList else List.replicate (p.omega + p.k) 0
/-- Algorithm 21, where none is ⊥. -/
@[irreducible] def hintBitUnpack (y : Bytes) : Option (Vector R2 p.k) := Seal.wrap <| @HintBitUnpack p.set (fit _ y)

/-! ## Encodings of keys and signatures (7.2) -/

/-- Algorithm 22. -/
@[irreducible] def pkEncode (rho : Bytes) (t1 : Vector R p.k) : Bytes := Seal.wrap <|
  if h : rho.length = 32 ∧ ∀ i : Fin p.k, Within 0 (1023 : ℕ) t1[i] then bytesIn (@Standards.Fips204.pkEncode p.set (fit _ rho) t1 h.2).toList
  else rho ++ t1.toList.flatMap fun w => simpleBitPack w 1023
/-- Algorithm 23. -/
@[irreducible] def pkDecode (pk : Bytes) : Bytes × Vector R p.k := Seal.wrap <|
  let x := @Standards.Fips204.pkDecode p.set (fit _ pk)
  if pk.length < 32 then (pk, x.2) else (bytesIn x.1.toList, x.2)
/-- A decoded secret key. -/
structure Secret where (rho K tr : Bytes) (s1 : Vector R p.l) (s2 t0 : Vector R p.k)
/-- Algorithm 24. -/
@[irreducible] def skEncode (s : Secret p) : Bytes := Seal.wrap <|
  if h : (s.rho.length = 32 ∧ s.K.length = 32 ∧ s.tr.length = 64) ∧ (∀ i : Fin p.l, Within (-p.eta) p.eta s.s1[i]) ∧
      (∀ i : Fin p.k, Within (-p.eta) p.eta s.s2[i]) ∧ ∀ i : Fin p.k, Within (-4095) 4096 s.t0[i] then
    bytesIn (@Standards.Fips204.skEncode p.set (fit _ s.rho) (fit _ s.K) (fit _ s.tr) s.s1 s.s2 s.t0 h.2).toList
  else s.rho ++ s.K ++ s.tr ++ s.s1.toList.flatMap (bitPack · p.eta p.eta) ++ s.s2.toList.flatMap (bitPack · p.eta p.eta) ++
    s.t0.toList.flatMap (bitPack · 4095 4096)
/-- Algorithm 25. -/
@[irreducible] def skDecode (sk : Bytes) : Secret p := Seal.wrap <|
  let x := @Standards.Fips204.skDecode p.set (fit _ sk)
  let s : Secret p := ⟨bytesIn x.1.toList, bytesIn x.2.1.toList, bytesIn x.2.2.1.toList, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  if sk.length < 128 then { s with rho := sk.take 32, K := part sk 32 32, tr := part sk 64 64 } else s
/-- Algorithm 26. -/
@[irreducible] def sigEncode (ct : Bytes) (z : Vector R p.l) (h : Vector R2 p.k) : Bytes := Seal.wrap <|
  if v : ct.length = p.lambda / 4 ∧ (∀ i : Fin p.l, Within (-(p.gamma1 - 1 : ℕ)) p.gamma1 z[i]) ∧ ones h ≤ p.omega then
    bytesIn (@Standards.Fips204.sigEncode p.set (fit _ ct) z h v.2).toList
  else ct ++ z.toList.flatMap (bitPack · (p.gamma1 - 1) p.gamma1) ++ hintBitPack p h
/-- Algorithm 27. -/
@[irreducible] def sigDecode (sig : Bytes) : Bytes × Vector R p.l × Option (Vector R2 p.k) := Seal.wrap <|
  let x := @Standards.Fips204.sigDecode p.set (fit _ sig)
  if sig.length < p.lambda / 4 then (sig, x.2) else (bytesIn x.1.toList, x.2)
/-- Algorithm 28. -/
@[irreducible] def w1Encode (w1 : Vector R p.k) : Bytes := Seal.wrap <|
  if h : ∀ i : Fin p.k, Within 0 ((q - 1) / (2 * p.gamma2) - 1 : ℕ) w1[i] then
    bytesIn (@Standards.Fips204.w1Encode p.set w1 h).toList
  else w1.toList.flatMap (simpleBitPack · ((q - 1) / (2 * p.gamma2) - 1))

/-! ## High-order and low-order bits and hints (7.4) -/

/-- Algorithm 35. -/
@[irreducible] def power2Round (r : Fq) : ℤ × ℤ := Power2Round r
/-- Algorithm 36. -/
@[irreducible] def decompose (r : Fq) : ℤ × ℤ := @Decompose p.set r
/-- Algorithm 37. -/
@[irreducible] def highBits (r : Fq) : ℤ := @HighBits p.set r
/-- Algorithm 38. -/
@[irreducible] def lowBits (r : Fq) : ℤ := @LowBits p.set r
/-- Algorithm 39. -/
@[irreducible] def makeHint (z r : Fq) : Bool := @MakeHint p.set z r
/-- Algorithm 40. -/
@[irreducible] def useHint (h : Bool) (r : Fq) : ℤ := @UseHint p.set h r

/-! ## NTT and arithmetic under it (7.5 and 7.6) -/

/-- Algorithm 43. -/
@[irreducible] def bitRev8 (m : ℕ) : ℕ := BitRev8 (.ofNat 256 m)
/-- Algorithm 41. -/
@[irreducible] def ntt (w : Rq) : Rq := Seal.wrap <| NTT w
/-- Algorithm 42. -/
@[irreducible] def intt (w : Rq) : Rq := Seal.wrap <| NTTinv w
/-- Algorithm 44. -/
@[irreducible] def addNTT (a c : Rq) : Rq := Seal.wrap <| AddNTT a c
/-- Algorithm 45. -/
@[irreducible] def multiplyNTT (a c : Rq) : Rq := Seal.wrap <| MultiplyNTT a c
/-- Algorithm 46. -/
@[irreducible] def addVectorNTT (v w : Vector Rq n) : Vector Rq n := Seal.wrap <| AddVectorNTT v w
/-- Algorithm 47. -/
@[irreducible] def scalarVectorNTT (c : Rq) (v : Vector Rq n) : Vector Rq n := Seal.wrap <| ScalarVectorNTT c v
/-- Algorithm 48. -/
@[irreducible] def matrixVectorNTT {k l : ℕ} (M : Vector (Vector Rq l) k) (v : Vector Rq l) : Vector Rq k := Seal.wrap <|
  MatrixVectorNTT M v
end

/-! ## Pseudorandom sampling (7.3) -/

/-- Algorithm 29. Each byte j after the first 8 is dropped if j > i, and else takes the turn i of the for loop. Bytes after
the last turn are dropped. -/
def sampleInBall (rho : Bytes) : Option R := Id.run do
  let h := bytesToBits (X.h rho 8)
  let mut c : R := .replicate _ 0
  let mut i := 256 - p.tau
  for j in (X.h rho b.ball).drop 8 do
    if i < 256 ∧ j.val ≤ i then
      c := c.setIfInBounds i (c.get j)
      c := c.set j (if h.getD (i + p.tau - 256) false then -1 else 1)
      i := i + 1
  return if i = 256 then some c else none
/-- The first 256 values of a, if it has as many. -/
def first256 [Inhabited α] (a : List α) : Option (Vector α 256) :=
  if 256 ≤ a.length then some (Vector.ofFn fun j => a.getD j default) else none
/-- Algorithm 30: the values other than ⊥, in order. -/
def rejNTTPoly (rho : Bytes) : Option Rq :=
  first256 ((List.range b.ntt).filterMap fun t => coeffFromThreeBytes (X.G rho (3 * t)) (X.G rho (3 * t + 1)) (X.G rho (3 * t + 2)))
/-- Algorithm 31: the values other than ⊥, in order, the low half of a byte first. Each turn reads one new byte. -/
def rejBoundedPoly (rho : Bytes) : Option R :=
  first256 ((X.h rho b.bounded).flatMap fun z => [z.val % 16, z.val / 16].filterMap (coeffFromHalfByte p))
/-- The values of f, if none passed its bound. -/
def every [Inhabited α] (f : Fin n → Option α) : Option (Vector α n) :=
  let v := Vector.ofFn f
  if v.all (·.isSome) then some (v.map (·.getD default)) else none
/-- Algorithm 32. -/
def expandA (rho : Bytes) : Option (Vector (Vector Rq p.l) p.k) :=
  every fun r => every fun s => rejNTTPoly X b (rho ++ integerToBytes s 1 ++ integerToBytes r 1)
/-- Algorithm 33. -/
def expandS (rho : Bytes) : Option (Vector R p.l × Vector R p.k) := do
  let s1 ← every fun r : Fin p.l => rejBoundedPoly p X b (rho ++ integerToBytes r 2)
  let s2 ← every fun r : Fin p.k => rejBoundedPoly p X b (rho ++ integerToBytes (r + p.l) 2)
  return (s1, s2)
/-- Algorithm 34. -/
def expandMask (rho : Bytes) (mu : ℕ) : Vector R p.l :=
  let c := 1 + bitlen (p.gamma1 - 1)
  Vector.ofFn fun r => bitUnpack (X.h (rho ++ integerToBytes (mu + r) 2) (32 * c)) (p.gamma1 - 1) p.gamma1

/-! ## The internal functions (section 6) -/

/-- Algorithm 6. -/
def keyGenInternal (xi : Bytes) : Option (Bytes × Bytes) := do
  let x := X.h (xi ++ integerToBytes p.k 1 ++ integerToBytes p.l 1) 128
  let (rho, rho', K) := (part x 0 32, part x 32 64, part x 96 32)
  let A ← expandA p X b rho
  let (s1, s2) ← expandS p X b rho'
  let t := add ((matrixVectorNTT A ((modq s1).map ntt)).map intt) (modq s2)
  let (t1, t0) := (t.map (·.map fun r => (power2Round r).1), t.map (·.map fun r => (power2Round r).2))
  let pk := pkEncode p rho t1
  let tr := X.h pk 64
  return (pk, skEncode p ⟨rho, K, tr, s1, s2, t0⟩)
/-- Lines 11 to 30 of Algorithm 7, where some none is (z, h) = ⊥. -/
def attempt (A : Vector (Vector Rq p.l) p.k) (s1 : Vector Rq p.l) (s2 t0 : Vector Rq p.k) (mu rho'' : Bytes) (kappa : ℕ) :
    Option (Option (Bytes × Vector Rq p.l × Vector R2 p.k)) := do
  let y := modq (expandMask p X rho'' kappa)
  let w := (matrixVectorNTT A (y.map ntt)).map intt
  let w1 := w.map (·.map (highBits p))
  let ct := X.h (mu ++ w1Encode p w1) (p.lambda / 4)
  let c ← sampleInBall p X b ct
  let c := ntt (toRq c)
  let cs1 := (scalarVectorNTT c s1).map intt
  let cs2 := (scalarVectorNTT c s2).map intt
  let z := add y cs1
  let r0 := (sub w cs2).map (·.map (lowBits p))
  if norm (centre z) ≥ p.gamma1 - p.beta ∨ norm r0 ≥ p.gamma2 - p.beta then return none
  let ct0 := (scalarVectorNTT c t0).map intt
  let h := Vector.zipWith (Vector.zipWith (makeHint p)) (neg ct0) (add (sub w cs2) ct0)
  if norm (centre ct0) ≥ p.gamma2 ∨ (h.toList.map (·.count true)).sum > p.omega then return none
  return some (ct, z, h)
/-- The while loop of Algorithm 7, for at most n turns. -/
def attempts (try' : ℕ → Option (Option α)) : (n kappa : ℕ) → Option α
  | 0, _ => none
  | n + 1, kappa => do
    match ← try' kappa with
    | some a => return a
    | none => attempts try' n (kappa + p.l)
/-- Algorithm 7 from the message representative mu, which line 6 allows another module to compute. -/
def signMu (sk mu rnd : Bytes) : Option Bytes := do
  let s := skDecode p sk
  let (s1, s2, t0) := ((modq s.s1).map ntt, (modq s.s2).map ntt, (modq s.t0).map ntt)
  let A ← expandA p X b s.rho
  let rho'' := X.h (s.K ++ rnd ++ mu) 64
  let (ct, z, h) ← attempts p (attempt p X b A s1 s2 t0 mu rho'') b.tries 0
  return sigEncode p ct (centre z) h
/-- Algorithm 7. -/
def signInternal (sk M' rnd : Bytes) : Option Bytes := signMu p X b sk (X.h ((skDecode p sk).tr ++ M') 64) rnd
/-- Algorithm 8 from the message representative mu, which line 7 allows another module to compute. The length of mu is not tested. Keys and signatures of another length
give false. -/
def verifyMu (pk mu sig : Bytes) : Option Bool := do
  if pk.length ≠ p.pkLen ∨ sig.length ≠ p.sigLen then return false
  let (rho, t1) := pkDecode p pk
  let (ct, z, h) := sigDecode p sig
  let some h := h | return false
  let A ← expandA p X b rho
  let c ← sampleInBall p X b ct
  let w := (sub (matrixVectorNTT A ((modq z).map ntt))
    (scalarVectorNTT (ntt (toRq c)) ((modq (t1.map (·.map (· * 2 ^ d)))).map ntt))).map intt
  let w1 := Vector.zipWith (Vector.zipWith (useHint p)) h w
  let ct' := X.h (mu ++ w1Encode p w1) (p.lambda / 4)
  return norm z < p.gamma1 - p.beta ∧ ct = ct'
/-- Algorithm 8. -/
def verifyInternal (pk M' sig : Bytes) : Option Bool := verifyMu p X b pk (X.h (X.h pk 64 ++ M') 64) sig

/-! ## The external functions (section 5) -/

/-- Algorithm 1, on the seed xi. -/
def keyGen (xi : Bytes) : Option (Bytes × Bytes) := keyGenInternal p X b xi
/-- Algorithm 2. -/
def sign (sk M ctx rnd : Bytes) : Option (Option Bytes) :=
  if ctx.length > 255 then some none else
  some <$> signInternal p X b sk (integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ M) rnd
/-- Algorithm 3. -/
def verify (pk M sig ctx : Bytes) : Option (Option Bool) :=
  if ctx.length > 255 then some none else
  some <$> verifyInternal p X b pk (integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ M) sig
/-- The DER encoding of the object identifier 2.16.840.1.101.3.4.2.n of a pre-hash function, tag first, for n below 128. The values of n are
1, 2, 3 and 4 for SHA-256, SHA-384, SHA-512 and SHA-224, 5 and 6 for SHA-512/224 and SHA-512/256, 7 to 10 for SHA3-224 to
SHA3-512, and 11 and 12 for SHAKE128 and SHAKE256. -/
def hashOid (n : Fin 256) : Bytes := [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, n]
/-- Algorithm 4, from the identifier and the digest of the pre-hash function. -/
def hashSign (sk ctx oid digest rnd : Bytes) : Option (Option Bytes) :=
  if ctx.length > 255 then some none else
  some <$> signInternal p X b sk (integerToBytes 1 1 ++ integerToBytes ctx.length 1 ++ ctx ++ oid ++ digest) rnd
/-- Algorithm 5, from the identifier and the digest of the pre-hash function. -/
def hashVerify (pk sig ctx oid digest : Bytes) : Option (Option Bool) :=
  if ctx.length > 255 then some (some false) else
  some <$> verifyInternal p X b pk (integerToBytes 1 1 ++ integerToBytes ctx.length 1 ++ ctx ++ oid ++ digest) sig

/-! ## The real hashes (section 3.7) -/

/-- H is SHAKE256 and G is SHAKE128. -/
def real : Xof := ⟨Keccak.shake256, Keccak.shake128⟩

end Fips204
