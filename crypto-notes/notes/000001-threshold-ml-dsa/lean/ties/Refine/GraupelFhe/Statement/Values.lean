import Graupel.Statement.Setup
import Rust.GraupelFhe.Funs
/-!
# The crate graupel-fhe: Rust values as values of the model

An element of RQ is held modulo each of the six primes of Q, as six limbs of words, either by its coefficients
(residues) or by its values at roots of unity (slots). A value modulo Q that a party rounds is held as a fraction of
Q in 128 bits.
-/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

/-- A vector of words. -/
abbrev Words := zeroize.Zeroizing (alloc.vec.Vec U32)
/-- Prime i: the six primes of Q, and then the two special primes of the lock rows. -/
def prime (i : ℕ) : ℕ := lockPrimes.getD i 1

/-! ## Residues -/

/-- The words v hold n values x modulo Q, limb after limb: word k of limb i is x k modulo prime i. -/
def Limbs (n : ℕ) (v : List U32) (x : ℕ → ZQ) : Prop :=
  v.length = 6 * n ∧ ∀ i < 6, ∀ k < n, v[n * i + k]!.val = (x k).val % prime i
/-- The words v are count groups of six limbs of n words, each below the prime of its limb. -/
def Reduced (count n : ℕ) (v : List U32) : Prop :=
  v.length = count * (6 * n) ∧ ∀ k < v.length, v[k]!.val < prime (k / n % 6)
/-- The six words k hold one value modulo Q. -/
def Scalar (k : Array U64 6#usize) (κ : ZQ) : Prop := ∀ i < 6, k.val[i]!.val % prime i = κ.val % prime i
/-- Coefficient k of an element, or 0 past the last one. -/
def coefficient (y : RQ) (k : ℕ) : ZQ := if h : k < 60 * 256 then coefficients y ⟨k, h⟩ else 0
/-- The element whose first n coefficients are x, and whose others are 0. -/
def ofFirst (n : ℕ) (x : ℕ → ZQ) : RQ := coefficients.symm fun k => if k.val < n then x k else 0

/-! ## Slots -/

/-- A root of unity of order 512 · 5 · 7 · 11 modulo prime i. -/
def root (i : ℕ) : ZMod (prime i) :=
  (([184499015, 174522193, 105501982, 209408377, 623238, 196739033, 875733080, 623396308].getD i 1 : ℕ) : ZMod (prime i))
/-- The eight bits of j in reverse order. -/
def reverse8 (j : ℕ) : ℕ := (BitVec.ofNat 8 j).reverse.toNat
/-- The value of an element with the coefficients c where X, ζ₇ and ζ₁₁ take the values x, z and u. -/
def valueAt {S : Type} [CommRing S] (x z u : S) (c : ℕ → S) : S :=
  ∑ k ∈ range (60 * 256), c k * (x ^ (k % 256) * z ^ 3 ^ (k / 2560) * u ^ 2 ^ (k / 256 % 10))
/-- Slot s = 256 (10 a + b) + j modulo prime i: the value at X = ψ ^ (2 reverse8 j + 1), ζ₇ = ω₇ ^ 3 ^ a and
ζ₁₁ = ω₁₁ ^ 2 ^ b, where ψ, ω₇ and ω₁₁ are the powers of the root that have the orders 512, 7 and 11. -/
def slotOf (i s : ℕ) (c : ℕ → ZMod (prime i)) : ZMod (prime i) :=
  valueAt ((root i ^ 385) ^ (2 * reverse8 (s % 256) + 1)) ((root i ^ 28160) ^ 3 ^ (s / 2560))
    ((root i ^ 17920) ^ 2 ^ (s / 256 % 10)) c
/-- The words v hold the element y in slots, each times the Montgomery factor 2 ^ 32. -/
def Slots (v : List U32) (y : RQ) : Prop :=
  v.length = 6 * 15360 ∧ ∀ i < 6, ∀ s < 15360,
    v[15360 * i + s]!.val = (2 ^ 32 * slotOf i s fun k => ((coefficient y k).val : ℕ)).val
/-- Both halves of a ciphertext, in slots. -/
def HoldsCiphertext (c : opening.Ciphertext) (ct : Graupel.Ciphertext) : Prop :=
  Slots c.c0.val.val ct.1 ∧ Slots c.c1.val.val ct.2
/-- The half c1 of a ciphertext, and the half c0 if first is set. -/
def HoldsHalves (first : Bool) (c : opening.Ciphertext) (ct : Graupel.Ciphertext) : Prop :=
  (first → Slots c.c0.val.val ct.1) ∧ Slots c.c1.val.val ct.2
/-- The tables of the ring are those that Ring::new forms. -/
def IsRing (r : opening.Ring) : Prop := opening.Ring.new = .ok r

/-! ## Fractions -/

/-- y / p in units of 2 ^ -128, a little over one unit low at most, as the code forms it from two constants. -/
def partFraction (p y : ℕ) : ℕ :=
  y * ((2 ^ 128 - 1) / p) + y * (((2 ^ 128 - 1) % p + 1) * 2 ^ 64 / p) / 2 ^ 64
/-- x / Q modulo 1 in units of 2 ^ -128, up to seven units low: the sum over the primes p of y / p, where y is x (Q / p)⁻¹
modulo p. -/
def fraction (x : ZQ) : ℕ :=
  (∑ i ∈ range 6, partFraction (prime i) (x.val * inverseMod (Q / prime i) (prime i) % prime i)) % 2 ^ 128
/-- The words v hold n values x as fractions of Q. -/
def Fractions (n : ℕ) (v : List U128) (x : ℕ → ZQ) : Prop := v.length = n ∧ ∀ k < n, v[k]!.val = fraction (x k)

/-! ## The matrices of the lock -/

/-- 960 values as four polynomials of 240 coefficients. -/
def columnsOf (x : ℕ → ZQ) : Common.Vec 4 ZQ := fun i => if i.val % 256 < 240 then x (240 * (i / 256) + i % 256) else 0
/-- The value m multiplies as the matrix A does, which has a row of four polynomials for each row and key: on one vector
of 960 values for each key, multiply_columns returns the sums of products as fractions, 256 for each row. -/
def Multiplies (r : opening.Ring) (m : opening.Multipliers) (rows keys : ℕ) (A : ℕ → ℕ → LockRow ZQ) : Prop :=
  ∀ (v : Slice Words) (x : ℕ → ℕ → ZQ), v.val.length = keys → (∀ k, ∀ h : k < v.val.length, Limbs 960 v.val[k].val.val (x k)) →
    opening.Ring.multiply_columns r m v ⦃ out => Fractions (256 * rows) out.val.val fun π =>
      ∑ k ∈ range keys, lockDot (A (π / 256) k) (columnsOf (x k)) (Fin.ofNat 256 π) ⦄
/-! ## The lock rows and the nonce ciphertexts -/

/-- The words v hold the coefficients of the 20 lock rows of the table modulo the eight primes, by row, half and prime. -/
def LockRows (v : List U32) (T : Table) : Prop :=
  v.length = 20 * 2 * 8 * 15360 ∧ ∀ (r : Fin 20) (h : Fin 2), ∀ i < 8, ∀ k : Fin 15360,
    (v[15360 * (8 * (2 * r.val + h.val) + i) + k.val]!.val : ℤ) =
      LockRing.centred ((if h = 0 then T.bodiesOk else T.halvesOk).2.2.2 r) k % prime i
/-- The lock is the one that Lock::from_rows forms from the lock rows of the table. -/
def IsLock (l : lock.Lock) (T : Table) : Prop := ∃ rows, LockRows rows.val T ∧ lock.Lock.from_rows rows = .ok l
/-- The words v hold in slots the element of the main ring whose part at ζ₅ ^ 2 ^ b is y b. Part a of a limb holds the
values at ζ₅ = ω₅ ^ 2 ^ a, where ω₅ is the power of the root that has the order 5. -/
def MainSlots (v : List U32) (y : Fin 4 → RQ) : Prop :=
  v.length = 6 * 61440 ∧ ∀ i < 6, ∀ a < 4, ∀ s < 15360, v[61440 * i + 15360 * a + s]!.val =
    (2 ^ 32 * ∑ b : Fin 4, (root i ^ 39424) ^ 2 ^ (a + b.val) * slotOf i s fun k => ((coefficient (y b) k).val : ℕ)).val
/-- The words v hold two ciphertexts of the main ring, by ciphertext and half. Ciphertext c has the parts ct (4 c + b). -/
def HoldsNonces (v : List U32) (ct : Fin 8 → Graupel.Ciphertext) : Prop :=
  v.length = 4 * (6 * 61440) ∧ ∀ c : Fin 2,
    MainSlots ((v.drop (2 * c.val * (6 * 61440))).take (6 * 61440)) (fun b => (ct ⟨4 * c.val + b.val, by omega⟩).1) ∧
    MainSlots ((v.drop ((2 * c.val + 1) * (6 * 61440))).take (6 * 61440)) fun b => (ct ⟨4 * c.val + b.val, by omega⟩).2
/-- The read-outs are those that NonceReader::new forms. -/
def IsReader (n : nonce.NonceReader) : Prop := nonce.NonceReader.new = .ok n
/-- Value m of the nonces of a block, attempt after attempt, read from eight phases. -/
def nonceAt (y : Fin 8 → RQ) (m : ℕ) : ZQ := readNonce (Fin.ofNat 7 (m / 2816)) y (Fin.ofNat _ m)

end Refine.GraupelFhe
