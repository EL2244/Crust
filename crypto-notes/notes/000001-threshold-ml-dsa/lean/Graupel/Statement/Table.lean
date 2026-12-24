import Graupel.Proof.Ring
import Graupel.Statement.Plain
import Graupel.Statement.Lock
import Mathlib.Algebra.QuadraticAlgebra.Basic
/-! # Graupel: the public table of ciphertexts

The dealer publishes a table of ring-LWE rows under two secrets. Under the evaluation key sk, in `RingSk` modulo the
products of primes of the chain, the rows encrypt sk², images of sk under automorphisms, the values `w_b` that seed the
generator, the conjugate of the signing key times public factors (the five key rows, whose payload does not read sk),
and Γ; these let a party evaluate the generator, the nonce and the rejection test homomorphically. Under the opening key
ok, the rows encrypt sk in `RingSk`, to switch from sk to ok, and in `RingOk` the key part `s₁`, zeros, and the lock
secrets g_k times 1 and times ok, which `gswProduct` uses to multiply a ciphertext by a lock secret. The last parts give
the coefficient map of `RQ`, the read-out of the nonce from eight ciphertexts, and the challenge as an element of `RQ`.

The secrets and errors are drawn here without the bounds of Table 4 of specs/graupel.md, which draws a value again
when it falls outside its bound. Each distribution below says so. `Graupel.Model` checks some of this file's constants
against the specification. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common

/-! ## Rows of ring-LWE -/
/-- Rows of ring-LWE under one secret. All rows under the secret form one element of a finite ring `R`, the product of the
rows' rings. `into` places the secret in `R`, and `noise` is the distribution of the errors. -/
structure Rows where
  (R Sec : Type) [ring : CommRing R] [finite : Fintype R] (secret : PMF Sec) (into : Sec → R) (noise : PMF R)
attribute [instance] Rows.ring Rows.finite
/-- The halves `c₀ = -a x + e + m` of the rows with the uniform halves `a`, the secret `x` and the payloads `m`. -/
def Rows.body (T : Rows) (a : T.R) (x : T.Sec) (m : T.R) : PMF T.R := T.noise.map fun e => -(a * T.into x) + e + m

/-! ## The plaintext modulus -/
/-- An element of `ℤ[ζ₅]`, by its coordinates on `ζ₅^(2^a)` for `a < 4`. -/
abbrev Zeta5 := Fin 4 → ℤ
/-- The product in `ℤ[ζ₅]`. -/
def zeta5Mul (x y : Zeta5) : Zeta5 :=
  let grid (e : ℕ) := ∑ i, ∑ j, if (2 ^ i.val + 2 ^ j.val) % 5 = e then x i * y j else 0
  fun i => grid (2 ^ i.val % 5) - grid 0
/-- The plaintext modulus tp of the rows under sk. -/
def tp : Zeta5 := ![-9, 16, -9, 16]
/-- The image of tp under `ζ₅ ↦ ζ₅²`. -/
def tpBar : Zeta5 := ![16, -9, 16, -9]
/-- The fourth power in `ℤ[ζ₅]`. -/
def fourthPower (t : Zeta5) : Zeta5 := zeta5Mul (zeta5Mul t t) (zeta5Mul t t)
/-- Multiplies an element of `RingSk`, given by its parts, by an element of `ℤ[ζ₅]`. -/
def partsMul (t : Zeta5) (v : Parts) : Parts := fun a k => zeta5Mul t (v · k) a

/-! ## The rows that hold the signing key -/
/-- Pairs `a + bθ` modulo `P^4`, where `θ² = 7`. -/
abbrev PairRing := QuadraticAlgebra (ZMod P4) 7 0
/-- The power `ζ^e` of `ζ = (7 + θ)^(3 · 769^6 · 512)`, whose order divides 385. -/
def pairRoot (e : ℕ) : PairRing := ((⟨7, 1⟩ : PairRing) ^ (3 * 769 ^ 6 * 512)) ^ e
/-- The constant δ: the alternating sum of the parts at θ of six powers of ζ. -/
def pairDelta : ZMod P4 := ∑ i ∈ range 6, (-1) ^ i * (pairRoot (55 * 3 ^ i % 385)).im
/-- A constant of the rows that hold the signing key: `tpBar^4` paired with four powers of ζ. -/
def keyRowCofactor : ZMod P4 := ∑ i : Fin 4, fourthPower tpBar i * (pairRoot (77 * 2 ^ (i.val + 1) % 385)).re
/-- 16 divided by a product of chain primes, modulo `P^4`. -/
def keyRowFactor : ZMod P4 :=
  16 * ((chainPrime 6 * chainPrime 7 * chainPrime 8 * chainPrime 10 * chainPrime 11 *
    (chainPrime 12 * chainPrime 13) ^ 2 : ℕ) : ZMod P4)⁻¹
/-- For the last attempt of a block: the ciphertext, the slot row and the coordinate of each of its eleven polynomials. -/
def lastAttemptSource : Fin 11 → ℕ × ℕ × ℕ := ![(0, 5, 1), (0, 11, 1), (0, 17, 1), (0, 18, 0), (0, 18, 1), (0, 19, 0),
  (0, 19, 1), (1, 18, 0), (1, 18, 1), (1, 19, 0), (1, 19, 1)]
/-- The ciphertext, the slot row and the coordinate (0 for the part in 1, 1 for the part at θ) of polynomial `j` of
attempt `k`. -/
def nonceSource (k : ℕ) (j : Fin 11) : ℕ × ℕ × ℕ :=
  let x := if k < 6 then (k / 3, 6 * (k % 3) + j.val / 2, j.val % 2) else lastAttemptSource j
  (x.1, 60 + 120 * (x.2.1 / 10) + x.2.1 % 10, x.2.2)
/-- The exponents of ζ that rows `r` and `s` give. -/
def rootExponents (r s : ℕ) : List ℕ :=
  [77 * 2 ^ (r / 60 + s / 60) % 385, 55 * 3 ^ (r / 10 % 6 + s / 10 % 6) % 385, 35 * 2 ^ (r % 10 + s % 10) % 385]
/-- The integer nearest to `y / P^4`. -/
def nearestP4 (y : ℤ) : ℤ := (2 * y + P4) / (2 * P4)
/-- The factor (i, j) of the key rows at the rows `t`, `60 + t`, `120 + t` and `180 + t`. -/
def keyRowFactorAt (i : Fin 5) (j : Fin 11) (t : ℕ) : Zeta5 :=
  let x := nonceSource (if i.val < 3 then i.val else 6) j
  if 3 ≤ i.val ∧ x.1 ≠ i.val - 3 then 0 else
    let v : ZMod P4 := Q * chainPrime 7 * 40 * (if 5 ≤ j.val then 6 else 1) *
      (keyRowCofactor * keyRowFactor * 385 * (7 * pairDelta) ^ x.2.2)⁻¹
    let y : Zeta5 := fun a => (((rootExponents (60 * a.val + t) x.2.1).foldl (fun y e => y * (pairRoot (385 - e) - 1))
      (if x.2.2 = 0 then ⟨v, 0⟩ else ⟨0, v⟩)).re.val : ℕ)
    y - zeta5Mul (fourthPower tp) fun a => nearestP4 (zeta5Mul (fourthPower tpBar) y a)
/-- Polynomial `j` of the signing key: the five of `s₁` and then the six of `s₂`. -/
def keyPolynomial (s : Pair) (j : Fin 11) (k : Fin 256) : ℤ := Fin.append s.1 s.2 (finProdFinEquiv (j, k))
/-- π⁴ times payload `i` of the key rows: the sum over `j` of the factor `(i, j)` times the conjugate of polynomial `j` of the key. -/
def keyRowSum (i : Fin 5) (s : Pair) : Parts :=
  fun a k => ∑ j, keyRowFactorAt i j (k.val / 256) a * polyConj (keyPolynomial s j) (.ofNat 256 k.val)

/-! ## The rows under sk -/
/-- What a row under sk encrypts: sk², the image of sk under an automorphism, sk itself under ok (a switching key), the
seed value `w_b / tp`, key row `i` (the conjugate of the signing key times public factors, which does not read sk; see
`Graupel.Model.KeyRows`), or Γ. -/
inductive RowKind | square | moved (m : Automorphism) | switch | seed (b : Fin 3) | sbar (i : Fin 5) | gamma
  deriving DecidableEq
/-- A row: what it encrypts, how many primes of the chain its modulus has (`level`), how many special primes, and, for a
switching key, the primes at which it has a payload (`digit`). -/
structure Row where (kind : RowKind) (level special : ℕ) (digit : List ℕ)
/-- A key gives one row for each digit, which runs from its first prime to the first prime of the next digit. -/
def keyDigits (k : RowKind × ℕ × ℕ × List ℕ) : List Row :=
  (k.2.2.2.zip (k.2.2.2.tail ++ [k.2.1])).map fun d => ⟨k.1, k.2.1, k.2.2.1, (chainPrimes.take d.2).drop d.1⟩
/-- The special primes of a row. -/
def Row.specials (r : Row) : List ℕ := (chainPrimes.drop 29).take r.special
/-- The primes of a row's modulus. -/
def Row.primes (r : Row) : List ℕ := chainPrimes.take r.level ++ r.specials
/-- The modulus of a row. -/
def Row.Q (r : Row) : ℕ := r.primes.prod
instance instNeZeroRowQ (r : Row) : NeZero r.Q := ⟨List.prod_ne_zero fun h => absurd ((List.mem_append.1 h).elim
  List.mem_of_mem_take fun h => List.mem_of_mem_drop (List.mem_of_mem_take h)) (by decide)⟩
/-- The secret of the rows under sk: sk itself, and the values `w_b` of the three seed rows. -/
abbrev SkSecret := Parts × (Fin 3 → Parts)
/-- The inverse of `n` modulo `p`. -/
def inverseMod (n p : ℕ) : ℕ := ((n : ZMod p)⁻¹).val
/-- The integer nearest to `Q / m`. -/
def roundedQuotient (m : ℕ) : ℕ := (2 * Q + m) / (2 * m)
/-- The first `n` values of a vector, and then zeros. -/
def padded {n : ℕ} (v : Fin n → ℤ) : Coefficients := fun k => if h : k.val < n then v ⟨k, h⟩ else 0
/-- The gadget of a switching key at the prime `p`: the product of its special primes at the primes of its digit, and 0
at the others. -/
def Row.gadget (r : Row) (p : ℕ) : ℕ := if p ∈ r.digit then r.specials.prod else 0
/-- The payload of a row at the prime `p`. -/
def Row.limb (r : Row) (x : SkSecret) (s : Pair) (γ : Gamma) (p : ℕ) : RingSk := match r.kind with
  | .square => RingSk.element x.1 ^ 2 * r.gadget p
  | .moved m => RingSk.image m x.1 * r.gadget p
  | .switch => RingSk.element x.1 * r.gadget p
  | .seed b => -RingSk.element (partsMul tpBar (x.2 b)) * inverseMod 769 p
  | .sbar i => RingSk.element (partsMul (fourthPower tpBar) (keyRowSum i s)) * inverseMod P4 p
  | .gamma => RingSk.element (Pi.single 0 (padded γ)) * roundedQuotient P4
/-- The payload of a row: its payloads at its primes, joined by numbers that are 1 at one prime and 0 at the others. -/
def Row.payload (r : Row) (x : SkSecret) (s : Pair) (γ : Gamma) : RingSk.Mod r.Q :=
  RingSk.reduce r.Q (r.primes.map fun p => (r.Q / p * inverseMod (r.Q / p) p : ℕ) * r.limb x s γ p).sum
/-- Ternary, with 0 at chance 15/16. -/
def sparseTernary : PMF ℤ := (unif (Fin 32)).map fun i => if i = 0 then 1 else if i = 1 then -1 else 0
/-- Coefficients drawn independently from `p`. -/
def coefficientsOf (p : PMF ℤ) : PMF Coefficients := each 15360 fun _ => p
/-- Parts drawn independently from `p`. -/
def partsOf (p : PMF ℤ) : PMF Parts := each 4 fun _ => coefficientsOf p
/-- The distribution of sk, sparse and ternary, and of the seed values `w_b`, Gaussian of deviation `s`. The
specification draws again any value outside the bounds of its Table 4: on the sizes of sk at the embeddings, and on the
norm of each `w_b`. These draws do not, so a key outside those bounds may fail `Evaluator.Right`, and then counts in the
chance ε of `Evaluator.Correct`. -/
def skSecrets (s : ℝ) : PMF SkSecret := do pure (← partsOf sparseTernary, ← each 3 fun _ => partsOf (gauss s))
/-- The error of a row: Gaussian of deviation 4.53, but none for a seed row, whose phase is `w_b / tp`. The
specification's bound of 42,200 on the norm of an error is not applied, as for sk. -/
def Row.error (r : Row) : PMF Parts := match r.kind with | .seed _ => pure 0 | _ => partsOf (gauss 4.53)
/-- One value for each row of a list, in the row's ring. -/
abbrev RowValues (l : List Row) := (i : Fin l.length) → RingSk.Mod l[i].Q
/-- The errors of a list of rows. -/
def rowErrors (l : List Row) : PMF (RowValues l) :=
  (each _ fun i : Fin l.length => l[i].error).map fun e i => RingSk.reduce _ (RingSk.element (e i))

/-! ## The seed of the generator -/
/-- The field of `P²` elements `y₀ + y₁ θ`, where `θ² = 7`, as a ring. -/
abbrev FieldP2 := QuadraticAlgebra ZP 7 0
/-- An element of the field as a value of the generator's slots. -/
def FieldP2.toSlot (y : FieldP2) : SlotField := (y.re, y.im)
/-- The element `w = (7 + θ)³`. -/
def fieldW : FieldP2 := (⟨7, 1⟩ : FieldP2) ^ 3
/-- `ψ = w^385`. -/
def fieldPsi : FieldP2 := fieldW ^ 385
/-- `w^(197120 / r)`, a root of unity of order dividing `r`. -/
def fieldOmega (r : ℕ) : FieldP2 := fieldW ^ (197120 / r)
/-- The exponent of `ψ` at the index `a` of a row of slots: `5^a mod 512` on the first half, and its negative on the second. -/
def slotExponent (a : ℕ) : ℕ := if a < 128 then 5 ^ a % 512 else 512 - 5 ^ (a - 128) % 512
/-- The index of slot `t` of the orbit `o`. -/
def slotPlace (o : Fin 32) (t : Fin 8) : ℕ := 128 * (o.val / 16) + o.val % 16 + 16 * t.val
/-- The value at slot `t` of the site `j` of an element of `RingSk` with the parts `v`, modulo tp. -/
def slotValue (j : Site) (t : Fin 8) : Parts → FieldP2 :=
  partsValue (fieldOmega 5 ^ 2 ^ (1 + 2 * (j.1.val % 20 / 10))) (fieldPsi ^ slotExponent (slotPlace j.2 t))
    (fieldOmega 7 ^ 3 ^ (2 * (j.1.val / 20))) (fieldOmega 11 ^ 2 ^ (j.1.val % 20 % 10))
/-- The site and slot of the index `a` in the row `r` of slots. -/
def spotOf (r : Fin 60) (a : Fin 256) : Site × Fin 8 := ((r, ⟨16 * (a / 128) + a % 16, by omega⟩), ⟨a % 128 / 16, by omega⟩)
/-- The seed of the generator: seed row `b` at the index `a` of the row `r` of slots is the value of `w_b` there. -/
def seedOf (x : SkSecret) : GeneratorSeed := fun b r a => FieldP2.toSlot (slotValue (spotOf r a).1 (spotOf r a).2 (x.2 b))

/-- The switching keys of the table, in order: sk² (relinearisation), sk under ok, the automorphisms, as (kind, level,
special primes, first prime of each digit). -/
def switchingKeys : List (RowKind × ℕ × ℕ × List ℕ) := [
  (.square, 29, 5, [0, 5, 10, 15, 20, 25]), (.switch, 6, 2, [0, 1, 2, 3, 4, 5]),
  (.moved (449, 0, 0, 0), 29, 5, [0, 5, 10, 15, 20, 25]), (.moved (257, 2, 3, 5), 29, 5, [0, 5, 10, 15, 20, 25]),
  (.moved (1, 2, 0, 0), 9, 4, [0, 3, 6]), (.moved (5, 0, 0, 0), 29, 5, [0, 4, 8, 12, 16, 20, 25]),
  (.moved (1, 0, 0, 1), 18, 5, [0, 9]),
  (.moved (511, 0, 2, 0), 27, 5, [0, 9, 17])]
/-- The 48 rows in `RingSk`, under sk and ok: the digits of the switching keys, three seed rows, five key rows and the row of Γ. -/
def allRows : List Row := switchingKeys.flatMap keyDigits ++ (List.finRange 3).map (⟨.seed ·, 29, 0, []⟩) ++
  (List.finRange 5).map (⟨.sbar ·, 8, 0, []⟩) ++ [⟨.gamma, 6, 0, []⟩]
/-- The rows under sk. -/
def rowsUnderSk : List Row := allRows.filter (·.kind ≠ .switch)
/-- The rows of the switching key from sk to ok, which lie under ok. -/
def rowsUnderOk : List Row := allRows.filter (·.kind = .switch)

/-! ## The lock rows under ok -/
/-- The eight primes of the lock rows: the six of `Q` and two special primes. -/
def lockPrimes : List ℕ := chainPrimes.take 6 ++ (chainPrimes.drop 29).take 2
/-- The product of the two special primes. -/
def lockSpecial : ℕ := chainPrime 29 * chainPrime 30
/-- The modulus of the lock rows. -/
def lockModulus : ℕ := lockPrimes.prod
instance instNeZeroLockModulus : NeZero lockModulus := ⟨by decide +kernel⟩
/-- `RingOk` modulo the eight primes. -/
abbrev LockRing := RingOk.Mod lockModulus
/-- The element of `LockRing` with integer coefficients `v`. -/
def LockRing.element (v : Coefficients) : LockRing := Ideal.Quotient.mk _ (RingOk.element v)
/-- The centred coefficients of an element of `LockRing`. -/
def LockRing.centred (y : LockRing) : Coefficients :=
  fun k => ((invFun LockRing.element y k : ℤ) : ZMod lockModulus).valMinAbs
/-- The three primes of digit `g`. -/
def digitPrimes (g : ℕ) : List ℕ := (chainPrimes.drop (3 * g)).take 3
/-- The number that is the special product at the primes of digit `g` and 0 at the other five primes. -/
def lockGadget (g : ℕ) : ℕ :=
  (lockPrimes.map fun p => lockModulus / p * inverseMod (lockModulus / p) p * if p ∈ digitPrimes g then lockSpecial else 0).sum
/-- A lock secret in the rows of `RingOk`: value `16 r + i` of the secret stands at `X^i` of row `r`, for `i < 16`. -/
def lockInRows (D : LockSecret) : Coefficients := fun i => let n := 16 * (i.val / 256) + i.val % 256
  if h : i.val % 256 < 16 then D ⟨256 * (n / 240) + n % 240, by omega⟩ else 0
/-- Lock row `4 k + 2 h + g` holds lock secret `k` times the gadget of digit `g`; the rows with the other `h` hold 0. -/
def lockPart (h : ℕ) (D : Fin 5 → LockSecret) (r : Fin 20) : LockRing :=
  if r.val / 2 % 2 = h then LockRing.element (lockInRows (D ⟨r / 4, by omega⟩)) * lockGadget (r % 2) else 0
/-- The errors of the key row, the three zero rows and the 20 lock rows: Gaussian of deviation 4.53, with no bound on
their norm, as for sk. -/
def okErrors : PMF (RQ × (Fin 3 → RQ) × (Fin 20 → LockRing)) := do
  pure (ringElement (← coefficientsOf (gauss 4.53)), ← each 3 fun _ => (coefficientsOf (gauss 4.53)).map ringElement,
    ← each 20 fun _ => (coefficientsOf (gauss 4.53)).map LockRing.element)

/-! ## The two families of rows -/
/-- The rows under the evaluation key sk. -/
abbrev rowsSk : Rows :=
  { R := RowValues rowsUnderSk, Sec := SkSecret, secret := skSecrets 284.3,
    into := fun x _ => RingSk.reduce _ (RingSk.element x.1), noise := rowErrors rowsUnderSk }
/-- The rows under the opening key ok: the switching key from sk, the key row, three zero rows and 20 lock rows. The
secret ok is ternary, 0 with chance 1/2; the specification's bound on its size at each embedding is not applied, as for
sk. -/
abbrev rowsOk : Rows :=
  { R := RowValues rowsUnderOk × RQ × (Fin 3 → RQ) × (Fin 20 → LockRing), Sec := Coefficients, secret := coefficientsOf ternary
    into := fun y => (fun _ => RingSk.reduce _ (RingSk.ofOk (RingOk.element y)), ringElement y, fun _ => ringElement y,
      fun _ => LockRing.element y)
    noise := do pure (← rowErrors rowsUnderOk, ← okErrors) }
/-- The three zero rows within one half of the rows under ok, as a map of rings. -/
def zeroRows : rowsOk.R →+* (Fin 3 → RQ) := (RingHom.fst _ _).comp ((RingHom.snd _ _).comp (RingHom.snd _ _))
/-- The payloads of the rows under sk, for the signing key `s` and Γ. -/
def payloadSk (x : SkSecret) (s : Pair) (γ : Gamma) : rowsSk.R := fun i => rowsUnderSk[i].payload x s γ
/-- The payloads under ok that sk and `s₁` give: the switching key, and `s₁` on the key row, scaled by `Q / q`. -/
def payloadOkKey (x : SkSecret) (s1 : Vec 5 ℤ) : rowsOk.R :=
  (fun i => rowsUnderOk[i].payload x (s1, 0) 0, ringElement (padded s1) * roundedQuotient q, 0, 0)
/-- The lock secrets on the lock rows that hold them times 1. -/
def payloadOkLock (D : Fin 5 → LockSecret) : rowsOk.R := (0, 0, 0, lockPart 0 D)
/-- The lock secrets on the lock rows that hold them times ok. -/
def payloadOkMoved (D : Fin 5 → LockSecret) : rowsOk.R := (0, 0, 0, lockPart 1 D)
/-- The payloads of all rows under the opening key: multiples of sk, the key part `s₁`, zeros, and the lock secrets
times 1 and times the opening key. -/
def payloadOk (sk : rowsSk.Sec) (s1 : Vec 5 ℤ) (g : Fin 5 → LockSecret) (ok : rowsOk.Sec) : rowsOk.R :=
  payloadOkKey sk s1 + payloadOkLock g + payloadOkMoved g * rowsOk.into ok

/-! ## The product with a lock secret -/
/-- A ciphertext under ok by its coefficients modulo `Q`. -/
abbrev CiphertextCoefficients := Vec 60 (ZMod Q) × Vec 60 (ZMod Q)
/-- Digit `g` of a half: each coefficient modulo the three primes of the digit, centred. -/
def gswDigit (c : Vec 60 (ZMod Q)) (g : ℕ) : Coefficients := fun i => ((c i).val : ZMod (digitPrimes g).prod).valMinAbs
/-- The centred value of each coefficient modulo the special product. -/
def lowSpecial (y : LockRing) : Coefficients := fun i => (LockRing.centred y i : ZMod lockSpecial).valMinAbs
/-- The division by the special product, with rounding. -/
def divideSpecial (y : LockRing) : Vec 60 (ZMod Q) :=
  fun i => (LockRing.centred y i - lowSpecial y i : ℤ) * (lockSpecial : ZMod Q)⁻¹
/-- The sum over the four digits of a ciphertext times the four rows of lock secret `k`, on one half of the rows. -/
def gswGather (side : Fin 20 → LockRing) (k : Fin 5) (ct : CiphertextCoefficients) : LockRing :=
  ∑ j : Fin 4, LockRing.element (gswDigit (if j.val / 2 = 0 then ct.1 else ct.2) (j % 2)) * side ⟨4 * k + j, by omega⟩
/-- The product of a ciphertext with lock secret `k`, from the halves `c₀` and `c₁` of the lock rows. -/
def gswProduct (c0 c1 : rowsOk.R) (k : Fin 5) (ct : CiphertextCoefficients) : CiphertextCoefficients :=
  (divideSpecial (gswGather c0.2.2.2 k ct), divideSpecial (gswGather c1.2.2.2 k ct))

/-! ## Coefficients, the read-out of the nonce, and the challenge -/
/-- The coefficients of an element of `RQ` modulo `Q`, a linear bijection. -/
def coefficients : RQ ≃ₗ[ZQ] Vec 60 ZQ :=
  (LinearEquiv.ofBijective coefficientElement (funext coefficientElement_eq ▸ ofCoefficients_bijective)).symm
/-- The transposed product of `t` and `x`: the product of `t` with each unit vector, paired with `x`. -/
def acrossMul (t x : Zeta5) : Zeta5 := fun a => ∑ i, zeta5Mul t (Pi.single a 1) i * x i
/-- The weights with which the read-out of polynomial `j` of attempt `k` reads the rows `t`, `60 + t`, `120 + t` and
`180 + t`. -/
def readWeights (k : Fin 7) (j : Fin 11) (t : ℕ) : Zeta5 :=
  let x := nonceSource k j
  let v : ZMod P4 := -(Q * (32876 * if j.val < 5 then 6 else 1)) * (keyRowCofactor * keyRowFactor * pairDelta ^ x.2.2)⁻¹
  let y : Zeta5 := fun a => let z := pairRoot ((rootExponents (60 * a.val + t) x.2.1).sum % 385)
    (((if x.2.2 = 0 then z.re else z.im) * v).val : ℕ)
  y - acrossMul (fourthPower tp) fun a => nearestP4 (acrossMul (fourthPower tpBar) y a)
/-- The read-out of the nonce of attempt `k` from the eight ciphertexts that hold a block's nonces: value `i % 256` of
polynomial `i / 256` weighs the 240 rows of one ciphertext. -/
def readNonce (k : Fin 7) : (Fin 8 → RQ) →ₗ[ZQ] Fin (5 * 256 + 6 * 256) → ZQ := .pi fun i =>
  let j : Fin 11 := ⟨i / 256, by omega⟩
  ∑ a : Fin 4, ∑ t : Fin 60, (readWeights k j t a : ZQ) • .proj ⟨256 * t + i % 256, by omega⟩ ∘ₗ coefficients.toLinearMap ∘ₗ
    .proj (.ofNat 8 (4 * (nonceSource k j).1 + a))
/-- The challenge as a polynomial in X. -/
def challengeElement (c : Challenge) : RQ := Ideal.Quotient.mk _ (∑ i, c i • RingOk.X ^ i.val)
end Graupel
