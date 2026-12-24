import Graupel.Flat.Statement.Keys
import Graupel.Statement.Setup
import Common.OracleGames.Proof.RelayComp
/-! # Flat Graupel: the random oracles, the dealer and the evaluator

The table and the dealer are those of the base form. Two public matrices join the table. The evaluator gives 22 more
ciphertexts for a block, one of them in four parts. The premise on it, Evaluator.Correct, asks the base's premise of each
party's own build and has three clauses more. The added stages of the circuit are not transcribed, so no claim here
derives the premise, or a value of ε, from a run of the circuit.

The dealer draws once from exact distributions, as in the base form. Derived seeds, the reference dealer's samplers and
its redraws are not modelled. -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Common

/-! ## Random oracles
Each constructor is a separate domain, and each answer is uniform. The oracles are grouped by the step of the proof that
treats them. -/
/-- The name of an attempt: the identifier of its batch and its number. -/
abbrev Name := Digest × Attempt
/-- The hash H of FIPS 204, and the last stream, which reads the block's identifier, the position and the reported key. -/
inductive Base | H (x : Bytes) | last (id : Seed) (k : Fin 7) (r : Report)
abbrev Base.Ans : Base → Type | H _ => Out | last .. => LastStream
def Base.dist : (z : Base) → PMF z.Ans | H _ | last .. => unif _
/-- These two, and the matrices B₀ to B₃ of the lock, by attempt, commitment hash and tag. No party reads the tag none. -/
abbrev Inner := Base ⊕ (_ : Name × Seed) × LockTag
abbrev Inner.Ans : Inner → Type := Two Base.Ans fun _ => LockMatrix
def Inner.dist : (z : Inner) → PMF z.Ans := laws Base.dist fun _ => unif LockMatrix
/-- The coin of a batch, the identifier of a block, and the public values at an identifier. -/
inductive Label
  | coin (tid : Digest) (commitments : ByParty Digest) (pieces : List Digest)
  | blockId (coin : Digest) (b : Fin 8)
  | streams (id : Seed)
abbrev Label.Ans : Label → Type | coin .. => Digest | blockId .. => Seed | streams _ => Streams
def Label.dist : (z : Label) → PMF z.Ans | coin .. | blockId .. | streams _ => unif _
abbrev Mid := Inner ⊕ Label
abbrev Mid.Ans : Mid → Type := Two Inner.Ans Label.Ans
def Mid.dist : (z : Mid) → PMF z.Ans := laws Inner.dist Label.dist
/-- What is expanded once for a key: A from ρ, the uniform halves of the rows and M from the table's seed, and M_w from the
table's hash. -/
inductive Fixed | expandA (ρ : Key) | halvesSk (seed : Key) | halvesOk (seed : Key) | zMatrix (seed : Key) | wMatrix (h : Digest)
abbrev Fixed.Ans : Fixed → Type
  | expandA _ => Mat | halvesSk _ => rowsSk.R | halvesOk _ => rowsOk.R | zMatrix _ => ZMatrix | wMatrix _ => WMatrix
def Fixed.dist : (z : Fixed) → PMF z.Ans | expandA _ | halvesSk _ | halvesOk _ | zMatrix _ | wMatrix _ => unif _
abbrev Top := Mid ⊕ Fixed
abbrev Top.Ans : Top → Type := Two Mid.Ans Fixed.Ans
def Top.dist : (z : Top) → PMF z.Ans := laws Mid.dist Fixed.dist
/-- All oracles. The last one is the commitment to a piece of the coin: on the digest of a task, a party and an opener it
gives the commitment and the piece. -/
abbrev Oracle := Top ⊕ (Digest × Party) × Opener
abbrev Oracle.Ans : Oracle → Type := Two Top.Ans fun _ => Digest × Digest
def Oracle.dist : (z : Oracle) → PMF z.Ans := laws Top.dist fun _ => unif (Digest × Digest)
/-- An oracle of Inner or of Label as one of Top. -/
abbrev Top.inner (z : Inner) : Top := .inl (.inl z)
abbrev Top.label (z : Label) : Top := .inl (.inr z)

/-! ## The dealer -/
/-- The base's table with M_w and M. -/
structure Table extends Graupel.Table where (wMatrix : WMatrix) (zMatrix : ZMatrix)
variable {Q' : Type} {R : Q' → Type} (up : (z : Fixed) → Prog Q' R z.Ans) (name : Published → Digest)
/-- The table of the published values. name gives the table's hash. -/
def expand (pub : Published) : Prog Q' R Table := do
  pure ⟨⟨pub, ← up (.expandA pub.ρ), ← up (.halvesSk pub.seed), ← up (.halvesOk pub.seed)⟩,
    ← up (.wMatrix (name pub)), ← up (.zMatrix pub.seed)⟩
/-- The base's dealer, on these oracles, and then the table with both matrices. -/
def keyGen : Prog Q' R (Keys × Table) := do
  let ρ ← sample (unif Key); let seed ← sample (unif Key)
  let A ← up (.expandA ρ); let a ← up (.halvesSk seed); let a' ← up (.halvesOk seed)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  let pub : Published := ⟨ρ, image A s, seed, b, b'⟩
  (⟨⟨pub, A, a, a'⟩, s, Γ, g, sk, ok⟩, ·) <$> expand up name pub

/-! ## The read-out of the unlock key, and the test of a reported key -/
/-- 16 divided by a product of chain primes, modulo P ^ 4. -/
def keyReadFactor : ZMod P4 := 16 * ((chainPrime 6 * chainPrime 7 * chainPrime 8 * chainPrime 9 *
  (chainPrime 10 * chainPrime 11) ^ 2 : ℕ) : ZMod P4)⁻¹
/-- The weights for polynomial j of position k at the rows t, 60 + t, 120 + t and 180 + t. They are those of readWeights
for the slot row (z, m) with 20 z + m = 6 k + j / 2, the part j mod 2, the scale 1 and the factor above. -/
def keyWeights (k : Fin 7) (j : Fin 11) (t : ℕ) : Zeta5 :=
  let n := 6 * k.val + j.val / 2; let row := 60 + 120 * (n % 20 / 10) + 20 * (n / 20) + n % 10
  let v : ZMod P4 := -Q * (keyRowCofactor * keyReadFactor * pairDelta ^ (j.val % 2))⁻¹
  let y : Zeta5 := fun a => let z := pairRoot ((rootExponents (60 * a.val + t) row).sum % 385)
    (((if j.val % 2 = 0 then z.re else z.im) * v).val : ℕ)
  y - acrossMul (fourthPower tp) fun a => nearestP4 (acrossMul (fourthPower tpBar) y a)
/-- The default read-out of the unlock key: value i mod 256 of polynomial i / 256 weighs the 240 rows of four parts. -/
def readKey (k : Fin 7) : (Fin 4 → RQ) →ₗ[ZQ] Fin (11 * 256) → ZQ := .pi fun i =>
  ∑ a : Fin 4, ∑ t : Fin 60, (keyWeights k ⟨i / 256, by omega⟩ t a : ZQ) • .proj ⟨256 * t + i % 256, by omega⟩ ∘ₗ
    coefficients.toLinearMap ∘ₗ .proj a
/-- The power X ^ (16 l). -/
def window (l : Fin 14) : RQ := Ideal.Quotient.mk _ (RingOk.X ^ (16 * l.val))
/-- Entry l of group c of a gate key. -/
def entryOf (c : Fin 3) (l : Fin 14) : Fin 42 := ⟨14 * c + l, by omega⟩
/-- P ^ 3 times the ciphertext of group c, less the reported entries over P. -/
def minusKey (ct : Ciphertext) (r : Report) (c : Fin 3) : Ciphertext :=
  (P ^ 3 * ct.1 - ∑ l, ((2 * Q * (r (entryOf c l)).val + P) / (2 * P) : ℕ) * window l, P ^ 3 * ct.2)
/-- The phase y holds the values r l at X ^ (16 l), each within cap, any values at X ^ 224 to X ^ 240, and an error whose
norm over all embeddings is at most B Q. -/
def HoldsKey (y : RQ) (r : Fin 14 → ℝ) (cap B : ℝ) : Prop :=
  ∃ (v : Fin 14 → ZQ) (J : RQ) (e : Coefficients), y = ∑ l, v l • window l + J + ringElement e ∧
    (∀ i, i.val % 256 < 224 ∨ 240 < i.val % 256 → coefficients J i = 0) ∧
    (∀ l, Within (fun _ : Fin 1 => v l) (fun _ => r l) cap) ∧
    ∑ᶠ σ : RingOk →+* ℂ, ‖σ (RingOk.element e)‖ ^ 2 ≤ (B * realQ) ^ 2

/-! ## The evaluator -/
/-- What a party holds when it forms a value of an attempt: the table, the block, the position in the block, the signers,
its own number and its share of the opening key. -/
structure Origin (Block : Type) where
  (table : Table) (block : Block) (k : Fin 7) (signers : Finset Party) (party : Party) (share : RQ)
/-- The default centre, the integer part of 2 ^ k m x / Q. -/
def floorCentre (k m : ℕ) (x : ZQ) : ℤ := ⌊(2 ^ k * (m * (x.val / Q)) : ℝ)⌋
theorem floorCentre_near (k m : ℕ) (x : ZQ) : ∃ j : ℤ, |(floorCentre k m x : ℝ) - 2 ^ k * (m * (x.val / Q + j))| ≤ 2 :=
  ⟨0, by rw [Int.cast_zero, add_zero, abs_sub_comm]; exact (Int.abs_fract.trans_le (Int.fract_lt_one _).le).trans one_le_two⟩
/-- The public code that the parties run. Builds may differ in four functions, which take the party: eval makes a block
from the table and the streams, value and reject form the encryptions of v and of 1 - b, and switch is the product with
a lock secret. Each is one fixed function. All parties share passes, which tests a block's noise bounds, ctNonce, ctUnlock
and ctGate, which read ciphertexts from a block, and readKey, which joins the four parts of the unlock key's ciphertext.
The claims hold for each linear map readKey, and the default is Flat.readKey.

centre o i k m x is the integer that the sampler reads for 2 ^ k m x / Q, where x is value i of a message. It may be off by
2 and by multiples of 2 ^ k m, as in the base. It may also read all of o, so it may differ by party, and it may scale the
terms that o fixes apart from the rest of x. These terms include the products with M_w and M and the signs on the lock. -/
structure Evaluator where
  Block : Type
  eval : Party → Graupel.Table → Streams → Block
  passes : Block → Prop
  ctNonce : Block → Fin 8 → Ciphertext
  ctUnlock : Block → Fin 4 → Ciphertext
  ctGate : Block → Fin 7 → Fin 3 → Ciphertext
  value : Party → Graupel.Table → Block → Fin 7 → Challenge → Ciphertext
  reject : Party → Graupel.Table → Block → Fin 7 → Fin 32 → Ciphertext
  switch : Party → Graupel.Table → Fin 5 → Ciphertext → Ciphertext := fun _ => Table.timesLockSecret
  readKey : Fin 7 → (Fin 4 → RQ) →ₗ[ZQ] Fin (11 * 256) → ZQ := Flat.readKey
  centre : Origin Block → ℕ → ℕ → ℕ → ZQ → ℤ := fun _ _ => floorCentre
  centre_near : ∀ o i k m x, ∃ j : ℤ, |(centre o i k m x : ℝ) - 2 ^ k * (m * (x.val / Q + j))| ≤ 2 := by
    exact fun _ _ => floorCentre_near
/-- The build of party i, at the values β of the ninth residue, as an evaluator of the base form. The base's premise does
not read the centre. -/
def Evaluator.build (E : Evaluator) (i : Party) (β : Ninth) : Graupel.Evaluator where
  Block := E.Block
  eval T α := E.eval i T (α, β)
  passes := E.passes
  ctNonce := E.ctNonce
  ctValue := E.value i
  ctReject := E.reject i
  switch _ := E.switch i
  scaled := floorCentre
  scaled_near := floorCentre_near
/-- On each block that passes, each build meets the base's premise, the read-out shows the unlock key over P ^ 4, the three
ciphertexts of a position hold its gate key over P ^ 4, and the three products that test a well-formed report lie near
the default products (Table.timesLockSecret) in phase. As in the base, a product is held within 2 ^ (-107) of the default product,
where Hypothesis E of proofs/graupel.md holds it within 2 ^ (-110.09) of the true product. The rows on the norms of the lock secrets
and on c s₁ are no premise here, since the proof bounds their chance to fail. So ε is not the ε_E of that file row for row. -/
structure Evaluator.Right (E : Evaluator) (κ : Keys) : Prop where
  base : ∀ i β, (E.build i β).Right κ
  unlock : ∀ i α k, E.passes (E.eval i κ.table α) →
    Within (E.readKey k fun j => phase κ.ok (E.ctUnlock (E.eval i κ.table α) j))
      (unlockKey (generate (seedOf κ.sk) α).2 k · / P4) (2 ^ (-121.5 : ℝ))
  gate : ∀ i α k c, E.passes (E.eval i κ.table α) → HoldsKey (phase κ.ok (E.ctGate (E.eval i κ.table α) k c))
    (fun l => gateEntry (generate (seedOf κ.sk) α).1 k (entryOf c l) / P4) (2 ^ (-120.5 : ℝ)) (2 ^ (-127.3 : ℝ))
  product : ∀ i α k c (r : Report), E.passes (E.eval i κ.table α) → r.Formed →
    let ct := minusKey (E.ctGate (E.eval i κ.table α) k c) r c
    Within (coefficients (phase κ.ok (E.switch i κ.table 4 ct) - phase κ.ok (κ.table.timesLockSecret 4 ct))) 0 (2 ^ (-107 : ℝ))
/-- The evaluator is right for all keys of the dealer but a set of chance ε. An evaluator that passes no block meets this
at ε = 0. -/
def Evaluator.Correct (E : Evaluator) (ε : ℝ) : Prop := keyGenDist.toOuterMeasure {κ | ¬ E.Right κ} ≤ .ofReal ε
end Graupel.Flat
