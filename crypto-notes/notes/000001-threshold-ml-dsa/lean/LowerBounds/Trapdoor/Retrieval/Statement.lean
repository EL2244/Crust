import LowerBounds.Trapdoor.Statement
/-! # The trapdoor is private information retrieval

An extractor for one merge of ML-DSA-65 signatures gives a protocol in one round by which a client reads one block of a
server's database. A block has 25,600 bits, the size of a nonce. The client makes all keys, runs the extractor's set-up
for the block `j` that it wants, and sends the view with uniform pads. The server signs for each signer with its block
plus a pad as the nonce, runs the inner prover, and returns the inner proof and the index of each passing attempt. The
client decodes signer `j`'s signature, finds its nonce and removes the pad.

The answer is an inner proof and one index below `L` for each block (`SizeClaim`), so it is shorter than the database when
the inner proof has under `25,600 - log₂ L` bits per signer, up to one bit in all. That says something only if the
errors are small against the saving: the inner proof's bits per signer must lie below `minBits` at twice the errors. The server has no oracle. Bitansky, Kamath,
Paneth, Rothblum and Vasudevan (ePrint 2023/754, Theorem B.5) show this for batch arguments whose set-up is assumed to look real.

What is left out: oblivious transfer, which Di Crescenzo, Malkin and Ostrovsky (Eurocrypt 2000, Theorems 1 and 2) build
from families of such protocols with negligible errors, whatever the length of the client's message, which here holds
`L` pads per block; the running time of client and server; a reduction for `φ` and a bound on `δ`, which holds the chance
that a call gives up. Privacy is against the tests of the class `C`, which may hold none. ML-DSA's security is a premise and MLWE gives key
agreement, so this is no separation of assumptions. -/
noncomputable section
namespace LowerBounds.Trapdoor.Retrieval
open Classical Function Common

/-- A block of the database: 1,280 values of 20 bits, added modulo `2^20`. -/
abbrev Block := Vec 5 (Fin (1048575 + 1))
/-- The nonce that a block names, with coefficients in `(-γ₁, γ₁]`, and the block that a nonce names. -/
def nonce (b : Block) : Vec 5 Fq := modq fun i => (-524287 : ℤ) + (b i).val
def block (y : Vec 5 Fq) : Block := fun i => Fin.ofNat _ (y i + 524287).val
/-- One attempt of the stock signer on the nonce `y`, as in `Common.Stock.attempt`, for the message `m`. The proof
ties the two: on uniform pads the server signs as the stock signer does. -/
def attemptOn (H : Bytes → Out) (sk : (Rho × Mat) × Pair) (m : Bytes) (y : Vec 5 Fq) : Option Sig :=
  let mu := take 64 (H (take 64 (H (PK.of sk.1 (image sk.1.2 sk.2)).encode) ++ m))
  let w := sk.1.2.app y
  let ct := take 48 (H (mu ++ w1Encode (highBits w)))
  let c := sampleInBall (H ct)
  let z := y + scale c (modq sk.2.1)
  let r := w - scale c (modq sk.2.2)
  let ct0 := scale c (modq (low (image sk.1.2 sk.2)))
  let h := makeHint (-ct0) (r + ct0)
  if size (centred z) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧ size (centred ct0) < 261888 ∧
    weight h ≤ 55 then some ⟨ct, z, h⟩ else none
/-- The first attempt that passes on the block `x` plus a pad, with its index. -/
def firstPass (f : Block → Option Sig) (x : Block) : (L : ℕ) → (Fin L → Block) → Option (Sig × Fin L)
  | 0, _ => none
  | L + 1, pad => (f (x + pad 0)).elim ((firstPass f x L (Fin.tail pad)).map fun r => (r.1, r.2.succ)) fun s => some (s, 0)

variable {u L : ℕ} {H : Bytes → Out} {expandA : Rho → Mat} {full : Bool} (S : Merge (mldsa H expandA full L) u)
/-- A pad for each signer and attempt. -/
def pads (u L : ℕ) : PMF (Fin u → Fin L → Block) := each u fun _ => each L fun _ => unif Block
/-- An answer: an inner proof and one index per block, or nothing. -/
abbrev Answer := Option (S.Y × (Fin u → Fin L))
/-- The server's answer to the view `w` and the pads, on the database `db`. -/
def answer (db : Fin u → Block) (w : S.View) (pad : Fin u → Fin L → Block) : PMF (Answer S) :=
  match allSome fun i => firstPass (fun b => attemptOn H (w.1 i).2 (S.msg i) (nonce b)) (db i) L (pad i) with
  | some r => (S.inner w.2 (pub w.1) fun i => (r i).1).map fun y => some (y, fun i => (r i).2)
  | none => PMF.pure none
variable {S} {j : Fin u} (E : Extractor S j)
/-- The client's reading of the answer, with the extractor's state. -/
def read (st : E.St) (w : S.View) (pad : Fin u → Fin L → Block) : Answer S → PMF (Option Block)
  | some (y, index) => (E.decode st w y).map fun g : Sig =>
      some (block (g.z - scale (sampleInBall (H g.ct)) (modq (w.1 j).2.2.1)) - pad j (index j))
  | none => PMF.pure none
/-- The chance that the client reads block `j` of `db`. -/
def right (db : Fin u → Block) : ℝ :=
  ((E.planted.bind fun p => (pads u L).bind fun pad => (answer S db p.1 pad).bind (read E p.2 p.1 pad))
    (some (db j))).toReal
/-- A server's test of the client's message, read as a test of the view that draws the pads itself. -/
def onView (T : S.View × (Fin u → Fin L → Block) → PMF Bool) : S.View → PMF Bool :=
  fun w => (pads u L).bind fun pad => T (w, pad)

/-- **Retrieval.** For every database the client reads its block but for the errors, and a server's test in the class `C` tells
the messages for two indices apart with advantage at most twice the errors. -/
def Claim (u : ℕ) : Prop :=
  ∀ (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) (S : Merge (mldsa H expandA full L) u)
    (C : Efficient S) (E : (j : Fin u) → Extractor S j) (δ δ' φ : ℝ), Premises C E δ δ' φ →
    (∀ db j, 1 - (δ + δ' + φ) ≤ right (E j) db) ∧
    ∀ j j' T, C.test (onView T) →
      |S.chance (E j).view (onView T) - S.chance (E j').view (onView T)| ≤ 2 * (δ + δ' + φ)
/-- **Sizes.** The number of answers, and of values of a block, which is `2^25600`. -/
def SizeClaim (u : ℕ) : Prop :=
  (∀ (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) (S : Merge (mldsa H expandA full L) u) [Fintype S.Y],
    Fintype.card (Answer S) = Fintype.card S.Y * L ^ u + 1) ∧ Fintype.card Block = (2 ^ 20) ^ (5 * 256)

end LowerBounds.Trapdoor.Retrieval
