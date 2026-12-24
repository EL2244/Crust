import Stateless.Statement.Sessions
/-! # Honest sessions sign

The security claims of `Statement.Sessions` would hold for parties that never sign. These claims show that the model signs.
A message has at most one signature (`OneSignature`). If it has one, then a session for nonces and a session for attempts
with two honest evaluators output it at step 9, and the stock verifier accepts it (`Completes`). The sessions here list all
nonces up to the one that signs, each from attempt 0 up to its first attempt that passes (T1) and (T2) or further, or with all 1024
attempts if none passes. The specified parties take at most 4 nonces with at most 16 attempts each (`Steps.Sess.Valid`), and
`Steps.Witness.completes_valid` meets the premises on such lists. An honest
evaluator also takes the true messages of `J`, if `J` is the other evaluator and follows the steps (`TakesTrue`). Progress
under a coordinator that lists a few items at a time, beside a corrupt party (Theorem 2 of proofs/stateless-four.md), is not stated, and
neither is the chance that a message has a signature. -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common
open Nunatak (NoncePiece View cOf)

/-- `IsSignature` names at most one value. -/
def OneSignature : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (F : Pieces) (mu : Bytes) (σ σ' : Sig),
  IsSignature H A s J F mu σ → IsSignature H A s J F mu σ' → σ = σ'
/-- The session for nonces on the nonces that `S` lists. -/
def Session.nonces (S : Session) : Session := { S with items := fun ν => (S.items ν).map fun _ => (0, 1) }
/-- After the requests for nonces and for attempts from the empty book, steps 6, 7 and 8 each answer the message before, step 9
outputs at `i` the signature of `μ`, and the stock verifier accepts it. -/
def Outputs (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (J : Party) (key : Party → KeyPiece) (F : Pieces)
    (κ : Party → Party → TagKey) (held : Bytes → Party → Item → Poly → Tag) (S : Session) (i : Item) : Prop :=
  let t := image a.2 s
  let pk := PK.of a t
  let r := respond H a.2 pk t J (trueValues H a.2 s key F κ) held
  let b := (r (.attempts S) (r (.nonces S.nonces) ⟨∅, ∅, ∅⟩).2).2
  ∃ m6 m7 m8 f σ,
    let r7 := r (.step7 S m6) (r (.step6 S) b).2
    let r8 := r (.step8 S m7) r7.2
    (r (.step6 S) b).1 = some m6 ∧ r7.1 = some m7 ∧ r8.1 = some m8 ∧ (r (.step9 S m6 m8) r8.2).1 = some f ∧
      f i = some σ ∧ IsSignature H a.2 s J F (muOf H pk S.msg) σ ∧
      LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H) 55 pk S.msg σ) True = 1
/-- **Honest sessions output the signature.** Let the key be short, and let attempt `i` be the one that signs `μ`: it is the
first on its nonce to pass (T1) and (T2), it passes (T3), and no lower nonce signs. Let a session with two honest evaluators
list the nonces up to that of `i`, each nonce `ν` with the attempts below `hi ν`. Let `i` be listed, and let the list of each
lower nonce hold an attempt that passes (T1) and (T2), or all 1024 attempts. Then the sessions output the signature. -/
def Completes : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (J : Party) (key : Party → KeyPiece) (F : Pieces)
    (κ : Party → Party → TagKey) (held : Bytes → Party → Item → Poly → Tag) (S : Session) (i : Item) (hi : Index → ℕ),
  size s.1 ≤ 4 → size s.2 ≤ 4 → S.Distinct → S.E₁ ≠ J → S.E₂ ≠ J →
  (∀ ν, S.items ν = if ν ≤ i.1 then some (0, hi ν) else none) → (i.2 : ℕ) < hi i.1 →
  let mu := muOf H (PK.of a (image a.2 s)) S.msg
  Signs H a.2 s F mu i → (∀ ν < i.1, ∀ x, ¬ Signs H a.2 s F mu (ν, x)) →
  (∀ ν < i.1, 1024 ≤ hi ν ∨ ∃ x : Index, (x : ℕ) < hi ν ∧
    let v := trueView H a.2 s F mu (ν, x); PassesLow (image a.2 s) (cOf H mu v.1) v.1 v.2.1) →
  Outputs H a s J key F κ held S i
/-- **True messages are taken, whoever sends them.** Let the key be short, and let `t` and the public key be the key's. In any
session that passed step 5, an honest `E₂` sends the true claims on all listed attempts at step 6, and each honest evaluator
answers the true message of the other at steps 7, 8 and 9, also if the other is `J`. The tags of these messages are those
that a prover forms from its item tags and key tags, which the game gives `J`. So a corrupt evaluator that follows the steps
is answered. The key must be short, and the public key its own, since step 9 refuses a release whose signature the stock
verifier rejects. -/
def TakesTrue : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (J : Party) (key : Party → KeyPiece) (F : Pieces)
    (κ : Party → Party → TagKey) (held : Bytes → Party → Item → Poly → Tag) (S : Session) (b : Book),
  size s.1 ≤ 4 → size s.2 ≤ 4 → S ∈ b.passed →
  let t := image a.2 s
  let pk := PK.of a t
  let mu := muOf H pk S.msg
  let V := trueValues H a.2 s key F κ mu
  let r := respond H a.2 pk t J (trueValues H a.2 s key F κ) held
  let m6 := send6 V S
  let m7 := send7 H pk t V S m6
  let m8 := send8 V S m7
  (S.E₂ ≠ J → (r (.step6 S) b).1 = some m6) ∧
    (S.E₁ ≠ J → (r (.step7 S m6) b).1 = some m7) ∧ (S.E₂ ≠ J → (r (.step8 S m7) b).1 = some m8) ∧
    (S.E₁ ≠ J → (r (.step9 S m6 m8) b).1 = some (send9 H a.2 pk t V S m6 m8)) ∧
    ∀ P W i ps, V.tag P W i ps = ∑ p ∈ ps,
      (itemTags (κ P W) (label mu) i (itemPart a.2 ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W)) p +
        ∑ k, (chal H pk V S i k : Fq) • keyTags (κ P W) (key W) p k)
/-- For every hash, matrix, short key and `μ`, some values of the pieces sign at attempt 0 of nonce 0. -/
def CanComplete : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  ∃ F : Pieces, Signs H A s F mu (0, 0)
end Stateless.Sessions
