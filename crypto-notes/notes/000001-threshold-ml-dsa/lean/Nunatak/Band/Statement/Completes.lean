import Nunatak.Band.Statement.Protocol
/-! # An attempt that passes signs

A bound on forgers holds as well for a protocol that never signs. This file ties step 5 to the claims on one attempt. On true
values that pass the test, what `E₁` puts together at step 5 is the attempt's signature, and the stock verifier accepts it
(`Assembles`). With no corrupt party and a network that delivers the steps in order, `E₁` outputs it (`Completes`). Whatever one
party holds and whatever the offsets are, some hidden nonce piece passes the test (`CanComplete`).

These three claims rule out a chance of zero and no more. `CanComplete` gives one point among `(8q)^1280`, the nonce `y = 0` with
an empty band, which has the chance `2^-33278`, and all three hold as well with a cap of 0 in place of 190, where an attempt
passes with chance about `2^-237`. `Statement.Rate` bounds the chance of a pass from below, and `Statement.Runs` carries the bound
to a run that starts at the preprocessing. The script code/calc/variants/unsent_bits_costs.py computes the chance as 0.174, about 5.8 attempts a signature, and this
figure is not claimed. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash)
open scoped BigOperators

/-- `μ` under a fixed hash. -/
def fixedMu (H : Bytes → Out) (pk : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ msg))
/-- On its true values and the offsets `ζ`, the attempt `t` passes the test on the message and gives the signature `σ`. This is
the value that the game logs at step 1, where `J` is the piece that `P*` lacks. -/
def Gives {M : Mac} (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (t : AttemptRec M) (J : Piece)
    (ζ : Offsets) (msg : Bytes) (σ : Sig) : Prop :=
  ∃ x, settle (fixedHash H) a.2 s (namedOf piece t J ζ) (t.X J) (t.u J) ζ (fixedMu H (.of a (image a.2 s)) msg) =
    pure (x, some σ)

/-- **Step 5 gives the attempt's signature.** Let an attempt pass on its true values and give `σ`. Rebuild `ψ` as `E₁` does at
step 5, from its own two parts and the true coarse cells and low bits of `E₂`, and find the dither of any one piece `K` from
`ψ`. The result is `σ`, and the stock verifier accepts it. The claim names no corruption. Step 5 runs only on cells and bits
that the dealer's word shows to be true, so these are the values that it reads, unless a false `(η, ω)` passed its tag. The
claim is on a copy of step 5's expression and does not run the parties. `Completes` is on the program with no corrupt party,
and `Outputs` (`Statement.Runs`) on the program with any corrupt party. -/
def Assembles : Prop := ∀ (H : Bytes → Out) (M : Mac) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (t : AttemptRec M)
    (J K : Piece) (ζ : Offsets) (msg : Bytes) (σ : Sig),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) → t.g = gOf t.X → Gives H a s piece t J ζ msg σ →
  let mu := fixedMu H (.of a (image a.2 s)) msg
  let w1 := highOf a.2 t.X t.u
  let ch : Challenge := (w1, ctOf H mu w1, cOf H mu w1)
  let other := sentAt a.2 piece t ch.2.2 ζ 1
  let psi : Vec 5 Fq := (partAt a.2 piece t ch.2.2 0 + partAt a.2 piece t ch.2.2 2 - ζ 1).1 +
    fun k => ((2 ^ 18 * ((topOf other).1 k).val + (lowOf other k).val : ℕ) : Fq)
  assemble a.2 (image a.2 s) t ch psi K = σ ∧ accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True

/-- The network delivers the steps of attempt 0 in order, steps 1 to 4 to both signers, and returns what `E₁` outputs. The
messages `m₁` to `m₄` that the asks name are not read, since both signers are honest. The dealer has no step: its keys and its
word are tests of equality with true values inside steps 3 to 5. This network reads no reply but the last. It serves `Completes`, under whose
premises each step finds its message sent. -/
def deliver {M : Mac} (W : World) (msg : Bytes) (m₁ : Opening M) (m₂ : Top) (m₃ : Fine) (m₄ : Low) :
    Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Option Sig) :=
  .ask (.inr (.step1 0 0 msg)) fun _ => .ask (.inr (.step1 0 1 msg)) fun _ =>
  .ask (.inr (.step2 0 0 m₁)) fun _ => .ask (.inr (.step2 0 1 m₁)) fun _ =>
  .ask (.inr (.step3 0 0 m₂)) fun _ => .ask (.inr (.step3 0 1 m₂)) fun _ =>
  .ask (.inr (.step4 0 0 m₃)) fun _ => .ask (.inr (.step4 0 1 m₃)) fun _ => .ask (.inr (.step5 0 m₄)) .ret
/-- **An attempt that passes signs.** Take a prepared attempt, as the preprocessing makes it with no corrupt party, for any pieces,
values `(η, ω)` and tag keys, and let `ζ` be the value of `𝖦` at its point. If the attempt passes on its true values, the five
steps output its signature, which is the one in the log, and the stock verifier accepts it. This ties the program's step 5
to the log where no party is corrupt. The run starts from a state with this one attempt, in which `𝖦` already has its value, so
it reads neither the preprocessing nor a fresh draw of `𝖦`. `FromStart` (`Statement.Runs`) reads both. -/
def Completes : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega)
    (fresh : Eta × Omega) (keys keys' : Signer → M.F × M.F) (tags : Signer → M.F) (T : Table) (ζ : Offsets) (msg : Bytes)
    (m₁ : Opening M) (m₂ : Top) (m₃ : Fine) (m₄ : Low) (σ : Sig),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  let W : World := .plain H expandA
  let c : Corruption := ⟨p, false⟩
  let t := newAttempt c roles (gOf X) X u own fresh (fun own => highOf a.2 X u + (own 0).1 + (own 1).1) keys keys' tags
  T (0, fun k => (t.own k).2) = some ζ → Gives H a s piece t (lackedBy (c.role roles)) ζ msg σ →
  (∃ st, (deliver W msg m₁ m₂ m₃ m₄).serve (parties W c a s piece) ⟨T, [t], []⟩ = pure (some σ, st) ∧
      st.log = [(msg, some σ)]) ∧
    accepts W.hash 55 (.of a (image a.2 s)) msg σ = pure True
/-- **The test can pass.** For every hash, matrix, short key, pieces of the key, message, attempt, piece `J` and offsets, some
nonce piece in place `J` keeps the rounding `g` and makes the attempt pass. The preprocessing draws this piece uniformly. -/
def CanComplete : Prop := ∀ (H : Bytes → Out) (M : Mac) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (t : AttemptRec M) (J : Piece) (ζ : Offsets) (msg : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  ∃ x σ, gOf (update t.X J x) = t.g ∧ Gives H a s piece { t with X := update t.X J x } J ζ msg σ
end Nunatak.Band.Protocol
