import Moulin.Proof.Chain.SpecPlant
/-! # Key-only forgery and key recovery for ML-DSA-65

This module defines two problems on ML-DSA-65. The first is key-only forgery. Here the adversary sees the seed, the
public matrix and the image `t`, but no signature. The second is key recovery from the matrix and `t`. The module also
defines solvers that run a caller of the ideal signer F_sign and answer its requests from the matrix and `t` alone.
Last, it defines a layer with fixed coins that writes the matrix into the SHAKE128 streams. This is programming of the
streams and uses no trapdoor. -/
open Common Moulin.Proof.Box Moulin.Proof.Chain
noncomputable section
namespace MoulinUnaided.KeyOnly
open Classical Finset Shared.Games Moulin.Proof Common Moulin.Proof.Chain
open Shared.Gauss (Key)
open Common (Layer Nothing Sends)
open Moulin.Proof.Box (X Caps Finds)

/-- The number of true entries in the hint vector `h`. -/
def weight (h : Vec 6 Bool) : ℕ := #{i | h i}
/-- Runs `verify` with the hash `hash` on the key `k`, the message `msg` and the signature `s`. It accepts when
verification succeeds and the weight of the hints in `s` is at most `ω`. -/
def accepts {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (ω : ℕ) (k : PK) (msg : Bytes) (s : Sig) : M Prop := do
  pure ((← verify hash k msg s) ∧ weight s.h ≤ ω)
/-- The probability that `B` forges without seeing any signature. `B` receives a uniform seed and matrix, together with
the image `t` of a secret drawn from `keyLaw`. `B` wins when its message and signature pass `accepts` with the hash
`call` and a limit of 55 hints, under the public key made of the seed, the matrix and the high part of `t`. -/
def nma (B : (Key × Mat) × Vec 6 Fq → P (Bytes × Sig)) : ℝ := Pr do
  let a ← sample (unif (Key × Mat)); let s ← sample keyLaw; let f ← B (a, Common.image a.2 s)
  accepts call 55 ⟨a.1, a.2, high (Common.image a.2 s)⟩ f.1 f.2
/-- The probability that `B` recovers a key. `B` receives a uniform matrix `A` and the image `t` of a secret drawn from
`keyLaw`. `B` wins when its output satisfies `Finds` for `A` and `t`. -/
def recover (B : Mat × Vec 6 Fq → P Pair) : ℝ := Pr do
  let A ← sample (unif Mat); let s ← sample keyLaw; let x ← B (A, Common.image A s)
  pure (Finds A (Common.image A s) x)

variable (C : Caps)
/-- A layer that takes the matrix and `t` as input and answers every request of its inner caller with `simulate C` on the
chain state. It uses no secret. Its only outward calls go to a hash oracle on byte strings. The function `out` forms
its result from the final claim and state. -/
def solver {β : Type} (out : Chain.Claim → Chain.State → β) :
    Layer Mat Ask.Reply Chain.Claim (Mat × Vec 6 Fq) (fun _ : Bytes => Out) β where
  σ := Chain.State
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i.1, .start i.1 i.2)
  host x s := Chain.upper (reply (simulate C) x s)
  last o s := pure (out o s)
def toCoreAt (ω : Omega) := { toCore C with first := fun A => pure ((), A, ω, none) }
/-- Draws coins `ω` uniformly among those with `rhoOf ω` equal to the seed in `i`. It then runs `solver` with the inner
caller `D ω` on the matrix and `t` from `i`. It outputs the claimed message and signature, or an empty default when
there is none. -/
def forgerOn (D : Omega → Chain.Inner) (i : (Key × Mat) × Vec 6 Fq) : P (Bytes × Sig) := do
  let ω ← sample (given (unif Omega) (rhoOf · = i.1.1))
  (solver C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩)).run (D ω) (i.1.2, i.2)
/-- Runs `solver` with the inner caller `D` on the matrix and `t`. It outputs the first guess that is a valid key for
them, or a pair out of range if there is none. -/
def finderOn (D : Chain.Inner) : Mat × Vec 6 Fq → P Pair := (solver C fun o s => (o.2.find? (Finds s.A s.T ·)).getD (fun _ => 5, 0)).run D
abbrev forger (B : Caller) := forgerOn C fun ω => (toCoreAt C ω).run B
abbrev finder (B : Caller) := finderOn C ((toCore C).run B)
/-- The layer that writes the matrix `A` into the 30 streams of SHAKE128 at `rhoOf ω`, with the late seed `ω` given and
not drawn. -/
def programmedAt {I Q α : Type} {R : Q → Type} (U : Layer I R α Unit Call.Reply Output) (ok : Q → Prop) (ω : Omega) :
    Layer I (ExpandA.Ask.Reply R (ok := ok)) α Mat Ask.Reply Claim :=
  { Wide.planted C U ok with
    first := fun A => ((Wide.patch U (rhoOf ω) A).via fun z => .ask (.inr z) .ret) >>= fun P =>
      (fun y => (y.1, y.2, P)) <$> (Wide.begun C U A ω).via (Wide.streamed U (rhoOf ω)) }
end MoulinUnaided.KeyOnly
