import Rime.Mldsa87.Masked.Proof.Box.ManySpec
import Rime.Mldsa87.Masked.Proof.Figures.Spec
import Rime.Mldsa87.Masked.Proof.MsisSpec
import Rime.Mldsa87.Masked.Proof.Sessions.PlanSpec
import Rime.Mldsa87.Proof.KeyGeneration.EndSpec
/-! # The masked form at ML-DSA-87: the terms of the bound

The bound nests four stages: key generation (Solvers.terms), the sessions, the box of attempts (Core.Many.bound) and
the ideal box (Core.endBound). The box of attempts is a game that holds the hidden piece and the honest nonces. The
ideal box simulates responses from the image of that piece. Each stage runs the program that the stage before makes of
the adversary, and takes the adversary's gains with the calls of the earlier stages. The terms are not those of proofs/rime.md. Guesses of run secrets and
IND-CCA stand inside the sum over runs, masks have a Rényi step of their
own, and the counts of the reductions' own calls are loose. -/
open Rime.Mldsa87.MaskedForm.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen
/-- The free choices of the bound: the Rényi order a of the step to ideal rejection, the order b of the step to uniform
masks, and the cap on the simulator's tries for one attempt. -/
structure Choice where (a : ℝ) (b tries : ℕ)
/-- The allowed choices. -/
def Choice.Ok (x : Choice) : Prop := 2 ≤ x.a ∧ 2 ≤ x.b ∧ x.b ≤ 2 ^ 40 ∧ 1 ≤ x.tries
/-- The party h is honest, the corrupt set lies in the set of T - 1 parties, the given party is its dealer, there are at
most 2^256 runs, and a returned identity signature verifies. -/
structure Fit {G : Setting} (C' : PieceSet G) (ld : Party G) : Prop where
  (honest : Honest G.W.h) (sub : G.W.C ⊆ C'.1) (lead : dealer C' = some ld) (small : G.W.qRun ≤ 2 ^ 256)
  (sound : ∀ x c m rnd s, G.W.identity.sign (G.W.identity.gen x).2 c m rnd = some s → G.W.identity.verify (G.W.identity.gen x).1 c m s)
variable (S : Solvers)
/-- The bound on the inner game for a signer whose step makes at most w calls. rest bounds the weak and the released win
after key generation, for a program with its gains and count of messages. The strong win adds a term of MSIS in each
run. -/
def whole {G : Setting} (T : Signer G) (w : ℕ) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (v : Gains) (N : ℕ)
    (rest : (weak : Bool) → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ) : ℝ :=
  S.terms T c C' ld w A v N fun r => let B := (toDealt T C' ld r).run A
    rest (c = .weak) B (v.under (max · (width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0
section
open Rime.Mldsa87.MaskedForm.Share
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (x : Choice)
/-- The bound after key generation for the masked signer: the terms of the sessions around y, the bound on the box of
attempts, with the moment of masks at the order b in closed form. -/
def masked (weak : Bool) (B : Player ρ W) (v : Gains) (N : ℕ) : ℝ :=
  let n := mine ρ N; let μ : ℝ := W.qC / 2 ^ 384; let s := ofRow ρ
  let y := Core.Many.bound C' (Numbers.figMasked ρ x.a) (ec - 1) (fR s x.a s.bmax) x.tries (v.under (max · 2) n)
    ((toSums C').run B) weak
  v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 385 + W.qC ^ 2 / 2 ^ 385 +
    (√(Real.exp (1792 * Share.drawn ρ W * x.b / 2 ^ 116) * y ^ (1 - 1 / x.b : ℝ) + v.factor 1 n (2 ^ 512) + v.collide 1 n (1 / 2 ^ 512)
      + v.hideE 1 n μ) + v.hideX 1 n μ) ^ 2
/-- The right side of the bound for the win c, the adversary A, its gains v and N messages. -/
def termsMasked (c : Win) (ld : Fin ρ.n) (A : Attacker (Masked.signer ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  whole S (Masked.signer ρ W) (Share.work ρ) c C' ld A v N (masked C' x)
end
end Rime.Mldsa87.MaskedForm.Bound
