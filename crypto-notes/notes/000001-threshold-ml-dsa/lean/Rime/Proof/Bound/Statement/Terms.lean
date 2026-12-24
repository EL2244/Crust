import Rime.Proof.Box.Many
import Rime.Proof.Figures.Spec
import Rime.Proof.KeyGeneration.EndSpec
import Rime.Proof.OpenSessions.Plan
import Rime.Proof.Sessions.Plan
open Rime.Constants Rime.Sess
noncomputable section
namespace Rime.Bound
open Classical Finset Shared.Games Common Rime.Keygen
/-- The free choices of the bound: the Rényi order a of the step to ideal rejection, the order b of the step to uniform
masks, and the cap on the simulator's tries for one attempt. -/
structure Choice where (a : ℝ) (b tries : ℕ)
def Choice.Ok (x : Choice) : Prop := 2 ≤ x.a ∧ 2 ≤ x.b ∧ x.b ≤ 2 ^ 40 ∧ 1 ≤ x.tries
/-- The party h is honest, the corrupt set lies in the set of T - 1 parties, the given party is its dealer, there are at
most 2^256 runs, and a returned identity signature verifies. -/
structure Fit {G : Setting} (C' : PieceSet G) (ld : Party G) : Prop where
  (honest : Honest G.W.h) (sub : G.W.C ⊆ C'.1) (lead : dealer C' = some ld) (small : G.W.qRun ≤ 2 ^ 256)
  (sound : ∀ x c m rnd s, G.W.identity.sign (G.W.identity.gen x).2 c m rnd = some s → G.W.identity.verify (G.W.identity.gen x).1 c m s)
variable (S : Solvers)
def whole {G : Setting} (T : Signer G) (w : ℕ) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (v : Gains) (N : ℕ)
    (rest : (weak : Bool) → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ) : ℝ :=
  S.terms T c C' ld w A v N fun r => let B := (toDealt T C' ld r).run A
    rest (c = .weak) B (v.under (max · (width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0

section
open Rime.Sess
variable {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) (x : Choice)
def mark (P : Place) : ℝ := delta0 P / (1 - 1 / Core.placeM P)
def opened (weak : Bool) (B : Player ℓ W) (v : Gains) (N : ℕ) : ℝ :=
  let n := Sess.work ℓ * (N + 2); let μ : ℝ := seedCount W / 2 ^ 384; let D := (toTries C').run B
  v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 384 + seedCount W ^ 2 / 2 ^ 385 +
    (if weak then 0 else ∑ j : Signers W, euf W.identity ((toSigner W.identity j).run ((toForge C').run B))) +
    (√(Core.Single.bound ℓ W mark (figOpen ℓ x.a) vector (leastM ℓ) x.tries (v.under (max · 2) n) D weak
      + streams W.prf ((toStreams ℓ W weak).run D ()) + W.qS * ℓ.K * Constants.void ^ 2 + v.factor 1 n (2 ^ 512) + v.hideE 1 n μ)
      + v.hideX 1 n μ) ^ 2
def termsOpen (c : Win) (ld : Fin ℓ.n) (A : Attacker (Open.signer ℓ W)) (v : Gains) (N : ℕ) : ℝ :=
  whole S (Open.signer ℓ W) (Sess.work ℓ) c C' ld A v N (opened C' x)
end

section
open Rime.Share
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (x : Choice)
def masked (weak : Bool) (B : _root_.Rime.Share.Player ρ W) (v : Gains) (N : ℕ) : ℝ :=
  let n := mine ρ N; let μ : ℝ := W.qC / 2 ^ 384; let s := ofRow ρ
  let y := Core.Many.bound C' (figMasked ρ x.a) (ec - 1) (fR s x.a s.bmax) x.tries (v.under (max · 2) n)
    ((toSums C').run B) weak
  v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 385 + W.qC ^ 2 / 2 ^ 385 +
    (√(Real.exp (1280 * _root_.Rime.Share.drawn ρ W * x.b / 2 ^ 116) * y ^ (1 - 1 / x.b : ℝ) + v.factor 1 n (2 ^ 512) + v.collide 1 n (1 / 2 ^ 512)
      + v.hideE 1 n μ) + v.hideX 1 n μ) ^ 2
def termsMasked (c : Win) (ld : Fin ρ.n) (A : Attacker (Masked.signer ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  whole S (Masked.signer ρ W) (_root_.Rime.Share.work ρ) c C' ld A v N (masked C' x)
end
end Rime.Bound
