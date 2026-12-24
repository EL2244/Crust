import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Proof.Box.Many
import Rime.Estimates.Proof.Figures.Spec
import Rime.Estimates.Proof.Sessions.Plan
/-! # Suites 7 and 11: the premises, and the terms of the sessions -/
open Rime.Constants
noncomputable section
namespace Rime.Estimates.Bound
open Classical Finset Shared.Games Common
/-- The free choices of the bound: the order a of the Rényi step to ideal rejection, the order b of the step on masks, and
the cap on the simulator's tries for one attempt. -/
structure Choice where (a : ℝ) (b tries : ℕ)
/-- The ranges of the choices. -/
def Choice.Ok (x : Choice) : Prop := 2 ≤ x.a ∧ 2 ≤ x.b ∧ x.b ≤ 2 ^ 40 ∧ 1 ≤ x.tries
/-- The party h is honest, the corrupt set lies in C', ld deals the piece of C', there are at most 2^256 runs, and a
returned identity signature verifies. No theorem here takes ML-DSA-87 as code for the identity scheme, so the last
stays a premise. -/
structure Fit {G : Setting} (C' : PieceSet G) (ld : Party G) : Prop where
  (honest : Honest G.W.h) (sub : G.W.C ⊆ C'.1) (lead : dealer C' = some ld) (small : G.W.qRun ≤ 2 ^ 256)
  (sound : ∀ x c m rnd s, G.W.identity.sign (G.W.identity.gen x).2 c m rnd = some s → G.W.identity.verify (G.W.identity.gen x).1 c m s)
/-- A condition on the codes by which a quantum adversary writes answers. -/
abbrev Clause := ∀ (Γ : Type) [AddCommGroup Γ], ((β : Type) → β → Γ) → Prop
open Rime.Estimates.Rest.Share
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (x : Choice)
/-- The terms of the sessions around the bound on the box of attempts: collisions of hashes, handles and seeds, the step
from masks to uniform values at the order b, and the hiding of the seeds sd. -/
def masked (weak : Bool) (B : Player ρ W) (v : Gains) (N : ℕ) : ℝ :=
  let n := mine ρ N; let μ : ℝ := W.qC / 2 ^ 384; let s := ofRow ρ
  let y := Rest.Core.Many.bound C' (Figs.figFlags ρ x.a) (ec - 1) (fR s x.a s.bmax) x.tries (v.under (max · 2) n)
    ((toSums C').run B) weak
  v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 385 + W.qC ^ 2 / 2 ^ 385 +
    (√(Real.exp (1280 * Rest.Share.drawn ρ W * x.b / 2 ^ 116) * y ^ (1 - 1 / x.b : ℝ) + v.factor 1 n (2 ^ 512) + v.collide 1 n (1 / 2 ^ 512)
      + v.hideE 1 n μ) + v.hideX 1 n μ) ^ 2
end Rime.Estimates.Bound
