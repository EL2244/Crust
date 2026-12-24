import Gyre.Async.Quantum.Statement.Rule
import Gyre.Async.Statement.Game.Approval
import Gyre.Async.Statement.Game.Strong
/-! # The strong and approval claims with no bound on oracle calls

This module restates the classical claims of Gyre.Async.Statement.Game.Approval and Gyre.Async.Statement.Game.Strong
in the form of Gyre.Async.Quantum.Statement.Rule. It uses the same games, simulators and solvers. Each left side is
the classical probability. Each right side is the classical right side plus the terms for MLWE at the commitments. The
count q in `Bounded` contributes no term, and the terms for calls come from `Resists` alone. For each adversary with q
calls, `Classical` of Gyre.Async.Quantum.Statement.Rule turns a conclusion on the weak form into the classical
inequality, and `Classical` here does the same for the strong form.

Three classical clauses read no count of calls, so the module does not restate them: that `Approved` fails no more
often than `Backed`, the bound on `unbound`, and the cap on the signer.

In the strong form the solver `toHide` runs `marker`, which answers each call as the simulator does and reads its own
records at the end. `Hosts` covers `relay`, `answer` and `many`. No claim states that the strong terms settle on large
sets of inputs, so the reading for shadows gives a bound for each ε, on sets that may grow as ε falls.

All the assumptions of Gyre.Async.Quantum.Statement.Rule hold here too. In particular, digests stay ideal, so the
claims do not cover the digests of the specification against quantum adversaries.

`Gave` counts each accepted attempt of an attempt set, so for w above 1 the strong form here is weaker than that of
the specification. -/
open Gyre.Async.Approval Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Rule.Box
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Digests
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat)
  (S : Game.Inputs L) (𝒜 : Adv L)
/-- The sum, over the commitments `j` below `p.NC`, of the terms for MLWE at commitment `j`. Each term comes from the
solver `toHide` run on `Strong.marker`. -/
def marks : ℝ := ∑ j ∈ Finset.range p.NC, hides H (toHide Ex (Strong.marker p H S 𝒜) Strong.marked j)
variable (L)
/-- Take a setup that is `Ok` and `Blind`, an adversary that is `Bounded` by q and a and `Resists` with x and e, and at
least six signer passes. Then, for all large S, `Close` bounds two probabilities by the commitment terms plus
`Ordinary.terms`: a forgery, and a valid signature on a message that is not `Backed`. It bounds a strong forgery by
`marks` plus `Strong.terms`. -/
def Unforgeable : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a passes : ℕ) x e, p.Ok → Blind p →
  Bounded 𝒜 q a → 6 ≤ passes → Resists 𝒜 x e → let ℬ := wrap p 𝒜
  ∀ᶠ S in Filter.atTop,
    (∀ l ∈ [Coin.Pr (real p H Ex S 𝒜 forged), Coin.Pr (fails p H Ex S 𝒜 (Backed p))],
      Close p a x e l (commitments p H Ex S ℬ forged + Ordinary.terms p H Ex (p.sim H S ℬ) passes)) ∧
    Close p a x e (Coin.Pr (Strong.real p H Ex S 𝒜)) (marks p H Ex S ℬ + Strong.terms p H Ex (p.sim H S ℬ) passes)
/-- Suppose `Close`, with x = 0 and e = `(q * ·)`, bounds `left` by `marks` plus `T`. Then `left` is at most `T` plus
`Strong.cost` for q calls and a, plus `unbound`. This gives the explicit inequality of the strong form for a program
of q calls. -/
def Classical : Prop := ∀ (p : Game.Setup L) H Ex S ℬ (q a : ℕ) left T,
  Close p a 0 (q * ·) left (marks p H Ex S ℬ + T) → left ≤ T + Strong.cost p H Ex S ℬ q a + unbound
end Gyre.Async.Rule.Box
