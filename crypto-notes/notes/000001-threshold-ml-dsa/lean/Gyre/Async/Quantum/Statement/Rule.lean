import Gyre.Async.Statement.Game.Ordinary
import Common.OracleGames.Statement.HideStems
/-! # Unforgeability and simulation with no bound on oracle calls

This module restates two claims on the same game, simulator and solvers: the unforgeability claim of
Gyre.Async.Statement.Game.Ordinary and the simulation claim of Gyre.Async.Statement.Game.Digests. The count q of calls
in `Bounded` stays a premise because the proof runs in stages, but no term reads it.

The only premise on calls is the rule `Hide.ResistsOn` on the adversary, for each value of the public functions.
`Hide.Resists` implies it. The proof applies the rule five times, each time under hosts of its own that Lean shows
meet the rule's conditions.
- It applies the rule once at μ = 2^-256 to three things: keys of streams between honest positions, values that guess
tests, and salt bytes.
- It applies the rule once for each of four classes of calls: the chains of rule D5, the weights of rule K4, the
chains of rule K6 and the chains of rule M2. An honest action reads at most 30, 1, 29 and 31 new inputs of each class.
For a lucky pass, such a read must get a rare answer, of probability at most 7, 28, 4 and 6 times eps/(6 m^16), where
m = `q`.

`Quantum/Statement/Attackers` discharges the rule for quantum adversaries. An adversary with c calls in d layers meets
the rule at x μ = 2 sqrt(d c μ) by Theorem 3 of Ambainis, Hamburg and Unruh. Programs with coins approximate it within
any ε.

Each solver runs the adversary once, behind `relay`, the simulator's answer and the ideal. `relay` reads the list of
honest dealings at no cost, which needs the QRACM premise. Tables and H on ω are private random functions under the
premise RF. No claim counts running time.

Digests stay ideal. These claims therefore do not give unforgeability for the specification's digests against quantum
adversaries. Everything the headers of the two modules above list as ideal or left out stands here too. For each
adversary with q calls, `Classical` turns a conclusion here into the inequality of the restated claim. -/
open Gyre.Async.Circuit Gyre.Async.Game Gyre.Async.Ordinary Common Common.Coin
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Digests
variable {L : Type} [Field L] [Algebra Fq L]
/-- Marks the calls of oracles. These are all calls except actions. -/
def oracle (x : Call₂ (V L)) : Bool := !(x matches .old (.act _))
/-- Gives the stem of a call. For a call of a stream, the stem drops the use of the call and puts the point `a 0` in its
place, so all points and parts under one key share one stem. This groups more calls than one call of the specification
does, which is the safe side for the count c. Every other call is its own stem. -/
def stem : Call₂ (V L) → Call₂ (V L)
  | .old (.hash (.stream s b i l κ _)) => .old (.hash (.stream s b i l κ (.point (.a 0))))
  | x => x
/-- The rule on the calls of the adversary `𝒜`. For every μ ≥ 0, the terms `x μ` and `e μ` are nonnegative. For each value
`u` of the public functions, the player of `𝒜 u` meets `Hide.ResistsOn` at μ, for a set that is hidden at μ. -/
def Resists (𝒜 : Adv L) (x e : ℝ → ℝ) : Prop :=
  ∀ μ, 0 ≤ μ → 0 ≤ x μ ∧ 0 ≤ e μ ∧ ∀ u, Hide.ResistsOn stem (Hide.player oracle (𝒜 u)) μ (x μ) (e μ)
/-- Bounds the lucky passes over `a` actions as a sum over the four classes of calls. Each pair gives a class's new reads
per action and its multiple of eps/(6 `q`^16) for a rare answer. A class with r reads and probability ε adds
(√(a r ε + e ε) + x ε)^2. -/
def luck (p : Game.Setup L) (a : ℕ) (x e : ℝ → ℝ) : ℝ := ([(30, 7), (1, 28), (29, 4), (31, 6)].map fun c : ℝ × ℝ =>
  let ε := c.2 * p.eps / (6 * Common.q ^ 16); (√(a * c.1 * ε + e ε) + x ε) ^ 2).sum
variable [Fintype L] (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (S : Game.Inputs L) (𝒜 : Adv L)
/-- States that `left`, less twice `unbound` and less `luck`, is near `right`. The terms x and e at μ = 2^-256 account for
keys and bytes. The side `right` holds signed terms and is not negative. -/
def Close (a : ℕ) (x e : ℝ → ℝ) (left right : ℝ) : Prop :=
  0 ≤ right ∧ Near (left - 2 * unbound - luck p a x e) right (x (1 / 2 ^ 256)) (e (1 / 2 ^ 256))
/-- Sums the signed terms for MLWE (`hides`) over the `p.NC` commitments. -/
def commitments (test : Test) : ℝ := ∑ j ∈ Finset.range p.NC, hides H (toHide Ex (p.sim H S 𝒜) test j)
variable (L)
/-- Compares the game with digests with the simulator running on the ideal with true commitments, where the commitment `B`
is drawn uniformly. The test is either a forgery or a distinguisher `D` applied to the forgery. Under `p.Ok`, `Blind
p`, `Bounded` and `Resists`, the two probabilities satisfy `Close` for all large `S`. -/
def Engine : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a : ℕ) x e (test : Test), p.Ok → Blind p →
  Bounded 𝒜 q a → Resists 𝒜 x e → (test = forged ∨ ∃ D : Forgery → Bool, test = fun _ _ f => pure (D f)) →
  ∀ᶠ S in Filter.atTop, Close p a x e (Coin.Pr (real p H Ex S 𝒜 test))
    (PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (p.sim H S (wrap p 𝒜)) test B))
/-- The simulator theorem for each place `i` and each distinguisher `D`. For all large `S`, the game with digests
satisfies `Close` against a sum of two terms. These are the commitment term and the stock signer's keyed game, run by
the simulator routed at place `i`. -/
def Simulates : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a i : ℕ) x e (D : Forgery → Bool), p.Ok → Blind p →
  Bounded 𝒜 q a → Resists 𝒜 x e → ∀ᶠ S in Filter.atTop,
    Close p a x e (Coin.Pr (real p H Ex S 𝒜 fun _ _ f => pure (D f)))
      (commitments p H Ex S (wrap p 𝒜) (fun _ _ f => pure (D f)) + PrH H
        (keyed (fun _ _ _ r => pure (D r.1)) Ex (routed Ex (p.sim H S (wrap p 𝒜)) i)))
/-- Theorem (U) for the game with digests. `unbound` is at most 2^-138. For at least six passes and all large `S`, the
forgery probability satisfies `Close` against the commitment term plus `Ordinary.terms`. Each forger built from the
simulator, run as a stock signer's adversary, keeps its `Sum.isRight` calls within the cap `p.N`. -/
def Unforgeable : Prop := unbound ≤ 1 / 2 ^ 138 ∧
  ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a passes : ℕ) x e, p.Ok → Blind p → Bounded 𝒜 q a → 6 ≤ passes →
    Resists 𝒜 x e → (∀ᶠ S in Filter.atTop, Close p a x e (Coin.Pr (real p H Ex S 𝒜 forged))
      (commitments p H Ex S (wrap p 𝒜) forged + terms p H Ex (p.sim H S (wrap p 𝒜)) passes)) ∧
    ∀ S i pk, (Gyre.Online.toStock _ passes (forger H Ex (p.sim H S (wrap p 𝒜)) i) pk).Calls Sum.isRight p.N
/-- States what the hosts do at oracle calls. `reply` keeps the game state at an oracle call. `relay` and `answer` are
pointwise. `answer` reads the tables `τ` or `υ` only at the called input. `many` passes a hash call on unchanged. -/
def Hosts : Prop := ∀ (p : Game.Setup L) u H τ τ' υ ς π, (∀ step x σ, oracle x → (reply p H τ υ ς step x σ).2 = σ) ∧
  Pointwise oracle oracle 1 (relay p) ∧ Pointwise oracle (· matches .hash _) 1 (p.answer u H τ τ' υ ς π) ∧
  (∀ τ₁ τ₁' υ₁ ς₁ π₁ x m, oracle x → (∀ y, x = .old (.hash y) → τ₁ y = τ y) → (∀ y, x = .mul y → υ₁ y = υ y) →
    p.answer u H τ₁ τ₁' υ₁ ς₁ π₁ x m = p.answer u H τ τ' υ ς π x m) ∧
  ∀ (Q : Type) (R : Q → Type) (out : (x : Arith.Call) → Coin.Prog Q R x.Reply) mix outer x g,
    many out u mix outer (.hash x) g = (·, g) <$> out (.hash x)
/-- A program with q calls meets the rule at x = 0 and e μ = q μ. With these terms, `Close` gives the inequality of the restated claim
for each left side and each bound `T`. The left side is then at most `T` plus `p.cost` plus `unbound`. -/
def Classical : Prop := (∀ (𝒜 : Adv L) q a, Bounded 𝒜 q a → Resists 𝒜 0 (q * ·)) ∧
  ∀ (p : Game.Setup L) H Ex S ℬ test (q a : ℕ) left T,
    Close p a 0 (q * ·) left (commitments p H Ex S ℬ test + T) → left ≤ T + p.cost H Ex S ℬ test q a + unbound
end Gyre.Async.Rule
