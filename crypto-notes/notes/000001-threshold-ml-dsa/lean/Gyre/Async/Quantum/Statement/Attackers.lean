import Gyre.Async.Quantum.Statement.Counts
import Gyre.Async.Quantum.Statement.Hashed
import Gyre.Async.Quantum.Statement.RuleStrong
import Quantum.Statement.HashChainRules
/-! # Gyre against quantum adversaries

This module states the three claims named `Unforgeable` of `Gyre.Async.Quantum.Statement.Rule`,
`Gyre.Async.Quantum.Statement.RuleStrong` and `Gyre.Async.Quantum.Statement.Hashed` for quantum adversaries. It uses
the same games and terms and puts no premise on the oracles. It does not restate `Engine` and `Simulates`. The bound
2^-138 on `unbound` stands in `Gyre.Async.Quantum.Statement.Rule`.

The adversary A is quantum. It has q slots in d layers, h classical oracle calls and a actions. The games take
programs with uniform coins, so each claim speaks of a program that plays A. `Reaches` and `Enters` carry the left
side to every adversary, within any η. The terms remain those of the solvers on the program.
`Gyre.Async.Quantum.Statement.Solvers` states that these solvers are built from the adversary that the program plays.

A call of a stream in superposition reads one stem and counts once, whatever its length j. No term reads j. With real
digests, a routine makes at most one call of the hash h. Every slot counts for `chainBound`, including a slot that reads a
stream alone. The bound takes the lesser of two values of `chainBound`. In one, A's classical calls count as slots and
layers. In the other, they count as recorded calls.

The hash H and ExpandA of FIPS 204 are fixed functions, chosen before A. So A may compute them inside its operations
at no cost. A call of H counts in q or h, which is the safe side.

Everything that the headers of those three modules list as ideal, changed or left out also holds here. Above ideal
digests, a header holds its leaves whole. With real digests, the game hashes sessions, outputs, headers, DEALs and
proofs whole. So neither claim is the unforgeability claim for the specification's own digests. The caps on calls of
the signer read no oracle, and this module does not restate them. -/
open Gyre.Async.Approval Gyre.Async.Game Gyre.Async.Hashed Gyre.Async.Ordinary Common Common.Coin Quantum
noncomputable section
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

namespace Ideal
open Gyre.Async.Digests Gyre.Async.Rule
/-- A quantum adversary in the games with ideal digests. It sees `Public`, makes calls of type `Call₂ (V L)` with replies
`Call₂.Reply`, and outputs a `Forgery`. -/
abbrev Foe (L : Type) [Field L] := _root_.Quantum.Attacker Public (Call₂ (V L)) Call₂.Reply Forgery
/-- The adversary `A` stays within q slots in d layers, h classical oracle calls and a actions. A call of a stream of
length `j` from `stem` counts once. -/
def Counts (A : Foe L) (j q d h a : ℕ) : Prop := A.Counts Rule.oracle (_root_.Quantum.Stream Rule.oracle Rule.stem j) q d h a
/-- This is the bound for a program `𝒜` with ideal digests, where `ℬ := wrap p 𝒜` and the closeness is `Close p a (outer q
d) (inner h)`. It gives the weak form on two routes: the real game and the premise of the approval game
(`Approval.fails` with `Approval.Backed p`). For all large `S`, the forgery probability on each route is close to
`commitments` of `ℬ` plus `Ordinary.terms` of the simulator `p.sim H S ℬ`. The strong form also holds: the probability
of `Strong.real` is close to `Box.marks` of `ℬ` plus `Strong.terms` of the same simulator. -/
def Holds (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (q d h a passes : ℕ) (𝒜 : Game.Adv L) : Prop :=
  let ℬ := wrap p 𝒜; let close := Rule.Close p a (outer q d) (_root_.Quantum.inner h)
  ∀ᶠ S in Filter.atTop,
    (∀ l ∈ [Coin.Pr (Digests.real p H Ex S 𝒜 forged), Coin.Pr (fails p H Ex S 𝒜 (Backed p))],
      close l (Rule.commitments p H Ex S ℬ forged + terms p H Ex (p.sim H S ℬ) passes)) ∧
    close (Coin.Pr (Strong.real p H Ex S 𝒜)) (Box.marks p H Ex S ℬ + Strong.terms p H Ex (p.sim H S ℬ) passes)
variable (L)
def Unforgeable : Prop := ∀ (p : Game.Setup L) H Ex (A : Foe L) (𝒜 : Game.Adv L) (j q d h a passes : ℕ), p.Ok → Blind p →
  6 ≤ passes → Counts A j q d h a → A.Plays 𝒜 → Holds p H Ex q d h a passes 𝒜
/-- For every setup, hash `H`, `Ex`, `S` and adversary `A`, each of the three games gives `A` a success probability. The
games are the real game, the premise of the approval game and the strong game. Oracle answers are uniform in
`Out`, and the program runs on uniform coins. -/
def Enters : Prop := ∀ (p : Game.Setup L) H Ex S (A : Foe L), ∀ F ∈ [(Digests.real p H Ex S · forged),
  (fails p H Ex S · (Backed p)), Strong.real p H Ex S],
    ∃ x, A.ChanceIn Rule.oracle (fun _ => Common.unif Common.Out) (fun 𝒜 => ofCoins (F 𝒜)) x
end Ideal

namespace Real
open Gyre.Async.Hashed hiding Call Adv Inputs
/-- A quantum adversary in the game with real digests. It sees `Public`, makes calls of type `Hashed.Call (V L)` with
replies `Hashed.Call.Reply`, and outputs a `Forgery`. -/
abbrev Foe (L : Type) [Field L] := _root_.Quantum.Attacker Public (Hashed.Call (V L)) Hashed.Call.Reply Forgery
/-- The adversary `A` stays within q slots in d layers, h classical oracle calls and a actions. A call counts once as a
stream of length `j` from `stem` only if `Marked` also marks it as a call of the hash. -/
def Counts (A : Foe L) (j q d h a : ℕ) : Prop :=
  A.Counts oracle (fun f => _root_.Quantum.Stream oracle stem j f ∧ Marked (oracle (L := L)) (· matches .hash _) f) q d h a
/-- This is the weak form of the bound for a program `𝒜` with real digests. It sets ε = 28·`p.eps`/(6·q^16), n = 2^16·a
and m = 31·a, where q in the denominator is the constant `Common.q`, not the slot count `q`. The loss `g` is the lesser of two values of `chainBound`. In the
first, the h classical calls count as slots and layers: (q + h, d + h, n, m). In the second, they count as recorded
calls: (q, d, n + h, m + h). The largest share of the parts in `sizes` stands for all parts. For all large `S`, the
forgery probability of the real game is close to `commitments` plus `Ordinary.terms` of the simulator `sim p H S 𝒜`.
The closeness uses loss `g` and errors 2^-256 in `outer` and `inner`. -/
def Holds (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (q d h a passes : ℕ) (𝒜 : Hashed.Adv L) : Prop :=
  let ε : ℝ := 28 * p.eps / (6 * Common.q ^ 16); let n : ℝ := (2 ^ 16 * a : ℕ); let m : ℝ := (31 * a : ℕ)
  let g := min (chainBound (sizes p) ε (q + h) (d + h) n m) (chainBound (sizes p) ε q d (n + h) (m + h))
  ∀ᶠ S in Filter.atTop, Close (outer q d (1 / 2 ^ 256)) (_root_.Quantum.inner h (1 / 2 ^ 256)) g (Coin.Pr (real p H Ex S 𝒜 forged))
    (commitments p H Ex (sim p H S 𝒜) forged + terms p H Ex (sim p H S 𝒜) passes)
variable (L)
def Unforgeable : Prop := ∀ (p : Game.Setup L) H Ex (A : Foe L) (𝒜 : Hashed.Adv L) (j q d h a passes : ℕ), p.Ok →
  6 ≤ passes → Counts A j q d h a → A.Plays 𝒜 → Holds p H Ex q d h a passes 𝒜
/-- For every setup, hash `H`, `Ex`, `S` and adversary `A`, the real game gives `A` a success probability. Oracle answers
are uniform in `Out`, and the program runs on uniform coins. -/
def Enters : Prop := ∀ (p : Game.Setup L) H Ex S (A : Foe L),
  ∃ x, A.ChanceIn oracle (fun _ => Common.unif Common.Out) (fun 𝒜 => ofCoins (real p H Ex S 𝒜 forged)) x
end Real
end Gyre.Async.Quantum
