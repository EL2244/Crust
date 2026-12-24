import Gyre.Async.Quantum.Statement.BuiltApart
import Gyre.Async.Quantum.Statement.Solvers
/-! # Gyre: solvers that read their tables lazily

This module states that each solver is built from the adversary and reads its own tables only as it needs them. The
solvers are the forger of the stock signer, the distinguisher for each attempt, and the reductions to hiding of
commitments.

For `a` actions, a solver calls the hash at most c (a + 1) times, apart from its answers to the adversary's calls. It
reads at most (r + 4 ℓ) a entries of its tables, with r = 2^53 for ideal digests and r = 2^47 for real digests.
Neither count reads the sets S, and both bounds are loose. The premise `p.Ok` supplies the ranges of rule A2 that the
counts need.

The counts hold for adversaries whose actions are short: each encrypted slot of an output that a join names has at
most ℓ entries. The specification has ℓ = 3. The joining party reads one slot, that of its position, with two pads per
entry.

A solver answers an action by a decision tree on the tables. The claim asserts only that the tree exists, so it counts
entries and not work. Draws have no count. The solver in the proof draws no whole table and reads all tables through
its oracles. With real digests, calls in superposition do not read the view's entries. The hash H, H on ω and the
reads of the list of dealings have no count. -/
open Gyre.Async.Game Gyre.Async.Ordinary Common Common.Coin Quantum
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L]
/-- Each encrypted slot of the output that a join names has at most `ℓ` entries. Revealed slots and all other actions
pass. -/
def short (ℓ : ℕ) : Act ℕ (V L) → Bool
  | .loc _ (.join s) => s.out.all fun o => o.body.slots.all fun | .encrypted _ z => z.length ≤ ℓ | .shown _ => true
  | _ => true
variable [Fintype L] (L)
/-- The adversary makes at most `a` actions, counted as calls on which `o` is false, on every public input. No call
carries an action, as read by `act`, that fails `short ℓ`. -/
def Brief {Q : Type} {R : Q → Type} (o : Q → Bool) (act : Q → Option (Act ℕ (V L))) (a ℓ : ℕ)
    (𝒜 : Public → Coin.Prog Q R Forgery) : Prop :=
  ∀ u, (𝒜 u).Calls (!o ·) a ∧ (𝒜 u).Calls (fun x => !(act x).all (short ℓ)) 0
/-- Returns the action carried by a call `.old (.act a)` and `none` for every other call. `Ideal` uses it to find the
actions. -/
def oldAct : Call₂ (V L) → Option (Act ℕ (V L)) | .old (.act a) => some a | _ => none
/-- Returns the action carried by a call `.act a _` of the real-digest interface and `none` for every other call. `Real`
uses it to find the actions. -/
def realAct : Hashed.Call (V L) → Option (Act ℕ (V L)) | .act a _ => some a | _ => none
variable {L} {G β Q X J : Type} {RG : G → Type} {R : Q → Type} (Ex : Game.Rho → Arith.Mat)
  (o : Q → Bool) (act : Q → Option (Act ℕ (V L))) (r : ℕ)
/-- For some `c`, and for all sets `S`, inputs `j` and bounds `a`, `ℓ`, the program `F S j 𝒜` is built from each adversary
that is `Brief` with bounds `a` and `ℓ`. It calls the hash at most `c * (a + 1)` times and reads at most `(r + 4 * ℓ)
* a` entries of the tables `K S a hash`. -/
def Solver (K : X → ℕ → Hash RG → Keeps R RG) (hash : Hash RG)
    (F : X → J → (Public → Coin.Prog Q R Forgery) → Common.Prog G RG β) : Prop := ∃ c, ∀ S j a ℓ,
  BuiltApart (K S a hash) o (fun _ => true) 1 (c * (a + 1)) ((r + 4 * ℓ) * a) (Brief L o act a ℓ)
    (fun 𝒜 u => ofCoins (𝒜 u)) fun 𝒜 => F S j 𝒜
/-- The reductions to hiding of commitments (MLWE) are solvers for the simulator `sim` and the final test `test`. The
input `j` gives an index, a commitment and a vector in Fq^6. -/
def Hiders (K : X → ℕ → Hash (fun _ : Bytes => Common.Out) → Keeps R fun _ : Bytes => Common.Out)
    (sim : X → (Public → Coin.Prog Q R Forgery) → User) (test : Test) : Prop :=
  Solver o act r K Common.call fun S (j : ℕ × Com × Vec 6 Fq) 𝒜 => ofCoins (toHide Ex (sim S 𝒜) test j.1 j.2.1 j.2.2)
/-- For every value of `passes`, two kinds of program are solvers. The first is the forger of the stock signer. The
second, for each value of `strong`, is the distinguisher for each attempt. Both are built on the simulator `sim` with
the digest `H`. -/
def Placed (H : Bytes → Common.Out) (K : ∀ {G : Type} {RG : G → Type}, X → ℕ → Hash RG → Keeps R RG)
    (sim : X → (Public → Coin.Prog Q R Forgery) → User) : Prop := ∀ passes,
  (Solver o act r K (fun x => pure (H x)) fun S (j : ℕ × Gyre.Online.Key) 𝒜 =>
    back (Gyre.Online.toStock (.plain H Ex) passes (forger H Ex (sim S 𝒜) j.1) j.2)) ∧
  ∀ strong, Solver o act r K (fun x => pure (H x)) fun S (j : ℕ × ℕ × Gyre.Online.Key) 𝒜 =>
    back (Gyre.Online.toMlwe (.plain H Ex) strong passes (forger H Ex (sim S 𝒜) j.1) j.2.1 j.2.2.1 j.2.2.2)
variable (L)
open Gyre.Async.Digests Gyre.Async.Rule in
/-- With ideal digests and r = 2^53, this holds for every setup `p` with `p.Ok`. The hiding reductions for the simulator
and for the strong marker are solvers. So are the forger and the attempt distinguishers. All of them read the tables
`Ideal.keeps p`. -/
def Ideal : Prop := ∀ (p : Game.Setup L) H Ex, p.Ok → let sim S 𝒜 := p.sim H S (wrap p 𝒜)
  Hiders Ex oracle (oldAct L) (2 ^ 53) (Ideal.keeps p) sim forged ∧ Placed Ex oracle (oldAct L) (2 ^ 53) H (Ideal.keeps p) sim ∧
  Hiders Ex oracle (oldAct L) (2 ^ 53) (Ideal.keeps p) (fun S 𝒜 => Strong.marker p H S (wrap p 𝒜)) Strong.marked
open Gyre.Async.Hashed in
/-- With real digests and r = 2^47, this holds for every setup `p` with `p.Ok`. The hiding reductions, the forger and the
attempt distinguishers for the simulator `sim p H` are solvers that read the tables `Real.keeps`. -/
def Real : Prop := ∀ (p : Game.Setup L) H Ex, p.Ok →
  Hiders Ex oracle (realAct L) (2 ^ 47) Real.keeps (sim p H) forged ∧ Placed Ex oracle (realAct L) (2 ^ 47) H Real.keeps (sim p H)
end Gyre.Async.Quantum.Lazy
