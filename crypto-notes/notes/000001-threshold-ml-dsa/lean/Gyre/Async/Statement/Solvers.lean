import Gyre.Async.Quantum.Statement.Reads
import Gyre.Async.Statement
/-! # The solvers read all their tables as they need them

The terms of `Claim.Unforgeable` name solvers that are written with each table drawn whole: the hash on `ω`, with q^12
entries, and the simulator's five tables. This claim says that each solver has the distribution of code that holds
these six tables as random oracles of its own, sampled when first read. The code runs the adversary once, answers each
of its hash calls by at most one call, and reads a bounded number of entries for each action.

Lean counts calls and reads, not work or draws, and the code, which may depend on the problem's input, answers an action
by a decision tree that is chosen by existence. So the count of reads binds the three tables that the adversary's calls
read: the hash on `ω`, the hash of box D and box K, and the chain of box M. For the other three tables,
`Statement/Undrawn` shows, on a code of its own, that the simulator draws nothing. The code in the proof draws the commitment matrix, one value of `ω`, the
values of the ideal and the small draws of the online reductions, random messages among them. Each solver also computes `p.tag`, `p.enc`, `H` and
ExpandA, which are arbitrary functions here. The counts hold for actions that are short: each encrypted slot of an output
that a join names has at most `ℓ` entries, and the specification has `ℓ = 3`. -/
open Gyre.Async.Game Gyre.Async.Ordinary Gyre.Async.Quantum Common Quantum
noncomputable section
namespace Gyre.Async.Solvers
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Claim Gyre.Async.Digests Classical Gyre.Async.Quantum.Ideal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {G β J : Type} {RG : G → Type} (p : Game.Setup L)
/-- Marks the hash calls, which a quantum adversary may make in superposition. Every call except an action of the
adversary counts as a hash call. -/
def calls (x : Call₂ (V L) ⊕ Omega) : Bool := !(x matches .inl (.old (.act _)))
/-- Lifts a program on the problem's oracles and some tables to a program that also has one more table. The lifted program
never reads the new table. It passes each call to the problem's oracles and to the old tables on unchanged. -/
def beyond {Z Y : Type} {W : Z → Type} {X : Y → Type} :
    Prog (G ⊕ Z) (Two RG W) β → Prog (G ⊕ (Y ⊕ Z)) (Two RG (Two X W)) β
  | .ret a => .ret a
  | .draw μ k => .draw μ fun b => beyond (k b)
  | .ask (.inl x) k => .ask (.inl x) fun r => beyond (k r)
  | .ask (.inr z) k => .ask (.inr (.inr z)) fun r => beyond (k r)
/-- Gives the solver's own oracles: the hash on ω, drawn uniformly, and the simulator's five tables. Its data are the
honest dealings, a bit that no solver here sets, and the point at which it has set the hash on ω, if any. A query of
the hash on that point returns the set value. Any other query of the hash reads the table. -/
@[reducible] def keeps (S : Game.Inputs L) (a : ℕ) (hash : Hash RG) : Keeps (Reply (L := L)) RG where
  Z := Omega ⊕ Cell S
  V := Two (fun _ => Game.Rho) Cell.Value
  ν | .inl _ => unif Game.Rho | .inr z => (Ideal.keeps p S a hash).ν z
  T := (List (Dealing L) × Bool) × Option (Omega × Game.Rho)
  fits t := (Ideal.keeps p S a hash).fits t.1
  ans t
    | .inl x => beyond ((Ideal.keeps p S a hash).ans t.1 x)
    | .inr ω => ((t.2.filter (·.1 = ω)).map (·.2)).elim (_root_.Quantum.own (V := Two (fun _ => Game.Rho) Cell.Value) (.inl ω)) pure
/-- States that the adversary makes at most `a` actions on every input. It also states that each action is short for the
length bound `ℓ`. -/
def Brief (a ℓ : ℕ) (𝒜 : Adversary L) : Prop := ∀ v, (𝒜 v).Calls (!calls ·) a ∧
  (𝒜 v).Calls (fun x => match x with | .inl (.old (.act b)) => !Lazy.short ℓ b | _ => false) 0
/-- States that `F` has the distribution of code that runs the adversary once and answers each hash call by at most one
call. For `a` actions the code makes at most `8 (1792 + NC) a + f` other calls of its
problem's oracles. Beside these answers it also reads at most `(2^54 + 4 ℓ + 2 NC) a + NG` entries of its own tables. -/
def Solver (f : ℕ) (hash : Hash RG) (F : Game.Inputs L → J → Adversary L → Prog G RG β) : Prop := ∀ S j a ℓ,
  BuiltApart (keeps p S a hash) calls (fun _ => true) 1 (8 * (1792 + p.NC) * a + f) ((2 ^ 54 + 4 * ℓ + 2 * p.NC) * a + p.NG) (Brief a ℓ)
    (fun 𝒜 v => ofCoins (𝒜 v)) fun 𝒜 => F S j 𝒜
variable (L)
/-- Each solver that the terms of `Claim.Unforgeable` name meets `Solver`: the two reductions to hiding of commitments,
the forger of the stock signer and the distinguisher for each attempt. The forgers of `Claim.FromHighBits` meet it too, with
`m` more calls. -/
def Lazily : Prop := ∀ (p : Game.Setup L) H Ex, p.Ok →
  let sim S (𝒜 : Adversary L) := p.sim H S (wrap p (seeded 𝒜))
  (Solver p 0 call fun S (j : ℕ × Com × Vec 6 Fq) 𝒜 => ofCoins (toHide Ex (sim S 𝒜) forged j.1 j.2.1 j.2.2)) ∧
  (Solver p 0 call fun S (j : ℕ × Com × Vec 6 Fq) 𝒜 =>
    ofCoins (toHide Ex (Strong.marker p H S (wrap p (seeded 𝒜))) Strong.marked j.1 j.2.1 j.2.2)) ∧
  ∀ passes, (Solver p 0 (fun x => pure (H x)) fun S (j : ℕ × Gyre.Online.Key) 𝒜 =>
      back (Gyre.Online.toStock (.plain H Ex) passes (forger H Ex (sim S 𝒜) j.1) j.2)) ∧
    (∀ pre Z m, Solver p m (fun x => pure (H x)) fun S (j : ℕ × Gyre.Online.Key) 𝒜 => back (LowBits.reduce (.plain H Ex) pre Z m
      (Gyre.Online.toStock (.plain H Ex) passes (forger H Ex (sim S 𝒜) j.1)) j.2)) ∧
    ∀ strong, Solver p 0 (fun x => pure (H x)) fun S (j : ℕ × ℕ × Gyre.Online.Key) 𝒜 =>
      back (Gyre.Online.toMlwe (.plain H Ex) strong passes (forger H Ex (sim S 𝒜) j.1) j.2.1 j.2.2.1 j.2.2.2)
end Gyre.Async.Solvers
