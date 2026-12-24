import Gyre.Async.Quantum.Statement.Seeded
import Gyre.Async.Statement.Undrawn
/-! # Hashed digests, with the hash on ω called in superposition

The claim of `Real.Whole`, for an adversary that calls the hash on `ω` as one more oracle. Each solver holds that hash and
the simulator's six tables as random oracles of its own, and reads a bounded number of entries for each action. The
limits of `Statement/Solvers` stand: the count binds the tables that the adversary's calls read, which here are the hash on
`ω`, the streams and the hash `h`, and `DrawsNothing` covers the simulator's other tables. -/
open Common Quantum
noncomputable section
namespace Gyre.Async.Quantum.HashedSeeded
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {G β J : Type} {RG : G → Type} (p : Game.Setup L)
/-- The answers to the adversary's calls: those of the game, and a seed for a value of `ω`. -/
abbrev Reply {L : Type} [Field L] : Hashed.Call (V L) ⊕ Omega → Type
  | .inl x => x.Reply
  | .inr _ => Game.Rho
/-- A program that gets the commitment matrix and ExpandA, and calls the game and the hash on `ω`. -/
abbrev Adversary (L : Type) [Field L] : Type :=
  Com × (Game.Rho → Arith.Mat) → Coin.Prog (Hashed.Call (V L) ⊕ Omega) Reply Forgery
/-- The program in the game, with its calls of the hash on `ω` answered from the function that the game draws. -/
def seeded (𝒜 : Adversary L) : Hashed.Adv L := fun u => Prod.fst <$> (𝒜 (u.1, u.2.2)).serve (fun
  | .inl x, _ => (·, ()) <$> Coin.call x
  | .inr ω, _ => pure (u.2.1 ω, ())) ()
/-- The calls of hashes and streams. -/
def calls (x : Hashed.Call (V L) ⊕ Omega) : Bool := !(x matches .inl (.act ..))
/-- The solver's own oracles are the hash on `ω` and the simulator's six tables. Its data are a bit that no solver here
sets, and the point at which it has set the hash on `ω`, if any. -/
@[reducible] def keeps (S : Hashed.Inputs L) (a : ℕ) (hash : Hash RG) : Keeps (Reply (L := L)) RG where
  Z := Omega ⊕ Real.Cell S
  V := Two (fun _ => Game.Rho) Real.Cell.Value
  ν | .inl _ => unif Game.Rho | .inr z => (Real.keeps S a hash).ν z
  T := Bool × Option (Omega × Game.Rho)
  fits _ := True
  ans t
    | .inl x => Solvers.beyond ((Real.keeps S a hash).ans t.1 x)
    | .inr ω => ((t.2.filter (·.1 = ω)).map (·.2)).elim
        (_root_.Quantum.own (V := Two (fun _ => Game.Rho) Real.Cell.Value) (.inl ω)) pure
/-- The adversary makes at most `a` actions, and each is short. -/
def Brief (a ℓ : ℕ) (𝒜 : Adversary L) : Prop := ∀ v, (𝒜 v).Calls (!calls ·) a ∧
  (𝒜 v).Calls (fun x => match x with | .inl (.act b _) => !Lazy.short ℓ b | _ => false) 0
/-- `Solvers.Solver`, with hashed digests. -/
def Solver (hash : Hash RG) (F : Hashed.Inputs L → J → Adversary L → Prog G RG β) : Prop := ∀ S j a ℓ,
  BuiltApart (keeps S a hash) calls (fun _ => true) 1 (8 * (1792 + p.NC) * a) ((2 ^ 48 + 4 * ℓ + 2 * p.NC) * a) (Brief a ℓ)
    (fun 𝒜 v => ofCoins (𝒜 v)) fun 𝒜 => F S j 𝒜
variable (L)
/-- Each solver that the terms of the bound name meets `Solver`. -/
def Lazily : Prop := ∀ (p : Game.Setup L) H Ex, p.Ok →
  let sim S (𝒜 : Adversary L) := Hashed.sim p H S (seeded 𝒜)
  (Solver p call fun S (j : ℕ × Com × Vec 6 Fq) 𝒜 => ofCoins (toHide Ex (sim S 𝒜) forged j.1 j.2.1 j.2.2)) ∧
  ∀ passes, (Solver p (fun x => pure (H x)) fun S (j : ℕ × Gyre.Online.Key) 𝒜 =>
      back (Gyre.Online.toStock (.plain H Ex) passes (Ordinary.forger H Ex (sim S 𝒜) j.1) j.2)) ∧
    ∀ strong, Solver p (fun x => pure (H x)) fun S (j : ℕ × ℕ × Gyre.Online.Key) 𝒜 =>
      back (Gyre.Online.toMlwe (.plain H Ex) strong passes (Ordinary.forger H Ex (sim S 𝒜) j.1) j.2.1 j.2.2.1 j.2.2.2)
/-- `Solvers.DrawsNothing`, with hashed digests: the simulator is code with no draw and at most 2^47 + 4 ℓ reads an action. -/
def DrawsNothing : Prop := ∀ (p : Game.Setup L) H S u a ℓ, p.Ok →
  ∃ w : Wrap (Real.keeps (RG := Ask.Reply) S a fun x => call (Ask.hash x)) Public Forgery Forgery,
    w.Ok Hashed.oracle (· matches .hash _) 1 ∧ Solvers.Undrawn w.first ∧ (∀ x s, Solvers.Undrawn (w.host x s)) ∧
    (∀ y s, Solvers.Undrawn (w.last y s)) ∧ ∀ 𝒜 : Hashed.Adv L, Same (ofCoins (Hashed.sim p H S 𝒜 u)) (w.run fun v => ofCoins (𝒜 v)) ∧
      (Lazy.Brief L Hashed.oracle (Lazy.realAct L) a ℓ 𝒜 → w.Reads Hashed.oracle (fun v => ofCoins (𝒜 v)) ((2 ^ 47 + 4 * ℓ) * a))
/-- A quantum adversary that calls the game and the hash on `ω`. -/
abbrev Foe (L : Type) [Field L] := Attacker (Com × (Game.Rho → Arith.Mat)) (Hashed.Call (V L) ⊕ Omega) Reply Forgery
variable {L} in
/-- The counts of `Real.Counts`, with the hash on `ω` among the oracles. -/
def Counts (A : Foe L) (j q d h a : ℕ) : Prop := A.Counts calls
  (fun f => Stream calls (Sum.map Hashed.stem id) j f ∧ Marked (calls (L := L)) (· matches .inl (.hash _)) f) q d h a
/-- The game gives the adversary a chance. -/
def Enters : Prop := ∀ (p : Game.Setup L) H Ex S (A : Foe L),
  ∃ x, A.ChanceIn calls (fun _ => unif Common.Out) (fun 𝒜 => ofCoins (Hashed.real p H Ex S (seeded 𝒜) forged)) x
/-- For each adversary within its counts and each η, some program stands for it within η and meets the bound. -/
def Whole : Prop := Enters L ∧ Lazily L ∧ DrawsNothing L ∧ StandsApart ∧
  ∀ (p : Game.Setup L) H Ex (A : Foe L) j q d h a passes, p.Ok → 6 ≤ passes → Counts A j q d h a →
    A.Joined calls j q d h a fun 𝒜 => Real.Holds p H Ex q d h a passes (seeded 𝒜)
end Gyre.Async.Quantum.HashedSeeded
