import Common.OracleGames.Proof.CoinCountPure
import Quantum.Statement.Tell
import Common.Prog
/-! # Controls and witnesses for Squared and Opens against quantum adversaries

Each adversary makes flagged calls and meets the premise of SquaredRule or OpensRule, where each point is its own stem. -/
noncomputable section
namespace Quantum
open Classical Common Common.Tell
/-- The adversary has the counts j, q, d and h, and fails Squared at the values c and m. -/
def Breaks (j q d h : ℕ) (c m : ℝ) : Prop := ∃ (Q α : Type) (R : Q → Type)
  (A : Attacker Unit (Bool × Q) (fun c => R c.2) α) (o : Q → Bool),
  A.Meets (asks o) (Stems (asks o) (Prod.map id id) · [] j) q d h ∧ ¬ Squared o id (A.shadow ()) c m
/-- One slot in one layer, where SquaredRule gives c = 2 and m = 0. The value c = 3/2 fails, and so do the values c = 0
and m = 1 of one classical ask. -/
def SquaredTight : Prop := Breaks 1 1 1 0 (3 / 2) 0 ∧ Breaks 1 1 1 0 0 1
/-- One classical ask, where SquaredRule gives c = 0 and m = 1. The value m = 0 fails. -/
def SquaredNeedsAsks : Prop := Breaks 0 0 0 1 0 0
/-- Two layers of one slot, where SquaredRule gives c = 4. The value 2 sqrt(j q), with no factor d, fails. -/
def SquaredNeedsDepth : Prop := Breaks 1 2 2 0 (2 * √(1 * 2)) 0
/-- Some game in the range of Opens has k keys, and D has the gap g there. -/
def Gap {Q α : Type} {R : Q → Type} (o : Q → Bool) (D : Player R α) (k : ℕ) (g : ℝ) : Prop :=
  ∃ (Q' M Z Y J K C : Type) (R' : Q' → Type) (_ : Fintype Z) (_ : Nonempty Z) (_ : Fintype Y) (_ : Nonempty Y) (_ : Fintype J)
    (_ : Fintype K) (_ : Nonempty K) (o' : Q' → Bool) (an : (x : Q) → M → Common.Coin.Prog Q' R' (R x × M)) (m₀ : M)
    (G : Opening R' Z Y J K C) (win : α × M → List Q' → Prop), Passes o o' an ∧ G.Law ∧ Fintype.card K = k ∧
    let Pr b := chanceOn o' (G.step b) G.oracle [] (via o an D m₀) fun a _ => win a
    Pr true - Pr false = g
/-- One slot in one layer gains 31/256 on 32 keys. The bound of OpensRule there is 16/32, and one classical ask has the
bound 1/32. -/
def OpensLives : Prop := ∃ (Q α : Type) (R : Q → Type) (A : Attacker Unit (Bool × Q) (fun c => R c.2) α) (o : Q → Bool),
  A.Meets (asks o) (Stems (asks o) (Prod.map id id) · [] 1) 1 1 0 ∧ Gap o (A.shadow ()) 32 (31 / 256)
end Quantum
