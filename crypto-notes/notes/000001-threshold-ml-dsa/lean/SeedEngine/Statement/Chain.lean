import SeedEngine.Statement.Check
import Common.Oracle

/-! # The engine on seeds: coins from a chain of digests

Each coin is hashed from the digest of all earlier replies and the new reply. `Hashed` is the step from a bound for one round
to a bound for each call of the oracle, for any protocol whose values are fixed before the first call. The oracle is classical. A
transcript is *caught* while it is no win.

`FoldsHashed` and `AtOnceHashed` read this step for the check of one ring in its simplest form: the last reply of the program
is the first reply of the chain, all names have one shape, weights are products `α_a α'_b`, and a win starts from a false row.
`BatchHashed` in `Statement.Branches` has earlier rounds, all rings, the trees of all dealers, shapes that read the name, weights
by groups, and false kept or opened values. In the engine a corrupt party makes its seeds after calls of the hash, and the step
from there to values fixed before the first call is not claimed. Lemma 4 of `proofs/seed-engine.md` as a whole is not claimed in
this file. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped ENNReal

/-- Calls of the oracle: a name, or a step from a digest on a reply. -/
inductive Hashing (Name Dg Str : Type)
  | name (x : Name)
  | step (r : ℕ) (g : Dg) (e : Str)

namespace Hashing
variable {Name Dg Str : Type} (Coins : Type)

/-- A name gives a digest, and a step gives a digest and coins. -/
@[reducible] def Ans : Hashing Name Dg Str → Type
  | .name _ => Dg
  | .step .. => Dg × Coins

/-- The random oracle. -/
def oracle [Fintype Dg] [Nonempty Dg] [Fintype Coins] [Nonempty Coins] : Env (Hashing Name Dg Str) (Ans Coins) :=
  Env.random fun | .name _ => (unif Dg : PMF Dg) | .step .. => (unif (Dg × Coins) : PMF (Dg × Coins))

/-- The replies `es` with their coins, hashed from the digest `g` after the transcript `t`. -/
def walk : List Str → Dg → List (Str × Coins) → Prog (Hashing Name Dg Str) (Ans Coins) (List (Str × Coins))
  | [], _, t => pure t
  | e :: es, g, t => do
    let a : Dg × Coins ← call (Hashing.step (t.length + 1) g e)
    walk es a.1 (t ++ [(e, a.2)])

/-- The program names an input and replies. It wins if the transcript is not `Caught`, a test that may read the name. -/
def cheats (Caught : Name → Dg → List (Str × Coins) → Prop)
    (A : Prog (Hashing Name Dg Str) (Ans Coins) (Name × List Str)) : Prog (Hashing Name Dg Str) (Ans Coins) Prop := do
  let y ← A
  let g : Dg ← call (Hashing.name y.1)
  let t ← walk Coins y.2 g []
  pure (¬ Caught y.1 g t)
end Hashing

/-- **From rounds to calls.** Let the empty transcript be caught, and let uniform coins free a caught transcript with chance at
most `ε`, whatever the reply. A program whose run makes at most `Q` calls in all wins with chance at most `Q ε + 2 Q² / |Dg|`. -/
def Hashed : Prop := ∀ (Name Dg Str Coins : Type) [Fintype Dg] [Nonempty Dg] [Fintype Coins] [Nonempty Coins]
  (Caught : Name → Dg → List (Str × Coins) → Prop) (ε : ℝ≥0∞), (∀ x g, Caught x g []) →
  (∀ x g t e, Caught x g t → mean (unif Coins) (fun c => ind (¬ Caught x g (t ++ [(e, c)]))) ≤ ε) →
  ∀ (A : Prog _ (Hashing.Ans Coins) (Name × List Str)) (Q : ℕ), (Hashing.cheats Coins Caught A).Calls (fun _ => true) Q →
    (Hashing.oracle Coins).law (Hashing.cheats Coins Caught A) True ≤ Q * ε + 2 * Q ^ 2 / Fintype.card Dg

/-- The check of one ring on values, with one shape for all names. Under each name and first reply of the chain, `rows` are the values of the rows, `start` is the claim for
given weights, and `mask i m` is the mask of the kept value at level `i` and node `m`. -/
structure Folding (Name Dg Str σ Λ A B R : Type) where
  node : ℕ → Λ
  base : σ
  blocks : List ℕ
  pair : R ↪ A × B
  rows : Name → Dg → Str → R → Λ
  start : Name → Dg → Str → (R → Λ) → Triple σ Λ
  mask : Name → Dg → ℕ → ℕ → Λ
  /-- The reply that a string holds at a level, by node. -/
  kept : Str → ℕ → Λ
  /-- The reply that a string holds at Open, by slot. -/
  opened : Str → σ → Λ

namespace Folding
variable {Name Dg Str σ Λ A B R : Type} [CommRing Λ] [Fintype σ] [Fintype R] (F : Folding Name Dg Str σ Λ A B R)

/-- Distinct nodes, block counts up to eight, and a claim whose error is the weighted sum of the rows. -/
def Ok : Prop := Nodes F.node ∧ (∀ b ∈ F.blocks, 1 ≤ b ∧ b ≤ 8) ∧
  ∀ x g e ω, (F.start x g e ω).error F.blocks.prod = ∑ p, ω p * F.rows x g e p

/-- The transcript holds the first reply, the levels and Open. A row is false, and all tested wires are zero. -/
def Fooled (x : Name) (g : Dg) (t : List (Str × ((A → Λ) × (B → Λ)) × Λ)) : Prop :=
  ∃ e α z rest last, t = (e, α, z) :: rest ++ [last] ∧ rest.length = F.blocks.length ∧ F.rows x g e ≠ 0 ∧
    ∀ i, ∑ s, (Triple.levels F.node F.base F.blocks (F.start x g e fun p => α.1 (F.pair p).1 * α.2 (F.pair p).2)
      fun l => (rest[l]?.map fun r => (fun m => F.mask x g l m + F.kept r.1 m, r.2.2)).getD 0).tested (F.opened last.1) i s = 0

/-- The form with no fold: a row is false, and the weighted sum of the rows is zero. -/
def FooledAtOnce (x : Name) (g : Dg) (t : List (Str × ((A → Λ) × (B → Λ)) × Λ)) : Prop :=
  ∃ e α z, t = [(e, α, z)] ∧ F.rows x g e ≠ 0 ∧ ∑ p, α.1 (F.pair p).1 * α.2 (F.pair p).2 * F.rows x g e p = 0
end Folding

/-- **Folds under hashed coins.** A program with at most `Q` calls in all gets a false row past the weights, the levels and Open
with chance at most `14 Q / k + 2 Q² / |Dg|`. -/
def FoldsHashed : Prop := ∀ (Name Dg Str σ Λ A B R : Type) [Fintype Dg] [Nonempty Dg] [CommRing Λ] [IsLocalRing Λ] [Fintype Λ]
  [Fintype σ] [Fintype A] [Fintype B] [Fintype R] (F : Folding Name Dg Str σ Λ A B R), F.Ok →
  ∀ (P : Prog _ (Hashing.Ans (((A → Λ) × (B → Λ)) × Λ)) (Name × List Str)) (Q : ℕ),
    (Hashing.cheats _ (fun x g t => ¬ F.Fooled x g t) P).Calls (fun _ => true) Q →
      (Hashing.oracle _).law (Hashing.cheats _ (fun x g t => ¬ F.Fooled x g t) P) True ≤
        14 * Q / residues Λ + 2 * Q ^ 2 / Fintype.card Dg

/-- **No fold.** If the weighted sum of the rows, which is the error, is tested at once, a program with at most `Q` calls in all gets
a false row past it with chance at most `2 Q / k + 2 Q² / |Dg|`. -/
def AtOnceHashed : Prop := ∀ (Name Dg Str σ Λ A B R : Type) [Fintype Dg] [Nonempty Dg] [CommRing Λ] [IsLocalRing Λ] [Fintype Λ]
  [Fintype A] [Fintype B] [Fintype R] (F : Folding Name Dg Str σ Λ A B R)
  (P : Prog _ (Hashing.Ans (((A → Λ) × (B → Λ)) × Λ)) (Name × List Str)) (Q : ℕ),
    (Hashing.cheats _ (fun x g t => ¬ F.FooledAtOnce x g t) P).Calls (fun _ => true) Q →
      (Hashing.oracle _).law (Hashing.cheats _ (fun x g t => ¬ F.FooledAtOnce x g t) P) True ≤
        2 * Q / residues Λ + 2 * Q ^ 2 / Fintype.card Dg

end SeedEngine
