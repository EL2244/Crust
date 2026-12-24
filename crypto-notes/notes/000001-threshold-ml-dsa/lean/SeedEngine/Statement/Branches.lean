import SeedEngine.Statement.Rows
import SeedEngine.Statement.Link

/-! # The engine on seeds: the coins of a whole batch

This file models the four calls of the hash in a batch as `proofs/seed-engine.md` lists them: the name, the chain over all
replies, the expansion of an opened coin, and the steps of a dealer's tree, which start at the digest of the round before its list.
`Branched` is the step from a bound for one round to a bound for each call. `BatchHashed` reads it for all check rings side by
side and for the trees of all dealers, after any number of earlier rounds, with shapes that read the name.

The oracle is classical. Values are functions of the name, its digest and the view, and these functions are fixed before the first
call. In the engine a corrupt party makes its seeds after calls of the hash, and carried wires are named by digests of earlier
batches. The step to values fixed ahead uses fresh salts, and it is not claimed here. `Statement.Ties` counts the luck of the
two opened coins with no early call, and `Statement.Check` counts blinds on fixed values. `Realizes` joins all these steps. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped ENNReal

/-- Names, digests, replies, dealers, opened values with the number of their coin, and expansions. Under each name and round a
reply may open a coin, and it holds a list of parts for each dealer, which is empty in most rounds. -/
structure Calling (Part : Type) where
  (Name Dg Str D O Wide : Type)
  [dg : Fintype Dg] [dg' : Nonempty Dg] [dealers : Fintype D] [opened : Fintype O] [wide : Fintype Wide] [wide' : Nonempty Wide]
  opens : Name → ℕ → Str → Option O
  lists : Name → ℕ → Str → D → List Part
  most : ℕ
  short : ∀ x r e p, (lists x r e p).length ≤ most

attribute [instance] Calling.dg Calling.dg' Calling.dealers Calling.opened Calling.wide Calling.wide'

namespace Calling
variable {Part : Type} (S : Calling Part) (Coins Coin : Type)

/-- The calls of the hash. -/
inductive Ask
  | name (x : S.Name)
  | chain (r : ℕ) (g : S.Dg) (e : S.Str)
  | coin (rid : S.Dg) (o : S.O)
  | link (g : S.Dg) (p : S.D) (i : ℕ) (h : S.Dg) (part : Part)

/-- A name gives a digest, the chain a digest and the coins of the round, an opened coin its expansion, and a step of a tree a
digest and one coin. -/
@[reducible] def Ans : S.Ask → Type
  | .name _ => S.Dg
  | .chain .. => S.Dg × Coins
  | .coin .. => S.Wide
  | .link .. => S.Dg × Coin

/-- The random oracle. -/
def oracle [Fintype Coins] [Nonempty Coins] [Fintype Coin] [Nonempty Coin] : Env S.Ask (S.Ans Coins Coin) :=
  Env.random fun
    | .name _ => (unif S.Dg : PMF S.Dg)
    | .chain .. => (unif (S.Dg × Coins) : PMF (S.Dg × Coins))
    | .coin .. => (unif S.Wide : PMF S.Wide)
    | .link .. => (unif (S.Dg × Coin) : PMF (S.Dg × Coin))

/-- What a round holds beside the coins of the chain: the reply, the expansion of a coin that it opens, and the parts of each
dealer with their coins. -/
structure Said where
  reply : S.Str
  wide : Option S.Wide
  tree : S.D → List (Part × Coin)

/-- The rounds so far. -/
abbrev View := List (S.Said Coin × Coins)

/-- The parts of dealer `p` with their coins, hashed from `h` after the parts `l`. Each call also holds `g` and `p`. -/
def grow (g : S.Dg) (p : S.D) : List Part → S.Dg → List (Part × Coin) → Prog S.Ask (S.Ans Coins Coin) (List (Part × Coin))
  | [], _, l => pure l
  | a :: parts, h, l => do
    let y : S.Dg × Coin ← call (Ask.link g p (l.length + 1) h a)
    grow g p parts y.1 (l ++ [(a, y.2)])

/-- The trees of these dealers, each from `h₀ = g`. -/
def trees (g : S.Dg) (lists : S.D → List Part) : List S.D → Prog S.Ask (S.Ans Coins Coin) (S.D → List (Part × Coin))
  | [] => pure fun _ => []
  | p :: ps => do
    let l ← S.grow Coins Coin g p (lists p) g []
    let z ← trees g lists ps
    pure (update z p l)

/-- The expansion of a coin, if the reply opens one. -/
def expand (rid : S.Dg) : Option S.O → Prog S.Ask (S.Ans Coins Coin) (Option S.Wide)
  | none => pure none
  | some o => do
    let a : S.Wide ← call (Ask.coin rid o)
    pure (some a)

/-- The replies `es` with all their coins, hashed from the digest `g` after the view `t`. -/
def walk (x : S.Name) (rid : S.Dg) : List S.Str → S.Dg → S.View Coins Coin → Prog S.Ask (S.Ans Coins Coin) (S.View Coins Coin)
  | [], _, t => pure t
  | e :: es, g, t => do
    let w ← S.expand Coins Coin rid (S.opens x (t.length + 1) e)
    let z ← S.trees Coins Coin g (S.lists x (t.length + 1) e) univ.toList
    let a : S.Dg × Coins ← call (Ask.chain (t.length + 1) g e)
    walk x rid es a.1 (t ++ [(⟨e, w, z⟩, a.2)])

variable {S Coins Coin}

/-- The program names an input and replies. It wins if the view meets `Wins`, or if in some round the parts of some dealer meet
`Proves`, which reads the rounds before. -/
def cheats (Wins : S.Name → S.Dg → S.View Coins Coin → Prop)
    (Proves : S.Name → S.Dg → S.View Coins Coin → S.D → List (Part × Coin) → Prop)
    (A : Prog S.Ask (S.Ans Coins Coin) (S.Name × List S.Str)) : Prog S.Ask (S.Ans Coins Coin) Prop := do
  let y ← A
  let g : S.Dg ← call (Ask.name y.1)
  let t ← S.walk Coins Coin y.1 g y.2 g []
  pure (Wins y.1 g t ∨ ∃ before r rest p, t = before ++ r :: rest ∧ Proves y.1 g before p (r.1.tree p))
end Calling

/-- The empty list is no win, and uniform coins turn a list that is no win into a win with chance at most `ε`, whatever the new
entry. -/
def Rarely {E C : Type} [Fintype C] [Nonempty C] (Wins : List (E × C) → Prop) (ε : ℝ≥0∞) : Prop :=
  ¬ Wins [] ∧ ∀ t e, ¬ Wins t → mean (unif C) (fun c => ind (Wins (t ++ [(e, c)]))) ≤ ε

/-- **From rounds to calls, with trees and opened coins.** Let each round of the chain and each step of a tree give a win with
chance at most `ε`. A program whose run makes at most `Q` calls in all, with those of the check, wins with chance at most
`Q ε + 2 Q² / |Dg|`. The test on the chain may read the expansions and the coins of the trees. -/
def Branched : Prop := ∀ (Part Coins Coin : Type) [Fintype Part] [Fintype Coins] [Nonempty Coins] [Fintype Coin] [Nonempty Coin]
  (S : Calling Part) (Wins : S.Name → S.Dg → S.View Coins Coin → Prop)
  (Proves : S.Name → S.Dg → S.View Coins Coin → S.D → List (Part × Coin) → Prop) (ε : ℝ≥0∞),
  (∀ x g, Rarely (Wins x g) ε) → (∀ x g t p, Rarely (Proves x g t p) ε) →
  ∀ (A : Prog S.Ask (S.Ans Coins Coin) (S.Name × List S.Str)) (Q : ℕ), (Calling.cheats Wins Proves A).Calls (fun _ => true) Q →
    (S.oracle Coins Coin).law (Calling.cheats Wins Proves A) True ≤ Q * ε + 2 * Q ^ 2 / Fintype.card S.Dg

/-! ## All rings side by side -/

/-- The check rings with their nodes, the slots, the indices of weights and the names of rows. -/
structure Rings where
  (Rg σ A B R : Type)
  [rings : Fintype Rg] [slots : Fintype σ] [left : Fintype A] [right : Fintype B] [rows : Fintype R]
  Λ : Rg → Type
  [ring : ∀ c, CommRing (Λ c)] [isLocal : ∀ c, IsLocalRing (Λ c)] [fin : ∀ c, Fintype (Λ c)]
  node : ∀ c, ℕ → Λ c
  base : σ

attribute [instance] Rings.rings Rings.slots Rings.left Rings.right Rings.rows Rings.ring Rings.isLocal Rings.fin

/-- The coins of one round: for each ring two vectors of weights and the coin of a level. -/
abbrev Rings.Coins (G : Rings) : Type := (c : G.Rg) → ((G.A → G.Λ c) × (G.B → G.Λ c)) × G.Λ c

/-- The check on values. The name fixes the number `r₀ - 1` of earlier rounds, the number of rounds with levels, which rings
fold, the block counts, the groups and scales of rows, and how a reply is read. Rows and the first claim also read the earlier
rounds with their coins and the last reply of the program. A row that a name does not use is zero. -/
structure Checking (G : Rings) (Name Dg Str : Type) where
  earlier : Name → ℕ
  height : Name → ℕ
  folds : Name → G.Rg → Prop
  blocks : Name → G.Rg → List ℕ
  group : Name → G.Rg → G.R → G.A × Option G.B
  scale : Name → (c : G.Rg) → G.R → G.Λ c
  rows : Name → Dg → List (Str × G.Coins) → Str → (c : G.Rg) → G.R → G.Λ c
  start : Name → Dg → List (Str × G.Coins) → Str → (c : G.Rg) → (G.R → G.Λ c) → Triple G.σ (G.Λ c)
  mask : Name → Dg → (c : G.Rg) → ℕ → ℕ → G.Λ c
  kept : Name → (c : G.Rg) → Str → ℕ → G.Λ c
  opened : Name → (c : G.Rg) → Str → G.σ → G.Λ c

namespace Checking
variable {G : Rings} {Name Dg Str : Type} (F : Checking G Name Dg Str)

/-- Distinct nodes, block counts up to eight, levels that end before Open, groups that false rows make false, and a first claim
whose error is the weighted sum of the rows. -/
def Ok : Prop := (∀ c, Nodes (G.node c)) ∧ ∀ x c, (∀ b ∈ F.blocks x c, 1 ≤ b ∧ b ≤ 8) ∧ (F.blocks x c).length ≤ F.height x ∧
  ∀ g t e, Separates (F.group x c) (F.scale x c) (F.rows x g t e c) ∧
    (F.folds x c → ∀ ω, (F.start x g t e c ω).error (F.blocks x c).prod = ∑ p, ω p * F.rows x g t e c p)

/-- The view holds the earlier rounds, the last reply of the program with the weights, and later rounds. In a ring that folds, a
row, a kept value or an opened value is false and all tested wires are zero. In a ring that does not fold, a row is false and the
weighted sum of the rows is zero. -/
def Fooled (x : Name) (g : Dg) (t : List (Str × G.Coins)) : Prop :=
  ∃ before e α rest c, t = before ++ (e, α) :: rest ∧ before.length = F.earlier x ∧
    let ω := weigh (F.group x c) (F.scale x c) (α c).1
    if F.folds x c then
      let first := F.start x g before e c ω
      let step (l : ℕ) := (rest[l]?.map fun r => (fun m => F.mask x g c l m + F.kept x c r.1 m, (r.2 c).2)).getD 0
      let d := Triple.levels (G.node c) G.base (F.blocks x c) first step
      ∃ last ∈ rest[F.height x]?, (F.rows x g before e c ≠ 0 ∨ ¬ first.Kept (G.node c) G.base (F.blocks x c) step ∨
        F.opened x c last.1 ≠ fun s => d.X s 0) ∧ ∀ i, ∑ s, d.tested (F.opened x c last.1) i s = 0
    else F.rows x g before e c ≠ 0 ∧ ∑ p, ω p * F.rows x g before e c p = 0

/-- The number of roots that one call can meet in a ring: 14 if some ring folds under some name, and else 2. -/
def roots : ℕ := if ∃ x c, F.folds x c then 14 else 2
end Checking

/-- The lists of all dealers, on values. The name fixes the depth of each tree. Leaves and the first claim also read the rounds
before the list. -/
structure Proving (Name Dg View D K : Type) where
  depth : Name → D → ℕ
  leaves : Name → Dg → View → D → List Bool → K
  first : Name → Dg → View → D → K
  mask : Name → Dg → D → ℕ → K × K

/-- The leaves of dealer `p` do not multiply to the first claim, and all own claims of its list hold. -/
def Proving.Fooled {Name Dg View D K : Type} [CommRing K] (L : Proving Name Dg View D K) (x : Name) (g : Dg) (t : View) (p : D)
    (l : List ((K × K) × K)) : Prop :=
  l.length = parts (L.depth x p) ∧ ∏ y : List.Vector Bool (L.depth x p), L.leaves x g t p y.toList ≠ L.first x g t p ∧
    Accepts (L.leaves x g t p) (L.depth x p) (L.first x g t p) (fun i => L.mask x g p i + (l[i]?.map Prod.fst).getD 0)
      fun i => (l[i]?.map Prod.snd).getD 0

/-- **The hashed coins of a batch** (the lucky calls of the chain and the trees in Lemma 4, on values fixed ahead). A program with
at most `Q` calls in all, with those of the check, fools the check in some ring or proves a false product for some dealer with
chance at most `Q ε + 2 Q² / |Dg|`. Here `ε` is the larger of `2 / |K|` and the sum of `14 / k` over the rings, with 2 for 14 if
no ring folds. -/
def BatchHashed : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Fintype K] (S : Calling (K × K)) (G : Rings)
  (F : Checking G S.Name S.Dg (S.Said K)), F.Ok → ∀ (L : Proving S.Name S.Dg (S.View G.Coins K) S.D K)
  (P : Prog S.Ask (S.Ans G.Coins K) (S.Name × List S.Str)) (Q : ℕ),
    (Calling.cheats F.Fooled L.Fooled P).Calls (fun _ => true) Q →
      (S.oracle G.Coins K).law (Calling.cheats F.Fooled L.Fooled P) True ≤
        Q * max (∑ c, (F.roots : ℝ≥0∞) / residues (G.Λ c)) (2 / Fintype.card K) + 2 * Q ^ 2 / Fintype.card S.Dg

end SeedEngine
