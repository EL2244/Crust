import RobustTools.Statement.Keys
import SeedEngine.Statement.Chain
/-! # Tools for robust signers on seeds: statements, and steps 1 to 3 of an account

In an *account* a party `j` proves that rows on its own points are zero. A *hand* holds the points of one holder on the wires of a ring,
and it may have any type. A row is a sum of products of affine functions of the hand, plus an affine function. The prover folds
all rows into one affine form `Δ`, with coins from a chain of digests that starts at the digest `st` of the statement. All rings run side
by side on one chain. This file holds these steps, part (a) of Lemma A, and the algebra of part (c).

**Departures from proofs/exact-robust.md.** A block count may be 1. The values `x` of all rings go in one last part, which is hashed even if no ring
has a product. Each input has an inner form on the hand alone, and a row of its own that joins no other row. Statements and parts are typed inputs of the hash. All coins come with the answer
of the call that gives their digest, where specs/exact-robust.md expands them by a further call, and a step reads its round. Each product of each row is folded by itself, in blocks whose length is the product of the later counts. So an account of that specification with a grid is no case of this form, and `Statement/Grids` has its form. The refusals of a
holder on the form of a summary have no claim here: a statement that they admit is taken as `Valid` and `Straight`. A first call on a
statement before its set-up or its stored wires exist can name no true points, and `AccountsSound` does not cover such a statement. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Points Triple Nodes Meets Hashing residues)
open scoped ENNReal

/-- A function of a hand and of further elements is *affine* over a space `A` of forms on hands if it is a form of `A` plus a linear function
of the further elements. -/
def Affine {η J K : Type} [CommRing K] (A : Submodule K (η → K)) (φ : η × (J → K) → K) : Prop :=
  ∃ a ∈ A, ∃ l : (J → K) →ₗ[K] K, ∀ u v, φ (u, v) = a u + l v
/-- A form of degree two or less: products and a rest. -/
structure Quad (η K : Type) where (prods : List ((η → K) × (η → K))) (rest : η → K)
/-- The masks of an account: for each input, for each kept value by level and node, and `x₀`. -/
inductive Mask | input (i : ℕ) | level (l m : ℕ) | last
/-- The statement in one ring: inner forms, each of which takes an input, rows that read the hand and the wires of inputs, and block
counts. The first `small` inputs lie in the ring of points, and the others are whole elements of the check ring. -/
structure Claim (η K : Type) where (inner : List (Quad η K)) (small : ℕ) (rows : List (Quad (η × (ℕ → K)) K)) (blocks : List ℕ)

section OneRing
variable {η K : Type} [CommRing K]
def Quad.eval (q : Quad η K) (u : η) : K := (q.prods.map fun y => y.1 u * y.2 u).sum + q.rest u
/-- All factors and the rest meet a test. -/
def Quad.All (q : Quad η K) (test : (η → K) → Prop) : Prop := (∀ y ∈ q.prods, test y.1 ∧ test y.2) ∧ test q.rest
/-- The row of input `i`: its inner form less its wire. -/
def Quad.less (q : Quad η K) (i : ℕ) : Quad (η × (ℕ → K)) K :=
  ⟨q.prods.map fun y => (fun v => y.1 v.1, fun v => y.2 v.1), fun v => q.rest v.1 - v.2 i⟩
namespace Claim
variable (x : Claim η K)
/-- A hand with its masks gives for each input the wire `μ + e`. -/
def wires (h : η × (Mask → K)) (e : ℕ → K) : η × (ℕ → K) := (h.1, fun i => if i < x.inner.length then h.2 (.input i) + e i else 0)
/-- All rows, with their numbers. -/
def all : List (Quad (η × (ℕ → K)) K × ℕ) := (x.inner.mapIdx (fun i q => q.less i) ++ x.rows).zipIdx
/-- All products, each with the number of its row. -/
def products : List (ℕ × (η × (ℕ → K) → K) × (η × (ℕ → K) → K)) := x.all.flatMap fun y => y.1.prods.map (y.2, ·)
/-- The ring has no product. -/
def Plain : Prop := x.products = []
/-- All rows are zero on the wires `v`. -/
def Holds (v : η × (ℕ → K)) : Prop := ∀ y ∈ x.all, y.1.eval v = 0
/-- At most `cap` rows, and block counts that fold to one wire. -/
def Ok (cap : ℕ) : Prop := x.all.length ≤ cap ∧
  if x.Plain then x.blocks = [] else (∀ b ∈ x.blocks, 1 ≤ b ∧ b ≤ 8) ∧ x.products.length < x.blocks.prod
/-- The first claim for the weights `ω`: the left factors times their weights and then `x₀`, the right factors, and minus the rests. -/
def start (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) : Triple Unit K where
  X _ k := (x.products.map (fun y => ω y.1 * y.2.1 v) ++ [x₀]).getD k 0
  Y _ k := (x.products.map fun y => y.2.2 v).getD k 0
  Z _ := -(x.all.map fun y => ω y.2 * y.1.rest v).sum
end Claim
end OneRing

/-- The check rings with their hands, the forms of degree one on hands, the nodes, and the pairs that number up to `cap` rows. -/
structure Checks where
  Rg : Type
  (K η A B : Rg → Type)
  [rings : Fintype Rg] [ring : ∀ c, CommRing (K c)] [isLocal : ∀ c, IsLocalRing (K c)] [fin : ∀ c, Fintype (K c)]
  [left : ∀ c, Fintype (A c)] [right : ∀ c, Fintype (B c)]
  forms : ∀ c, Submodule (K c) (η c → K c)
  node : ∀ c, ℕ → K c
  pair : ∀ c, ℕ → A c × B c
  cap : ℕ

attribute [instance] Checks.rings Checks.ring Checks.isLocal Checks.fin Checks.left Checks.right

namespace Checks
variable (G : Checks)
/-- Constants are forms, the first fifteen nodes have unit differences, and each row has a pair of weights of its own. -/
def Ok : Prop := ∀ c, 1 ∈ G.forms c ∧ Nodes (G.node c) ∧ Set.InjOn (G.pair c) (Set.Iio G.cap)
abbrev Statement := (c : G.Rg) → Claim (G.η c) (G.K c)
/-- A hand with its masks, in one ring and in all rings. -/
abbrev Held (c : G.Rg) := G.η c × (Mask → G.K c)
abbrev Hand := (c : G.Rg) → G.Held c
/-- A part of the message: the inputs, the kept values of a level by node, or `x` at the place 0. -/
abbrev Part := (c : G.Rg) → ℕ → G.K c
/-- The coins of a call: two vectors of weights, and the coin of a level or `ϑ`. -/
abbrev Coins := (c : G.Rg) → ((G.A c → G.K c) × (G.B c → G.K c)) × G.K c
/-- The parts so far, with their coins. -/
abbrev Talk := List (G.Part × G.Coins)
variable {G} (S : G.Statement) (t : G.Talk) (c : G.Rg)
def Valid : Prop := ∀ c, (S c).Ok G.cap
/-- Each row has degree two or less. -/
def Straight : Prop := ∀ c, ∀ y ∈ (S c).all, y.1.All (Affine (G.forms c))
/-- The number of levels. The message has `depth + 2` parts. -/
def depth : ℕ := univ.sup fun c => (S c).blocks.length
def said (n : ℕ) : ℕ → G.K c := (t[n]?.map (·.1 c)).getD 0
def coin (n : ℕ) : G.K c := (t[n]?.map fun y => (y.2 c).2).getD 0
def omega (p : ℕ) : G.K c := (t[0]?.map fun y => (y.2 c).1.1 (G.pair c p).1 * (y.2 c).1.2 (G.pair c p).2).getD 0
/-- The claim after `n` levels, on the hand `h`. A kept value is its mask plus its input. -/
def folded (h : G.Held c) : ℕ → Triple Unit (G.K c)
  | 0 => (S c).start (omega t c) ((S c).wires h (said t c 0)) (h.2 .last)
  | n + 1 => (folded h n).next (G.node c) ((S c).blocks.getD n 0) ((S c).blocks.drop (n + 1)).prod ()
      (fun m => h.2 (.level n m) + said t c (n + 1) m) (coin t c (n + 1))
/-- `Δ = x Y - Z + ϑ (X - x)`, or `-Z` in a ring with no product. -/
def delta (h : G.Held c) : G.K c :=
  let d := folded S t c h (S c).blocks.length
  let x := said t c (depth S + 1) 0
  if (S c).Plain then -d.Z () else x * d.Y () 0 - d.Z () + coin t c (depth S + 1) * (d.X () 0 - x)
/-- The places of part `n` that are in use. -/
def Used (n m : ℕ) : Prop :=
  if n = 0 then m < (S c).inner.length else if n ≤ depth S then 1 ≤ m ∧ m + 1 < 2 * (S c).blocks.getD (n - 1) 0 else m = 0 ∧ ¬ (S c).Plain
/-- The next part of an honest prover with the hand `h`. -/
def part (h : G.Hand) : G.Part := fun c m =>
  let n := t.length
  if Used S c n m then
    if n = 0 then ((S c).inner[m]?.map (·.eval (h c).1)).getD 0 - (h c).2 (.input m)
    else if n ≤ depth S then (folded S t c (h c) (n - 1)).part (G.node c) ((S c).blocks.getD (n - 1) 0) ((S c).blocks.drop n).prod
      (G.node c m) () - (h c).2 (.level (n - 1) m)
    else (folded S t c (h c) (S c).blocks.length).X () 0
  else 0
/-- The coin of a level meets a node. -/
def Stops : Prop := ∃ c, ∃ n < (S c).blocks.length, n + 1 < t.length ∧ Meets (G.node c) (coin t c (n + 1))
/-- All rows are zero on the hand, with the inputs `e`. -/
def Sound (h : G.Hand) (e : G.Part) : Prop := ∀ c, (S c).Holds ((S c).wires (h c) (e c))

section Steps
variable {Q Dg : Type} {R : Q → Type} (hash : ℕ → Dg → G.Part → Prog Q R (Dg × G.Coins))
/-- Up to `n` more parts from `next`, each hashed with the last digest. It stops at a node. -/
def talk (next : G.Talk → Prog Q R G.Part) : ℕ → Dg → G.Talk → Prog Q R (Option G.Talk)
  | 0, _, t => pure (some t)
  | n + 1, g, t => do
    let e ← next t
    let a ← hash (t.length + 1) g e
    if Stops S (t ++ [(e, a.2)]) then pure none else talk next n a.1 (t ++ [(e, a.2)])
/-- Steps 1 and 2: the message of an honest prover with its coins. It sends nothing if a row is not zero on its points. -/
def prove (h : G.Hand) (st : Dg) : Prog Q R (Option G.Talk) :=
  if Sound S h (part S [] h) then talk S hash (fun t => pure (part S t h)) (depth S + 2) st [] else pure none
end Steps

/-- The error of the claim after the parts so far, and `Δ` after the last one. -/
def slip (h : G.Held c) : G.K c :=
  if t.length ≤ depth S + 1 then
    let n := min (t.length - 1) (S c).blocks.length
    (folded S t c h n).error (if (S c).Plain then 0 else ((S c).blocks.drop n).prod)
  else delta S t c h
/-- In each ring with a false row the error is not zero. -/
def Caught (h : G.Hand) : Prop := t = [] ∨ ∀ c, ¬ (S c).Holds ((S c).wires (h c) (said t c 0)) → slip S t c (h c) ≠ 0
/-- A whole message on a valid statement has a false row in a ring where `Δ` is zero. -/
def Fooled (h : G.Hand) : Prop :=
  Valid S ∧ t.length = depth S + 2 ∧ ∃ c, ¬ (S c).Holds ((S c).wires (h c) (said t c 0)) ∧ delta S t c (h c) = 0
variable (G) in
/-- The sum of `14/k` over the rings. -/
def perCall : ℝ≥0∞ := ∑ c, 14 / (residues (G.K c) : ℝ≥0∞)
end Checks
open Checks

/-- The hands of the holders in `M` *fit* degree `d`: each form and each further element has its points on one polynomial. -/
def Fit {H η J K : Type} [CommRing K] (π : Points H K) (A : Submodule K (η → K)) (M : Set H) (d : ℕ) (h : H → η × (J → K)) : Prop :=
  (∀ a ∈ A, Lies π M d fun l => a (h l).1) ∧ ∀ i, Lies π M d fun l => (h l).2 i

/-- **An affine form keeps a sharing.** -/
def AffineLies : Prop := ∀ (H η J K : Type) [CommRing K] (π : Points H K) (A : Submodule K (η → K)) (M : Set H) (d : ℕ)
  (φ : η × (J → K) → K) (h : H → η × (J → K)), Affine A φ → Fit π A M d h → Lies π M d fun l => φ (h l)

/-- Two functions differ by a constant. -/
def Alike {η K : Type} [CommRing K] (φ ψ : η → K) : Prop := ∃ k, ∀ u, φ u = ψ u + k

/-- **A summary fixes `Δ`.** It is affine. Up to its constant term it reads only the rows without their constants, the number of inputs, the
block counts, the coins and `x`, and no input. -/
def DeltaForm : Prop := ∀ (G : Checks) (S S' : G.Statement) (t t' : G.Talk) (c : G.Rg), G.Ok → Straight S →
  Affine (G.forms c) (delta S t c) ∧ ((∀ c, (S c).blocks = (S' c).blocks) → (S c).inner.length = (S' c).inner.length →
    List.Forall₂ (fun y y' => List.Forall₂ (fun z z' => Alike z.1 z'.1 ∧ Alike z.2 z'.2) y.1.prods y'.1.prods ∧ Alike y.1.rest y'.1.rest)
      (S c).all (S' c).all →
    t.map (·.2 c) = t'.map (·.2 c) → said t c (depth S + 1) 0 = said t' c (depth S + 1) 0 → Alike (delta S t c) (delta S' t' c))

/-- **A true account has `Δ(j) = 0`** (Lemma A (c), second half), on all coins. -/
def TrueAccount : Prop := ∀ (G : Checks) (S : G.Statement) (t : G.Talk) (h : G.Hand), G.Ok → Valid S → t.length = depth S + 2 →
  (∀ n (hn : n < t.length), t[n].1 = part S (t.take n) h) → Sound S h (part S [] h) → ∀ c, delta S t c (h c) = 0

/-- **Each call frees a false account with chance at most `14/k` for each ring** (Lemma A (a), round by round), and a whole message that
is caught is not fooled. -/
def AccountRounds : Prop := ∀ (G : Checks) (S : G.Statement) (t : G.Talk) (h : G.Hand), G.Ok → Valid S → Caught S t h →
  ¬ Fooled S t h ∧ ∀ e, mean (unif G.Coins) (fun a => ind (¬ Caught S (t ++ [(e, a)]) h)) ≤ G.perCall

/-- **An honest prover rarely stops:** the coins of a call meet a node with chance at most `15/k` for each ring. -/
def StopsRarely : Prop := ∀ (G : Checks) (S : G.Statement) (t : G.Talk) (e : G.Part), ¬ Stops S t →
  mean (unif G.Coins) (fun a => ind (Stops S (t ++ [(e, a)]))) ≤ ∑ c, 15 / (residues (G.K c) : ℝ≥0∞)

/-! ## Values that are named at the first call on a statement -/

namespace Named
variable {Name Val Dg Str : Type} (Coins : Type)
/-- The calls of a program: a name with values, or a step of the chain. -/
inductive Ask (Name Val Dg Str : Type) | name (x : Name) (v : Val) | step (r : ℕ) (g : Dg) (e : Str)
@[reducible] def Ask.Ans : Ask Name Val Dg Str → Type | .name .. => Dg | .step .. => Dg × Coins
/-- The hash reads the name alone, and the game keeps the values of the first call on each name. -/
def keep : (z : Ask Name Val Dg Str) → (Name → Option Val) → Prog (Hashing Name Dg Str) (Hashing.Ans Coins) (z.Ans Coins × (Name → Option Val))
  | .name x v, s => (·, update s x (s x <|> some v)) <$> call (Hashing.name x)
  | .step r g e, s => (·, s) <$> call (Hashing.step r g e)
/-- The program names an input and replies. It wins if it has named values there, and the transcript meets `Wins` on them. -/
def cheats (Wins : Name → Val → Dg → List (Str × Coins) → Prop) (A : Prog (Ask Name Val Dg Str) (Ask.Ans Coins) (Name × List Str)) :
    Prog (Hashing Name Dg Str) (Hashing.Ans Coins) Prop := do
  let (y, s) ← A.serve (keep Coins) fun _ => none
  let g : Dg ← call (Hashing.name y.1)
  let t ← Hashing.walk Coins y.2 g []
  pure (∃ v, s y.1 = some v ∧ Wins y.1 v g t)
end Named

/-- **Accounts are sound under hashed coins** (Lemma A (a), as a game). A name fixes a statement. With its first call on a name, the
program names the true points of the prover and its masks under each digest. With at most `Q` calls in all, it gets `Δ(j) = 0` on a
false row with chance at most `Q Σ 14/k + 2 Q² / |Dg|`. -/
def AccountsSound : Prop := ∀ (G : Checks) (Name Dg : Type) [Fintype Dg] [Nonempty Dg] (claim : Name → G.Statement), G.Ok →
  ∀ (A : Prog (Named.Ask Name (Dg → G.Hand) Dg G.Part) (Named.Ask.Ans G.Coins) (Name × List G.Part)) (Q : ℕ),
    let game := Named.cheats G.Coins (fun x v g t => Fooled (claim x) t (v g)) A
    game.Calls (fun _ => true) Q → (Hashing.oracle _).law game True ≤ Q * G.perCall + 2 * Q ^ 2 / Fintype.card Dg

/-- **Rows along a basis.** Rows with values in a subring, joined along independent elements, give zero exactly if all are zero. -/
def JoinedRows : Prop := ∀ (V K B : Type) [CommRing V] [CommRing K] [Algebra V K] [Fintype B] (θ : B → K), LinearIndependent V θ →
  ∀ r : B → V, ∑ b, θ b * algebraMap V K (r b) = 0 ↔ r = 0

end RobustTools
