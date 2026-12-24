import Common.Oracle
/-! # Fresh cells under advice

An unbounded computation reads a whole random function `O` and writes `m` bits of advice. Then a game starts. It draws
a set of strings, such as new salts, and a program plays with the advice and with calls to `O`. A security proof wants
the cells (inputs of `O`) that name a drawn string to hold fresh values. `Fresh` says what this hop costs: a constant
factor on the chance of a win, and a term that is linear in `m`. So it serves games whose fresh chance is small, and
not games of distinguishing. `Statement.Second` makes a second hop, for strings that the fresh values hold.

The proof plays `J` independent rounds on one function. They rarely name each other's strings, so they read disjoint
blocks of fresh cells, and `m` bits of advice must be shared among the blocks. `Blocks` is this step alone.

**Limits.** The hop removes no advice. The fresh game keeps the advice and calls `O` at all other cells, so a reduction
that runs it is a program with `m` bits of advice on a function that is independent of its own challenger, and its
problem must be hard for such programs. No reduction is stated here, and no other theorem on aggregates uses the hop.
The strings are drawn apart from `O`, and so is the map from cells to strings. Hashes of new keys fit only if that hash
lies outside `O`: for a fixed hash the premise `Sparse` is a heuristic on it, and `Outer` treats a further random
function. The advice may read that hash too, so a problem whose challenger calls it must be hard under such advice.
Calls are classical. Cells and values are finite. The cut of inputs to bounded lengths is not stated, and after it `Lazy`
ties the model to the library's random oracle. -/
noncomputable section
namespace Aggregate.Advice
open Classical Common Finset Real
open scoped BigOperators

variable {C S A α : Type} {V : C → Type}
/-- A function that gives each cell a value. -/
abbrev Table (V : C → Type) := (c : C) → V c
/-- The table with the values of `O'` on the cells `D`, and those of `O` elsewhere. -/
def mix (D : C → Prop) (O O' : Table V) : Table V := fun c => if D c then O' c else O c

/-! ## The core, on finite products -/
section Core
variable (ι C A : Type) (V : C → Type) [Fintype ι] [Fintype C] [Fintype A] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)]
/-- **Advice is shared among blocks.** Score `i` lies in `[0, 1]`, reads the advice, and ignores the blocks `D j` of the other
scores. On the right, block `D i` is drawn again for score `i`, and the advice stays. -/
def Blocks : Prop := ∀ (f : Table V → A) (D : ι → C → Prop) (Φ : ι → A → Table V → ℝ) (t : ℝ),
  (∀ i a O, Φ i a O ∈ Set.Icc 0 1) → (∀ i j, i ≠ j → ∀ a O O', Φ i a (mix (D j) O O') = Φ i a O) →
  t * 𝔼 O, ∑ i, Φ i (f O) O ≤ log (Fintype.card A) + (exp t - 1) * 𝔼 O, 𝔼 O', ∑ i, Φ i (f O) (mix (D i) O O')
/-- The case of one cell for each score. -/
def Product : Prop := ∀ (f : Table V → A) (Φ : (c : C) → A → V c → ℝ) (t : ℝ), (∀ c a v, Φ c a v ∈ Set.Icc 0 1) →
  t * 𝔼 O, ∑ c, Φ c (f O) (O c) ≤ log (Fintype.card A) + (exp t - 1) * 𝔼 O, 𝔼 O' : Table V, ∑ c, Φ c (f O) (O' c)
end Core

/-! ## Programs -/
/-- The probability of an event. -/
def pr (μ : PMF α) (E : α → Prop) : ℝ := (μ.toOuterMeasure {a | E a}).toReal
/-- Each cell `c` names the strings `names c`. On every path, the strings `seen` and those that the calls name number at
most `n`. -/
def Names (names : C → Finset S) (n : ℕ) : Prog C V α → Finset S → Prop
  | .ret _, seen => #seen ≤ n
  | .draw _ k, seen => ∀ b, Names names n (k b) seen
  | .ask c k, seen => ∀ v, Names names n (k v) (seen ∪ names c)
/-- On every path the weights of the calls add up to at most `q`. -/
def Weighs (w : C → ℕ) : Prog C V α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, q => ∀ b, Weighs w (k b) q
  | .ask c k, q => w c ≤ q ∧ ∀ v, Weighs w (k v) (q - w c)
variable [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)]
/-- The program with its calls at the cells `D` answered by a random oracle of its own. Other calls pass on. -/
def redraw (D : C → Prop) (p : Prog C V α) : Prog C V α :=
  aside (fun c => unif (V c)) (p.via (R' := Two V V) fun c => if D c then call (Sum.inr c) else call (Sum.inl c))
/-- The chance that `G` wins on a uniform function, with the advice that `f` computes from the whole function. -/
def wins (f : Table V → A) (G : A → Prog C V Prop) : ℝ := pr ((unif (Table V)).bind fun O => fixed O (G (f O))) id

variable (C V S A) in
/-- A round draws coins, which do not depend on the function. They fix a finite set of strings and a program: the
adversary, which reads the advice, with its challenger. -/
structure Round where
  Coins : Type
  coins : PMF Coins
  drawn : Coins → Finset S
  play : Coins → A → Prog C V Prop
namespace Round
variable (G : Round C S A V) (names : C → Finset S)
/-- The game on the function. -/
def real (a : A) : Prog C V Prop := do G.play (← sample G.coins) a
/-- The same game, with each cell that names a drawn string drawn again. -/
def fresh (a : A) : Prog C V Prop := do
  let ω ← sample G.coins
  redraw (fun c => ∃ s ∈ names c, s ∈ G.drawn ω) (G.play ω a)
/-- Each run names at most `n` strings, and any `n` strings hold a drawn one with chance at most `δ`. The count takes in the
challenger's calls and the round's own strings, for all coins, advice strings and answers. -/
def Sparse (n : ℕ) (δ : ℝ) : Prop := (∀ ω a, Names names n (G.play ω a) ∅) ∧
  ∀ N : Finset S, #N ≤ n → pr G.coins (fun ω => ∃ s ∈ N, s ∈ G.drawn ω) ≤ δ
end Round

section Claims
variable [Fintype A] (G : Round C S A V) (names : C → Finset S) (f : Table V → A) (m n : ℕ)
/-- **Fresh cells.** For advice of `m` bits, each `J ≥ 1` and each `t > 0`. -/
def Fresh : Prop := ∀ (δ t : ℝ) (J : ℕ), Fintype.card A ≤ 2 ^ m → G.Sparse names n δ → 1 ≤ J → 0 < t →
  wins f G.real * (1 - (J - 1) * δ) ≤ m * log 2 / (J * t) + (exp t - 1) / t * wins f (G.fresh names)
/-- The same if each string is drawn with chance at most `p`. -/
def FreshPointwise : Prop := ∀ (p t : ℝ) (J : ℕ), Fintype.card A ≤ 2 ^ m → (∀ ω a, Names names n (G.play ω a) ∅) →
  (∀ s, pr G.coins (s ∈ G.drawn ·) ≤ p) → 0 ≤ p → 1 ≤ J → 0 < t →
  wins f G.real * (1 - (J - 1) * n * p) ≤ m * log 2 / (J * t) + (exp t - 1) / t * wins f (G.fresh names)
/-- **The added term is linear in the advice,** at `J = ⌈θ / δ⌉`. -/
def Linear : Prop := ∀ (δ t θ : ℝ), Fintype.card A ≤ 2 ^ m → G.Sparse names n δ → 0 < t → 0 < θ →
  wins f G.real * (1 - θ) ≤ m * δ * log 2 / (θ * t) + (exp t - 1) / t * wins f (G.fresh names)
/-- Two choices of the constants: `t = log 2` with `θ = 1/4`, and `t = θ = 1/64`. -/
def Figures : Prop := ∀ δ : ℝ, Fintype.card A ≤ 2 ^ m → G.Sparse names n δ →
  wins f G.real ≤ 1.924 * wins f (G.fresh names) + 5.34 * m * δ ∧
  wins f G.real ≤ 1.024 * wins f (G.fresh names) + 2885 * m * δ
end Claims

variable (C S A V) in
/-- **Beside a further random function** `w`, which advice, rounds and names may all read, the mean of `δ` counts. -/
def Outer [Fintype A] (W : Type) [Fintype W] : Prop := ∀ (G : W → Round C S A V) (names : W → C → Finset S)
    (f : W → Table V → A) (δ : W → ℝ) (m n : ℕ) (t θ : ℝ), Fintype.card A ≤ 2 ^ m →
  (∀ w, (G w).Sparse (names w) n (δ w)) → 0 < t → 0 < θ → (𝔼 w, wins (f w) (G w).real) * (1 - θ) ≤
    m * (𝔼 w, δ w) * log 2 / (θ * t) + (exp t - 1) / t * 𝔼 w, wins (f w) ((G w).fresh (names w))
/-- A program that does not read the advice plays against the random oracle of the library. And beside each fixed table,
the redrawn cells are that oracle. -/
def Lazy (f : Table V → A) (p : Prog C V Prop) : Prop := wins f (fun _ => p) = (Env.random fun c => unif (V c)).Pr p ∧
  ∀ D O, (Env.fixed O).Pr (redraw D p) = (Env.random fun c => unif (V c)).Pr (p.via fun c => if D c then call c else pure (O c))
/-- **Counts.** Counted calls are the case of weights 0 and 1. A program of weight `q` names at most `k q` strings, if a cell
of weight `w` names at most `k w`. Drawing cells again adds no weight and names no new string. -/
def Counts (p : Prog C V α) (w : C → ℕ) (names : C → Finset S) : Prop :=
  (∀ o q, p.Calls o q ↔ Weighs (fun c => (o c).toNat) p q) ∧
  (∀ k q, (∀ c, #(names c) ≤ k * w c) → Weighs w p q → Names names (k * q) p ∅) ∧
  (∀ D q, Weighs w p q → Weighs w (redraw D p) q) ∧ ∀ D n, Names names n p ∅ → Names names n (redraw D p) ∅
end Aggregate.Advice
