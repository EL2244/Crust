import LowerBounds.Common.Entropy
/-!
# A seed from hashes alone needs a stock of entropy

A set-up leaves each party a state. In each round the parties read points of a random oracle and then exchange
messages, and any `N - f` of them compute the round's seed. Which points a party reads depends on its state, on
earlier public outputs and on the answers so far, and not on messages of the round. Each round has its own part of
the oracle's domain, and a party keeps nothing private between rounds, so nobody deals after the set-up. A point is
*wide* if more than `f` parties read it.

**Claim.** If the seed does not depend on which `f` parties are late, few wide points escape a random coalition of
`f` parties, and it cannot guess the seed, then the set-up's states and oracle answers hold about `0.85 k` bits of
entropy for each round, where `2^{-k}` bounds the chance of a guess. This bounds the set-up's work, and not storage.
The coalition follows the protocol and computes without bound, but it reads only the points that its own code reads.
-/
noncomputable section
namespace LowerBounds.Seeds.Stock
open Finset LowerBounds.Entropy
open scoped Classical

universe u v w

/-- A decision tree: it reads coordinates `i : ι` of an input, one after another, and returns a value of `Z`. -/
inductive Tree (ι : Type u) (X : ι → Type v) (Z : Type w) : Type (max u v w)
  | leaf : Z → Tree ι X Z
  | node : (i : ι) → (X i → Tree ι X Z) → Tree ι X Z

section
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {X : ι → Type v} [∀ i, Fintype (X i)] {Z : Type w}

/-- The value that the tree returns on an input. -/
def Tree.eval : Tree ι X Z → (∀ i, X i) → Z
  | leaf z, _ => z
  | node i k, x => (k (x i)).eval x

/-- The coordinates that the tree reads on an input. -/
def Tree.reads : Tree ι X Z → (∀ i, X i) → Finset ι
  | leaf _, _ => ∅
  | node i k, x => insert i ((k (x i)).reads x)

/-- A probability distribution for each coordinate. -/
structure IsProd (w : ∀ i, X i → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ w i x
  sum_one : ∀ i, ∑ x, w i x = 1

/-- The chance of an input whose coordinates are independent. -/
def pw (w : ∀ i, X i → ℝ) (ω : ∀ i, X i) : ℝ := ∏ i, w i (ω i)
end

/-- One if `p` holds, else zero. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

/-- A program that reads points of `P` with answers in `Y` and returns a value of `A`. -/
abbrev Tr (P Y A : Type) := Tree P (fun _ => Y) A

/-- A scheme for `m` rounds. `M` is the set of parties, `P` the points of one round, `Y` the oracle's answers, `R` the
coins of the set-up, `S0` a party's state, `W` what a party holds after its reads, `Pb` a round's public output,
`Z` the seeds, and `Ms` the messages of a round that the coalition sees. -/
structure Scheme (M P Y R S0 W Pb Z Ms : Type) [Fintype M] [Fintype P] [Fintype Y] [Fintype R] (m : ℕ) where
  /-- The number of faulty parties. -/
  f : ℕ
  hf : f ≤ Fintype.card M
  /-- The `f` parties whose messages the network delays, so that the others compute the seed. -/
  late : Finset M
  card_late : late.card = f
  /-- The distribution of the set-up's coins. A private coin of a later round is a point that one party reads. -/
  coin : R → ℝ
  hcoin : IsProb coin
  /-- The distribution of the oracle's answer at a point. Answers are independent. -/
  μ : P → Y → ℝ
  hμ : IsProd (X := fun _ => Y) μ
  /-- The set-up may read points of any round, and leaves each party a state. -/
  setup : R → Tr (Fin m × P) Y (M → S0)
  /-- In a round, a party reads points, led by its state and the earlier public outputs. -/
  reader : ℕ → M → S0 → List Pb → Tr P Y W
  /-- The value that the parties outside a set compute from what they hold. -/
  value : ℕ → List Pb → Finset M → (M → Option W) → Z
  /-- The public output of a round. -/
  pub : ℕ → List Pb → (M → W) → Pb
  /-- The messages of a round that a coalition sees. -/
  seen : ℕ → List Pb → Finset M → (M → W) → Ms

variable {M P Y R S0 W Pb Z Ms : Type} [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P] [Fintype Y] [Inhabited Y]
  [Fintype R] {m : ℕ}

/-- What the parties outside `A` hold. -/
def mask (A : Finset M) (v : M → W) : M → Option W := fun i => if i ∈ A then none else some (v i)

namespace Scheme
variable (E : Scheme M P Y R S0 W Pb Z Ms m)

/-- A run: the coins of the set-up, the coalition, and the oracle's answers in every round. -/
abbrev Run := (R × {F : Finset M // F.card = E.f}) × (Fin m → P → Y)

/-- The chance of a run. The coalition is a uniform set of `f` parties, independent of the rest. -/
def w (ω : E.Run) : ℝ :=
  E.coin ω.1.1 / (Fintype.card M).choose E.f * ∏ j, pw (X := fun _ => Y) E.μ (ω.2 j)
/-- The oracle's answers in round `j`. -/
def table (ω : E.Run) (j : ℕ) : P → Y := if h : j < m then ω.2 ⟨j, h⟩ else fun _ => default
/-- The whole oracle. -/
def oracle (ω : E.Run) : Fin m × P → Y := fun x => ω.2 x.1 x.2
/-- The states that the set-up leaves. -/
def state (ω : E.Run) : M → S0 := (E.setup ω.1.1).eval (E.oracle ω)
/-- **The set-up's data**: all states, and the points that the set-up read with their answers. -/
def σ (ω : E.Run) : (M → S0) × (Fin m × P → Option Y) :=
  (E.state ω, fun x => if x ∈ (E.setup ω.1.1).reads (E.oracle ω) then some (E.oracle ω x) else none)
/-- What each party holds after its reads in round `j`, from states `s`, public outputs `hs` and answers `h`. -/
def views (s : M → S0) (hs : List Pb) (j : ℕ) (h : P → Y) : M → W := fun i => (E.reader j i (s i) hs).eval h
/-- The public outputs of the rounds before `j`, newest first. -/
def log (ω : E.Run) : ℕ → List Pb
  | 0 => []
  | j + 1 => E.pub j (log ω j) (E.views (E.state ω) (log ω j) j (E.table ω j)) :: log ω j
/-- What each party holds after its reads in round `j` of the run. -/
def view (ω : E.Run) (j : ℕ) : M → W := E.views (E.state ω) (E.log ω j) j (E.table ω j)
/-- The points that party `i` reads in round `j`. -/
def points (ω : E.Run) (j : ℕ) (i : M) : Finset P := (E.reader j i (E.state ω i) (E.log ω j)).reads (E.table ω j)
/-- The value that the parties outside `A` compute in round `j`. -/
def out (ω : E.Run) (j : ℕ) (A : Finset M) : Z := E.value j (E.log ω j) A (mask A (E.view ω j))
/-- The seed of round `j`. -/
def seed (j : ℕ) (ω : E.Run) : Z := E.out ω j E.late
/-- The points that the coalition reads in round `j`, with their answers. -/
def probe (j : ℕ) (ω : E.Run) : P → Option Y :=
  fun p => if ∃ i ∈ ω.1.2.1, p ∈ E.points ω j i then some (E.table ω j p) else none
/-- What the coalition knows when round `j` begins: who it is, its states, and for each earlier round its reads,
the seed, the public output and the messages that it saw. -/
def past : ℕ → E.Run → (Finset M × (M → Option S0)) × List ((P → Option Y) × Z × Pb × Ms)
  | 0, ω => ((ω.1.2.1, fun i => if i ∈ ω.1.2.1 then some (E.state ω i) else none), [])
  | j + 1, ω => ((past j ω).1, (E.probe j ω, E.seed j ω, E.pub j (E.log ω j) (E.view ω j),
      E.seen j (E.log ω j) ω.1.2.1 (E.view ω j)) :: (past j ω).2)
/-- Two quorums compute different values in round `j`. -/
def Disagree (j : ℕ) (ω : E.Run) : Prop := ¬ ∀ A : Finset M, A.card = E.f → E.out ω j A = E.out ω j E.late
/-- The parties that read the point `x` in round `j`. -/
def readers (j : ℕ) (ω : E.Run) (x : P) : Finset M := univ.filter fun i => x ∈ E.points ω j i
/-- The number of wide points of round `j`. -/
def wide (j : ℕ) (ω : E.Run) : ℝ := ∑ x, ind (E.f < (E.readers j ω x).card)
/-- The number of wide points of round `j` that the coalition does not read. -/
def missed (j : ℕ) (ω : E.Run) : ℝ :=
  ∑ x, ind (E.f < (E.readers j ω x).card ∧ Disjoint ω.1.2.1 (E.readers j ω x))
/-- The points read in round `j` that the set-up did not read. -/
def fresh (j : Fin m) (ω : E.Run) : Finset P :=
  (univ.biUnion (E.points ω j)).filter fun p => (j, p) ∉ (E.setup ω.1.1).reads (E.oracle ω)

/-- **Quorums agree.** The parties read at most `t` fresh points a round, and two quorums differ with chance at
most `1/(40 t)`. With no fresh point, no agreement is needed. -/
def Agrees (t : ℕ) : Prop :=
  (∀ (j : Fin m) ω, (E.fresh j ω).card ≤ t) ∧ ∀ j < m, 40 * t * ∑ ω, E.w ω * ind (E.Disagree j ω) ≤ 1
/-- **Few wide points.** A round has at most `C(N, f) / (10 C(N - f - 1, f))` wide points on average. -/
def FewWide : Prop :=
  ∀ j < m, 10 * ((Fintype.card M - E.f - 1).choose E.f * ∑ ω, E.w ω * E.wide j ω) ≤ (Fintype.card M).choose E.f
/-- **Few wide points escape.** On average the coalition misses at most a tenth of a wide point a round. -/
def FewMissed : Prop := ∀ j < m, ∑ ω, E.w ω * E.missed j ω ≤ 0.1
/-- **The seed is hidden.** From its past and its reads, the coalition guesses the seed with chance at most `2^{-k}`. -/
def Hidden (k : ℝ) : Prop :=
  ∀ j < m, ∀ g : _ × (P → Option Y) → Z, ∑ ω, E.w ω * ind (E.seed j ω = g (E.past j ω, E.probe j ω)) ≤ (2 : ℝ) ^ (-k)
end Scheme

/-- **A stock of entropy.** The set-up's data has at least `m (0.85 k - 1.2)` bits of entropy. -/
def Claim : Prop :=
  ∀ (M P Y R S0 W Pb Z Ms : Type) [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P] [Fintype Y] [Inhabited Y]
    [Fintype R] [Fintype Z] [Nonempty Z] (m : ℕ) (E : Scheme M P Y R S0 W Pb Z Ms m) (t : ℕ) (k : ℝ), 0 ≤ k →
    E.Agrees t → E.FewWide ∨ E.FewMissed → E.Hidden k → m * (0.85 * k - 1.2) ≤ H E.w E.σ / Real.log 2

end LowerBounds.Seeds.Stock
