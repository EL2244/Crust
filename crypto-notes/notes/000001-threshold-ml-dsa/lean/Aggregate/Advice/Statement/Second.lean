import Aggregate.Advice.Statement
/-! # A second hop, for names that the fresh cells give

After the first hop some cells hold fresh values. Let such a value hold a name, and let further cells lie under that
name: a list of keys hashes to a name, and the name begins the inputs of other hashes. The second hop makes these cells
fresh too. A value `y` gives the answer `read c y` at the cell `c`, and `holds y` is the name that this answer shows. -/
noncomputable section
namespace Aggregate.Advice
open Classical Common Finset Function
open scoped BigOperators
variable {C S S' A Y α : Type} {V : C → Type} [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)] [Fintype Y] [Nonempty Y]
  (read : (c : C) → Y → V c) (holds : Y → S') (names' : C → Finset S')

/-- A new cell of `D` takes its value from the next of the values in the list, while they last. Other calls pass on. -/
def feed (D : C → Prop) (c : C) (s : ((c : C) → Option (V c)) × List Y) :
    Prog C V (V c × ((c : C) → Option (V c)) × List Y) :=
  if D c then match s.1 c, s.2 with
    | some v, _ => pure (v, s)
    | none, y :: z => pure (read c y, update s.1 c (read c y), z)
    | none, [] => (fun v => (v, update s.1 c v, [])) <$> sample (unif (V c))
  else (·, s) <$> call c
/-- As `redraw`, with the values `z` drawn ahead. -/
def ahead (D : C → Prop) (z : List Y) (p : Prog C V α) : Prog C V α := Prod.fst <$> p.serve (feed read D) (fun _ => none, z)
/-- What a reduction keeps: the values of the fresh cells, the names shown, the names in calls, and whether a new name
met an older one. -/
structure Record (V : C → Type) (S' : Type) where
  (table : (c : C) → Option (V c)) (shown seen : Finset S') (clash : Prop)
/-- A new cell of `D` gets a new value, whose name is recorded. A cell under a recorded name goes to a second oracle. -/
def recorder (D : C → Prop) (c : C) (r : Record V S') : Prog (C ⊕ C) (Two V V) (V c × Record V S') :=
  let seen := r.seen ∪ names' c
  if D c then match r.table c with
    | some v => pure (v, { r with seen })
    | none => (fun y => (read c y, ⟨update r.table c (read c y), insert (holds y) r.shown, seen,
        r.clash ∨ holds y ∈ seen ∪ r.shown⟩)) <$> sample (unif Y)
  else (·, { r with seen }) <$> if ∃ s ∈ names' c, s ∈ r.shown then call (Sum.inr c) else call (Sum.inl c)

namespace Round
variable (G : Round C S A V) (names : C → Finset S)
/-- The fresh game as a new round. It draws `q` values ahead, and its strings are their names. -/
def next (q : ℕ) : Round C S' A V where
  Coins := G.Coins × (Fin q → Y)
  coins := do pure (← G.coins, ← unif (Fin q → Y))
  drawn z := univ.image fun i => holds (z.2 i)
  play z a := ahead read (fun c => ∃ s ∈ names c, s ∈ G.drawn z.1) (List.ofFn z.2) (G.play z.1 a)
/-- The game that a reduction can run as it goes: cells under a name are fresh once the name has been shown, and a clash
of names is a loss. -/
def recorded (a : A) : Prog C V Prop := do
  let ω ← sample G.coins
  aside (fun c => unif (V c)) ((fun r => r.1 ∧ ¬ r.2.clash) <$> (G.play ω a).serve
    (recorder read holds names' fun c => ∃ s ∈ names c, s ∈ G.drawn ω) ⟨fun _ => none, ∅, ∅, False⟩)
/-- Uniform values give uniform answers at the cells that name strings of the first kind, and a run makes at most `q` calls
there. A value holds a given name with chance at most `p`, and a run's calls hold at most `n'` names. -/
def Named (q n' : ℕ) (p : ℝ) : Prop := (∀ c, (names c).Nonempty → (unif Y).map (read c) = unif (V c)) ∧
  (∀ ω a, (G.play ω a).Calls (fun c => (names c).Nonempty) q ∧ Names names' n' (G.play ω a) ∅) ∧
  0 ≤ p ∧ ∀ s, pr (unif Y) (holds · = s) ≤ p
end Round

variable [Fintype A] (G : Round C S A V) (names : C → Finset S) (f : Table V → A) (m n q n' : ℕ) (δ p : ℝ)
/-- **The steps.** The new round plays the fresh game and is sparse. Its own fresh game, in which the cells under all `q`
names are fresh from the start, is won at most as often as the recorded game, but for a clash. -/
def Steps : Prop := G.Named read holds names' names q n' p → let G' := G.next read holds names q
  wins f G'.real = wins f (G.fresh names) ∧ G'.Sparse names' n' (q * n' * p) ∧
    wins f (G'.fresh names') ≤ wins f (G.recorded read holds names' names) + q * (n' + q) * p
/-- **Both hops.** -/
def Twice : Prop := Fintype.card A ≤ 2 ^ m → G.Sparse names n δ → G.Named read holds names' names q n' p →
  wins f G.real ≤ 1.971 * (wins f (G.recorded read holds names' names) + q * (n' + q) * p) + 5.34 * m * δ +
    5551 * m * (q * n' * p)
variable (S A) in
/-- The same beside a further random function `w`. -/
def OuterTwice (W : Type) [Fintype W] [Nonempty W] : Prop := ∀ (G : W → Round C S A V) (names : W → C → Finset S)
    (f : W → Table V → A) (δ : W → ℝ), Fintype.card A ≤ 2 ^ m →
  (∀ w, (G w).Sparse (names w) n (δ w) ∧ (G w).Named read holds names' (names w) q n' p) →
  𝔼 w, wins (f w) (G w).real ≤ 1.971 * ((𝔼 w, wins (f w) ((G w).recorded read holds names' (names w))) + q * (n' + q) * p) +
    5.34 * m * (𝔼 w, δ w) + 5551 * m * (q * n' * p)
/-- The recorded game adds no weight to the calls of the function. -/
def RecordedCounts (w : C → ℕ) (k : ℕ) : Prop :=
  (∀ ω a, Weighs w (G.play ω a) k) → ∀ a, Weighs w (G.recorded read holds names' names a) k
end Aggregate.Advice
