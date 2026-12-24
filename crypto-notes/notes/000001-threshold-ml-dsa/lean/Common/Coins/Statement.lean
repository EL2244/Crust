import Common.Dist
/-! # Few bad coins

A protocol tosses a coin, expands it by a random oracle, and tests a value with the result. The tested value is fixed
before the coin opens, but an adversary may choose it after it has read the whole table of the oracle. This gains little
if there are many coins: in almost every table, each value meets about its fair share of bad coins.

The table gives a uniform value for each address and coin. The set of values is finite, and one value holds all streams
of one toss, cut to a finite length. An item stands for what the test reads beside this value, and the test does not read
the coin itself. The chooser is the whole run up to the toss. It sees the table, and names an address and an item.

The coin must be uniform and independent of the table and of all that the chooser sees. An earlier step of a proof must
give this: against a reader of tables a hash commitment cannot both hide and bind the coin, and the step that makes it
ideal has a term in the number of queries. The claims cover one toss, and each further toss, retry or item pays again.
The row of the toss holds no written points, and a run that ends before the toss names a dummy item. The additive form
loses half of the coin's bits, and for small shares the form with a factor does not. The link to a game, or to the
classical program that plays a quantum adversary, is not made here. -/
noncomputable section
namespace Common.Coins
open Classical
open scoped ENNReal
variable {A C V Y : Type} [Fintype A] [Fintype C] [Fintype V] [Nonempty C] [Nonempty V]

/-- The share of values that are bad for the item y. -/
def share (bad : Y → V → Prop) (y : Y) : ℝ≥0∞ := mean (unif V) fun v => if bad y v then 1 else 0
/-- The share of bad coins in the table g, for an address and an item. -/
def part (bad : Y → V → Prop) (g : A × C → V) (x : A × Y) : ℝ≥0∞ :=
  mean (unif C) fun c => if bad x.2 (g (x.1, c)) then 1 else 0
/-- The chance that the value at the chosen address and a uniform coin is bad for the chosen item. -/
def luck (bad : Y → V → Prop) (choose : (A × C → V) → PMF (A × Y)) : ℝ≥0∞ :=
  mean (unif (A × C → V)) fun g => mean (choose g) fun x => mean (unif C) fun c => if bad x.2 (g (x.1, c)) then 1 else 0
/-- The mean share of the chosen item, which is the chance on a fresh value. A user must still bound it. -/
def fair (bad : Y → V → Prop) (choose : (A × C → V) → PMF (A × Y)) : ℝ≥0∞ :=
  mean (unif (A × C → V)) fun g => mean (choose g) fun x => share bad x.2
/-- **Few bad coins, on tables.** Few tables have an address and an item with δ more bad coins than the fair share. -/
def Tables : Prop := ∀ (A C V Y : Type) [Fintype A] [Fintype C] [Fintype V] [Fintype Y] [Nonempty C] [Nonempty V]
  (bad : Y → V → Prop) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
  (unif (A × C → V)).toOuterMeasure {g | ∃ x, share bad x.2 + .ofReal δ < part bad g x} ≤
    Fintype.card A * Fintype.card Y * .ofReal (Real.exp (-(Fintype.card C * δ ^ 2 / 4)))
/-- **Few bad coins.** The chooser gains at most δ, and a term that falls exponentially in the number of coins. -/
def Claim : Prop := ∀ (A C V Y : Type) [Fintype A] [Fintype C] [Fintype V] [Fintype Y] [Nonempty C] [Nonempty V]
  (bad : Y → V → Prop) (choose : (A × C → V) → PMF (A × Y)) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
  luck bad choose ≤ fair bad choose + .ofReal δ +
    Fintype.card A * Fintype.card Y * .ofReal (Real.exp (-(Fintype.card C * δ ^ 2 / 4)))
/-- The form with a factor, for small shares and short coins. -/
def Factor : Prop := ∀ (A C V Y : Type) [Fintype A] [Fintype C] [Fintype V] [Fintype Y] [Nonempty C] [Nonempty V]
  (bad : Y → V → Prop) (choose : (A × C → V) → PMF (A × Y)) (δ t : ℝ), 0 ≤ δ → 0 ≤ t → t ≤ 1 →
  luck bad choose ≤ .ofReal (1 + t) * fair bad choose + .ofReal δ +
    Fintype.card A * Fintype.card Y * .ofReal (Real.exp (-(t * Fintype.card C * δ)))
/-- With at most 2^520 addresses, at most 2^(2^47) items and 2^512 coins or more, the gain is at most 2^-230. -/
def Use : Prop := ∀ (A C V Y : Type) [Fintype A] [Fintype C] [Fintype V] [Fintype Y] [Nonempty C] [Nonempty V]
  (bad : Y → V → Prop) (choose : (A × C → V) → PMF (A × Y)),
  Fintype.card A ≤ 2 ^ 520 → (Fintype.card Y : ℝ) ≤ 2 ^ (2 ^ 47 : ℝ) → 2 ^ 512 ≤ Fintype.card C →
  luck bad choose ≤ fair bad choose + .ofReal (1 / 2 ^ 230)

/-! ## Controls -/
/-- The cap on items is needed. An item that holds a whole row of the table wins for sure, at a small fair share. -/
def RowWins : Prop := ∀ (C V : Type) [Fintype C] [Fintype V] [Nonempty C] [Nonempty V],
  luck (A := Unit) (fun (y : C → V) (v : V) => v ∈ Set.range y) (fun g => pure ((), fun c => g ((), c))) = 1 ∧
  fair (A := Unit) (fun (y : C → V) (v : V) => v ∈ Set.range y) (fun g => pure ((), fun c => g ((), c))) ≤
    (Fintype.card C : ℝ≥0∞) / Fintype.card V
/-- The coin must stay hidden. A chooser that learns it names the value there, and wins for sure. -/
def SeenWins : Prop := ∀ (C V : Type) [Fintype C] [Fintype V] [Nonempty C] [Nonempty V],
  (mean (unif (Unit × C → V)) fun g => mean (unif C) fun c => mean (PMF.pure (g ((), c))) fun y =>
    if g ((), c) = y then 1 else 0) = 1 ∧
  ∀ y : V, share (fun y v : V => v = y) y = (Fintype.card V : ℝ≥0∞)⁻¹
end Common.Coins
