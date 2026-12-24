import Glaze.Game.Statement.Figures

/-! # Glaze: the padding is needed

The relation ties the pad `ς` to the root of `b² - ‖κ c‖²`, so that the vector `(κ c, ς)` has the norm `b`. Here that tie is dropped, and a cheater picks its pad after the toss, in the range
of its six digits. Four cheaters who enter `κ = 0` and a direction along the pad then pass the start of the window by far with a chance of at least `2⁻³⁷`, under each rotation that is near Haar.
The bound allows `0.274 · 2⁻⁷²`, and the factor `Z^Qa` voids it from about `2⁴⁴` attempts on. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {R : Rotation}

/-- `n₁` for the pad `ς`. -/
def Entry.topFor (e : Entry) (w : Twist R) (c : Chal) (ς : ℤ) : ℤ :=
  let k : Fin 257 → ℤ := Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint e.κ) c) ς
  (∑ i, k i * ∑ t, w.rounded i t * e.a t + 265720) / 9 ^ 6
/-- `weight`, where each cheater takes the pad `ς` of its entry and its twist. -/
def weightFor (ς : Entry → Twist R → ℤ) (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal) (h : ℕ) (x : (Party ρ → Twist R) × ℤ) : ℝ≥0∞ :=
  let top (y : Entry) (l) := y.topFor (x.1 l) c (ς y (x.1 l))
  let score (l) (r : ℕ → ℤ) : ℤ := (e l).elim 0 fun y => -ρ.half - ρ.m₀ * r (y.shell (x.1 l)) * top y l
  tossed ρ R x.1 * if ∀ l ∈ C, ∃ y ∈ e l, y.Fits ∧ Short y.κ ∧ ∑ t, y.a t ^ 2 ≤ 4101 ^ 2 ∧ 0 ≤ y.room ρ c ∧ |top y l| ≤ 21523360 then
    lack ρ h (∑ l ∈ C, (max (score l lowEnd) (score l highEnd) + slack)) (∑ l ∈ C, (min (score l lowEnd) (score l highEnd) - slack)) x.2 else 0
/-- **The padding is needed.** With the root as the pad these are the weights of `Chances`. With free pads, each `Z` that bounds the lack is at least `1 + 2⁻³⁷`. -/
def FreePadLacks : Prop :=
  (∀ (ρ : Row) (R : Rotation) (C : Finset (Party ρ)) e c h, weightFor (R := R) (fun y _ => (y.room ρ c).sqrt) C e c h = weight C e c h) ∧
  ∀ R : Rotation, R.NearHaar → ∀ ρ ∈ rows, ∀ Z : ℝ, (∀ ς (C : Finset (Party ρ)) h e c, (∀ y w, ς y w ∈ Set.Icc 0 531440) → 1 ≤ h → h ≤ ρ.m → h + #C = ρ.T → Fit c →
    ∑' x, weightFor (R := R) ς C e c h x ≤ .ofReal (Z - 1)) → 1 + 2⁻¹ ^ 37 ≤ Z

end Glaze.Game
