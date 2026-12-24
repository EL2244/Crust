import CorrelatedParts.Statement.Parts
import Pingo.Ramp.Statement.Embeds
import RoomLocal.Statement.Lift
/-! # Game 11: the hidden sum is an MLWE secret

A `Reader` is a game that reads the dealer's vectors only through the parts `y` outside `H`, the fraction `φ` of `s* + K` and `t = Ā ⌊s* + K⌋`, for a shift `K` that it fixes from the
matrix, its oracles and `y`. For the signer the shift is the sum of the known parts. `Embeds` bounds each such game by MLWE with continuous errors and by the same game
with a uniform `t`. The problem is `Pingo.mlweC`, which tells `A x + e` from `u + e`: an assumption of its own at these widths, and not ML-DSA-65's instance.

*Beside Lemma 10 of `proofs/rime-wider.md`.* The reduction there adds a real normal value and then rounds by a Gaussian of variance 4. Here one discrete
Gaussian does both, with all the variance that is left, which is
at least 4. It is the reduction's one reading of real numbers. Draws are exact, so precision and work are not priced. The planted matrix is named by choice (`cancelling`); it is
the one matrix `-A₁ A₀⁻¹`, and takes 256 inversions of a 5 by 5 matrix. That Games 1 to 10 of `proofs/all-live.md`, run with this key, lead to such a game is not claimed.
`Lifts` gives the premise that the lift of `RoomLocal` leaves open, for keys on correlated parts. That lift holds up to the width 100, and its loss is bounded
at the width 6, which the eight rows of `Rows` lack. -/
noncomputable section
namespace CorrelatedParts
open Classical Common Finset Real
open JointTest (RealPair around)
open Pingo (Square mlweC)
open Pingo.Ramp (frac int reading Regular)
open Glaze.Game (cancelling)
open scoped ENNReal

/-- A game in two parts, around the dealer's draw. -/
structure Reader (N : ℕ) (Q : Type) (R : Q → Type) where
  X : Type
  /-- The code until it fixes `K`, on the matrix and the known parts. -/
  before : Mat → (Fin N → Pair) → Prog Q R (X × Pair)
  /-- The rest, on `φ` and `t`, with its verdict on the event. -/
  after : X → Pair → Vec 6 Fq → Prog Q R Prop
variable {N : ℕ} (H : Finset (Fin N)) (κ v ρ : ℝ × ℝ)
/-- The deviations of the errors: the variances are `ρ² - 2⁻¹⁸`. -/
def errors : ℝ × ℝ := (√(ρ.1 ^ 2 - 1 / 2 ^ 18), √(ρ.2 ^ 2 - 1 / 2 ^ 18))
/-- From the real samples `b`: a draw of its own gives the known parts, and a Gaussian around `2¹⁰ b` plus their centre takes the place of the hidden sum. -/
def planted (b : RealPair) : PMF ((Fin N → Pair) × Pair) := do
  let y := outside H (← deal N κ v)
  pure (y, ← around (√(spread #H #Hᶜ κ.1 v.1 - 2 ^ 20 * ρ.1 ^ 2 + 4), √(spread #H #Hᶜ κ.2 v.2 - 2 ^ 20 * ρ.2 ^ 2 + 4)) ((1024 : ℝ) • b + centres H κ v y))
namespace Reader
variable {Q : Type} {R : Q → Type} (G : Reader N Q R)
/-- The game. -/
def play : Prog Q R Prop := do
  let A ← sample (unif Mat); let x ← sample (deal N κ v); let (σ, K) ← G.before A (outside H x)
  G.after σ (frac (∑ i ∈ H, x i + K)) (Common.image A (int (∑ i ∈ H, x i + K)))
/-- The game on a given matrix and a given `t`, as a solver runs it. It draws `y` and `φ` itself. -/
def ideal (A : Mat) (t : Vec 6 Fq) : Prog Q R Prop := do
  let x ← sample (deal N κ v); let (σ, K) ← G.before A (outside H x)
  G.after σ (frac (∑ i ∈ H, x i + K)) t
/-- The reduction gives up if `A₀` is singular, and else plants `A = -A₁ A₀⁻¹`. The secret of the samples cancels in the image. -/
def reduce (M : Square × Mat) (d : (Fin N → Pair) × Pair) : Prog Q R Prop := if Regular M.1 then do
    let (σ, K) ← G.before (cancelling M) d.1
    G.after σ (frac (d.2 + K)) (Common.image (cancelling M) (int (d.2 + K)))
  else pure False
end Reader
/-- `Λ_emb`, for `h` hidden parts. -/
def Λemb (N h : ℕ) (κ v : ℝ × ℝ) : ℝ := 2816 * (3 * h * ϑ (least₂ N κ v) + 2 ^ (-112.8 : ℝ))
/-- The premises on the key. -/
structure Keeps (h f : ℕ) (κ v ρ : ℝ × ℝ) : Prop where
  two : 2 ≤ h
  pos : Positive κ v
  room : 1 / 2 ^ 18 < ρ.1 ^ 2 ∧ 1 / 2 ^ 18 < ρ.2 ^ 2
  wide : 2 ^ 20 * ρ.1 ^ 2 ≤ spread h f κ.1 v.1 ∧ 2 ^ 20 * ρ.2 ^ 2 ≤ spread h f κ.2 v.2
  small : Λemb (h + f) h κ v ≤ 1 / 2 ^ 15

/-- **Game 11**, for all oracles. The distinguisher is measurable and at most 1, as `mlweC` asks, and the reduction makes the calls of the game. -/
def Embeds : Prop := ∀ (N : ℕ) (H : Finset (Fin N)) (κ v ρ : ℝ × ℝ) (Q : Type) (R : Q → Type) (E : Env Q R) (G : Reader N Q R),
  Keeps #H #Hᶜ κ v ρ → let D := reading E (planted H κ v ρ) G.reduce
  E.Pr (G.play H κ v) ≤ (1 + 1 / 2 ^ 14) * exp (Λemb N #H κ v) *
    (mlweC (errors ρ) D + E.Pr do G.ideal H κ v (← sample (unif _)) (← sample (unif _))) ∧
  (∀ M b, Measurable (D M · b)) ∧ (∀ M f b, D M f b ≤ 1) ∧
  ∀ o n m, (∀ A y, Law.Calls o (G.before A y) n) → (∀ σ φ t, Law.Calls o (G.after σ φ t) m) → ∀ M d, Law.Calls o (G.reduce M d) (n + m)

/-- **What Games 9 and 10 read.** The fraction of the hidden sum `s` is a function of `φ` and `K`, and the image of its integer part is `t - Ā ⌊f* + K⌋`. The parts of an honest set `S` around `H` sum to
`2¹⁰` times this integer part plus a vector `o` that the known parts and `φ` give. -/
def Splits : Prop := (∀ (A : Mat) (s K : Pair), frac s = frac (frac (s + K) - K) ∧
    Common.image A (int s) = Common.image A (int (s + K)) - Common.image A (int (frac s + K))) ∧
  ∀ (N : ℕ) (H S : Finset (Fin N)) (x : Fin N → Pair), H ⊆ S → let y := outside H x
    ∑ i ∈ S, x i = (2 ^ 10 : ℕ) • int (∑ i ∈ H, x i) + (frac (frac (∑ i, x i) - ∑ i, y i) + ∑ i ∈ S, y i)

/-- The game of the lift modulo 9 on a dealt key. -/
def lifted {W : World} {σ : Type} (first : Rho × Mat → (Fin N → Pair) → W.Prog (σ × Pair)) (last : σ → Pair → Vec 6 Fq → W.Prog Prop) :
    RoomLocal.Game W :=
  ⟨Fin N → Pair, σ, (deal N κ v).map (outside H), fun y => (fun c => hidden (gauss √κ.1) (gauss √v.1) H fun j => (y j).1 c,
    fun c => hidden (gauss √κ.2) (gauss √v.2) H fun j => (y j).2 c), first, last⟩
/-- **The premise of the lift.** This game is the game on one draw of Deal, and it meets `Near` at `λ = 3 h ϑ(w)`. -/
def Lifts : Prop := ∀ (W : World) (N : ℕ) (H : Finset (Fin N)) (κ v : ℝ × ℝ) (σ : Type) (first : Rho × Mat → (Fin N → Pair) → W.Prog (σ × Pair)) last,
  H.Nonempty → Positive κ v → ϑ (least₂ N κ v) ≤ 1 / 10 → let G := lifted H κ v first last
  G.real = W.Pr (do
    let a ← W.matrix; let x ← sample (deal N κ v); let (s, K) ← first a (outside H x)
    last s (RoomLocal.fraction (∑ i ∈ H, x i + K)) (Common.image a.2 (RoomLocal.whole (∑ i ∈ H, x i + K)))) ∧
  G.Near (√(spread #H #Hᶜ κ.1 v.1) / 2 ^ 10, √(spread #H #Hᶜ κ.2 v.2) / 2 ^ 10) (centres H κ v) (3 * #H * ϑ (least₂ N κ v))
end CorrelatedParts
