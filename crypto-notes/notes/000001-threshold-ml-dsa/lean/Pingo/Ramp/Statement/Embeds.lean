import Pingo.Statement.Continuous
import Glaze.Game.Statement.Continuous
import Common.Ladder.Statement.Convolve

/-! # Pingo: the hidden part of a ramp key is an MLWE secret, in any game

Claim K7 of proofs/pingo-keys.md speaks of each game that reads the hidden draws through known values and `t` alone. A `Reader` is such a game.
It gets a uniform matrix and runs any code on any oracles. Then pieces and noises are drawn. With no further call, the game adds a shift of its choice to the
hidden sum, and it sees the open values, the fraction of the shifted sum and the image of its integer part. With a dealer the shift is the
sum of the other pieces. In key generation it also holds what the corrupt parties open, and their pieces are fixed before the hidden
draws. The first code may fix such pieces itself, since the last code can put them in place of the open ones (`Witness/Reader`).

* `SameProblem` ties `mlweC` to Glaze's form of MLWE with continuous errors, and `NormalForm` links it to `mlweR`.
* `Embeds` is K7 and Lemma 3: the game is bounded by MLWE with continuous errors and the game on a uniform fraction and a uniform `t`.
* `Decides` reads this for the dealer of `Statement/Ramp`. It bounds the chance of acceptance, which is what a search game needs. The
  decision advantage itself is bounded by `mlweR`, and so by `mlweC` over the chance `p` of `NormalForm`.

**Beside proofs/pingo-keys.md.** That file adds a real normal value and the centre, and then rounds. Here the reduction rounds first, by the same
Gaussian of variance 4, which is its one reading of real numbers. It then adds a discrete Gaussian around the centre. This asks for 18 squared
steps of room, and each row has 140 or more at the widths of that file. The factor `1 + 2⁻¹⁴` holds its `exp Λ_emb` too. The game at the end draws a
uniform fraction, where that file shows the true one. It covers the fraction of errors of width 1 or more, and the same factor holds this step. The shift may read the
estimates. Draws are exact, so precision and work are not priced. The planted matrix takes 256 inversions of a 5 by 5 matrix. That key generation
is such a game is not claimed, and K7 is stated on a ramp alone. -/
noncomputable section
namespace Pingo.Ramp
open Classical Finset Function MeasureTheory
open Common Coin JointTest
open Glaze.Game (continuousMlwe noisy cancelling)
open scoped ENNReal

/-- The distinguisher that joins integers and differences to reals in `[0, q)`, reads them through `read`, and runs a program on the value. -/
def reading {Q V : Type} {R : Q → Type} (E : Env Q R) (read : RealPair → PMF V) (D : Square × Mat → V → Common.Prog Q R Prop) :
    Continuous := fun M f b => .ofReal (E.Pr do D M (← sample (read (noisy b.1 f.1, noisy b.2 f.2))))
/-- **One problem.** Glaze's form is `mlweC` at such distinguishers. -/
def SameProblem : Prop := ∀ (V : Type) [Inhabited V] [Countable V] (a : ℝ × ℝ) (read : RealPair → PMF V) D,
  (∀ v, Measurable (read · v)) → |continuousMlwe a read D| = mlweC a (reading World.rom.env read D)
/-- The chance that `D` accepts a uniform matrix, a uniform fraction and a uniform vector. -/
def onCube (D : Mat → RealPair → Vec 6 Fq → ℝ≥0∞) : ℝ :=
  (∫⁻ f, mean (unif Mat) fun A => mean (unif _) (D A f) ∂(cube 5).prod (cube 6)).toReal
/-- **The normal form.** An invertible upper matrix has one matrix `-A₁ A₀⁻¹`. It is invertible with a chance `p` near one, and the change
scales the advantage against `mlweR` by `p`. A uniform fraction covers that of a normal value up to the smoothing errors. -/
def NormalForm : Prop := (∀ M : Square × Mat, Bijective M.1.app → (∃! B : Mat, ∀ x, B.app (M.1.app x) = -M.2.app x) ∧
    ∀ D f b, normalForm D M f b = D (cancelling M) f (b.2 + (cancelling M).app b.1)) ∧
  let p := ((Common.unif Square).toOuterMeasure {A | Bijective A.app}).toReal
  1 - 256 / (q - 1) ≤ p ∧ ∀ (a : ℝ × ℝ) (D : Mat → RealPair → Vec 6 Fq → ℝ≥0∞),
    mlweC a (normalForm D) = p * mlweR a.1 a.2 D ∧
    (0 < a.1 → 0 < a.2 → (∀ A b, Measurable (D A · b)) → (∀ A f b, D A f b ≤ 1) →
      Ladder.uniformR a.1 a.2 D ≤ (1 + Gauss.delta a.1) ^ 1280 * (1 + Gauss.delta a.2) ^ 1536 * onCube D)

variable {K : Ramp} {ρ : Row} (U : Finset (Fin ρ.N))
/-- The draw without the pieces that no party of `U` holds. It keeps all estimates. -/
def Draw.opened (d : K.Draw ρ) : K.Draw ρ := ⟨fun V => if U ⊆ V.1 then 0 else d.piece V, d.est⟩
/-- The hidden sum. -/
def Draw.hidden (d : K.Draw ρ) : Pair := ∑ V with U ⊆ V.1, d.piece V
/-- `m(y)`, from the bare estimates of the groups that miss `U`. -/
def Draw.centre (o : K.Draw ρ) : RealPair :=
  let y := real (∑ G with Disjoint G.1 U, (o.est G - ∑ V with Disjoint V.1 G.1, o.piece V))
  ((K.onRow ρ gain).1 • y.1, (K.onRow ρ gain).2 • y.2)
/-- Rounds each real to the grid by a discrete Gaussian of variance 4 around it, in steps. -/
def rounding (y : RealPair) : PMF Pair := around (2, 2) ((1024 : ℝ) • y)
variable (K ρ) in
/-- The variance that errors of the widths `a` and the rounding leave. -/
def room (a : ℝ × ℝ) : ℝ × ℝ := ((K.onRow ρ spread).1 - (1024 * a.1) ^ 2 - 4, (K.onRow ρ spread).2 - (1024 * a.2) ^ 2 - 4)
variable (K ρ) in
/-- The premises on the numbers. -/
def Roomy (a : ℝ × ℝ) : Prop := K.Keeps ρ a ∧ 1 ≤ a.1 ∧ 1 ≤ a.2 ∧ 18 ≤ (K.room ρ a).1 ∧ 18 ≤ (K.room ρ a).2
/-- `A₀` is invertible. -/
def Regular (A : Square) : Prop := Injective A.app
/-- A uniform fraction. -/
def fractions : PMF Pair := indep₂ (fun _ => interval 0 1023) fun _ => interval 0 1023

/-- A game that reads the hidden draws through the open values, a fraction and an image. -/
structure Reader (K : Ramp) (ρ : Row) (Q : Type) (R : Q → Type) where
  X : Type
  /-- The code before the draws. -/
  before : Mat → Common.Prog Q R X
  /-- What is added to the hidden sum, in steps. It reads the result of the first code and the open values, and makes no call. -/
  shift : X → K.Draw ρ → Pair
  /-- The code after the draws, on the open values, the fraction and the image. -/
  after : X → K.Draw ρ → Pair → Vec 6 Fq → Common.Prog Q R Prop
namespace Reader
variable {Q : Type} {R : Q → Type} (G : Reader K ρ Q R)
/-- The game. -/
def play : Common.Prog Q R Prop := do
  let A ← sample (unif Mat); let x ← G.before A; let d ← sample (K.draw ρ)
  let z := d.hidden U + G.shift x (d.opened U)
  G.after x (d.opened U) (frac z) (image A (int z))
/-- The game on a uniform fraction and the vector `t`, which a solver takes from its instance. -/
def ideal (A : Mat) (t : Vec 6 Fq) : Common.Prog Q R Prop := do
  let x ← G.before A; let d ← sample (K.draw ρ)
  G.after x (d.opened U) (← sample fractions) t
/-- The reduction, on the matrices `M` and the rounded samples `b`. It gives up if `A₀` is singular, and else plants `A = -A₁ A₀⁻¹`. It forgets
the hidden pieces and adds a Gaussian around `m(y)` to the samples. The secret of the samples cancels in the image. -/
def reduce (a : ℝ × ℝ) (M : Square × Mat) (b : Pair) : Common.Prog Q R Prop := if Regular M.1 then do
    let x ← G.before (cancelling M); let o := (← sample (K.draw ρ)).opened U
    let z := b + (← sample (around (√(K.room ρ a).1, √(K.room ρ a).2) (o.centre U))) + G.shift x o
    G.after x o (frac z) (image (cancelling M) (int z))
  else pure False
end Reader

/-- **Embedding** (K7, Lemma 3), for all oracles and each set `U` of `f` parties. The distinguisher is measurable and at most 1, and the
reduction makes the calls of the game. The rows on a ramp meet the premises at all widths from 1 up to 7.2 and 1.475. -/
def Embeds : Prop := (∀ (ρ : Row) (K : Ramp) (U : Finset (Fin ρ.N)) (a : ℝ × ℝ) (Q : Type) (R : Q → Type) (E : Env Q R)
    (G : Reader K ρ Q R), ρ ∈ rows → K.Roomy ρ a → #U = ρ.f → let D := reading E rounding (G.reduce U a)
    E.Pr (G.play U) ≤ (1 + 2⁻¹ ^ 14) * (mlweC a D + E.Pr do G.ideal U (← sample (unif _)) (← sample (unif _))) ∧
    (∀ M b, Measurable (D M · b)) ∧ (∀ M f b, D M f b ≤ 1) ∧ (∀ b, Measurable (rounding · b)) ∧
    ∀ o n m, (∀ A, Law.Calls o (G.before A) n) → (∀ x d φ t, Law.Calls o (G.after x d φ t) m) →
      ∀ M b, Law.Calls o (G.reduce U a M b) (n + m)) ∧
  ∀ ρ ∈ rows, ρ.key = .ramp → ∀ a : ℝ × ℝ, 1 ≤ a.1 → a.1 ≤ 7.2 → 1 ≤ a.2 → a.2 ≤ 1.475 → (rampOf ρ).Roomy ρ a

/-- The game with a dealer: it draws a seed, shifts by the other pieces, and runs `D`. -/
def dealer (D : K.Draw ρ × Pair → World.rom.Distinguisher (Vec 6 Fq)) : Reader K ρ Bytes fun _ => Out :=
  ⟨Rho × Mat, fun A => (·, A) <$> sample (unif Rho), fun _ o => o.total, fun x o φ t => D (o, φ) x t⟩
/-- The advantage of the reduction that runs `D`, in Glaze's form. -/
def advantage (a : ℝ × ℝ) (D : K.Draw ρ × Pair → World.rom.Distinguisher (Vec 6 Fq)) : ℝ :=
  |continuousMlwe a rounding ((dealer D).reduce U a)|
variable (K) in
/-- The open values of a deal, with a uniform fraction. -/
def blind : PMF (K.Draw ρ × Pair) := do pure ((← K.draw ρ).opened U, ← fractions)
/-- **A dealt key.** The chance that `D` accepts the key's image is bounded by MLWE with continuous errors and its chance on uniform values.
For a key-only forger the last chance is at most SelfTargetMSIS. The advantage in telling the image from uniform is at most that
against MLWE with a rounded secret, plus `2⁻²⁰⁰`, at a distinguisher that is measurable and at most 1. -/
def Decides : Prop := ∀ (ρ : Row) (K : Ramp) (shape : Shape) (U : Finset (Fin ρ.N)) (a : ℝ × ℝ), ρ ∈ rows → K.Roomy ρ a → #U = ρ.f →
  let shown := (K.deal ρ shape).map fun d => (K.seen U d.1, d.2)
  (∀ D : K.Draw ρ × Pair → World.rom.Distinguisher (Vec 6 Fq),
    (Common.Pr do let x ← sample (unif (Rho × Mat)); let d ← sample shown; D d.1 x (image x.2 d.2)) ≤ (1 + 2⁻¹ ^ 14) *
      (advantage U a D + Common.Pr do let x ← sample (unif _); let o ← sample (K.blind U); D o x (← sample (unif _)))) ∧
  (∀ B, keyOnly shown B ≤ (1 + 2⁻¹ ^ 14) * (advantage U a (accepting B) + World.rom.stmsis65 (solving (K.blind U) B))) ∧
  ∀ D, |decides shown D| ≤ mlweR a.1 a.2 (K.rounded U a D) + 2⁻¹ ^ 200 ∧
    (∀ A b, Measurable (K.rounded U a D A · b)) ∧ ∀ A f b, K.rounded U a D A f b ≤ 1
end Pingo.Ramp
