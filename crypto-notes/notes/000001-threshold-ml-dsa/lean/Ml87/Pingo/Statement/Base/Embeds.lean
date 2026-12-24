import Ml87.Glaze.Game.Statement.Continuous
import Ml87.Pingo.Statement.Base.Keys
-- A copy of parts of `Pingo.Statement.Continuous` and `Ramp.Statement.Embeds`, in the shape of ML-DSA-87, with the true fraction in `ideal`.
/-! # Games that read a ramp key through known values and `t`, and MLWE with continuous errors

A `Reader` is a game as in claim K7 of proofs/pingo-keys.md. It gets a uniform matrix and runs any code on any oracles. Then pieces and noises are drawn. With
no further call, the game adds a shift of
its choice to the hidden sum, and it sees the open values, the fraction of the shifted sum and the image of its integer part. With a dealer the shift is the sum of
the other pieces. That key generation is such a game is not claimed.

The problem tells `A x + e` from `u + e` for a uniform vector `u` of integers, with 7 and 8 rows. It is an assumption of its own, and
`Ml87/Glaze/Game/Statement/Continuous` says how it stands to published forms. The reduction rounds the samples first, which is its one reading of real numbers, and then adds a
discrete Gaussian around the centre, where the proof of Lemma 3 in proofs/pingo-keys.md adds a real normal value and then rounds. Draws are exact, so precision and work are not priced. -/
noncomputable section
namespace Pingo
open Classical Finset Function MeasureTheory
open Common Coin JointTest
open scoped ENNReal

/-- A square matrix of seven rows, and its product with a vector. -/
abbrev Square := Fin 7 → Fin 7 → Fin 256 → Fq
def Square.app (A : Square) (v : Vec 7 Fq) : Vec 7 Fq := fun c => ∑ j, ringMul (A c.divNat j) v j c.modNat
/-- A distinguisher reads the matrices, the differences and the nearest integers. -/
abbrev Continuous := Square × Mat → RealPair → Vec 7 Fq × Vec 8 Fq → ℝ≥0∞
/-- **MLWE with continuous errors**: tell `(A₀ x + e₀, A₁ x + e₁)` from `(u₀ + e₀, u₁ + e₁)` modulo `q`, for uniform vectors `x` and `u` of
integers and normal errors of the deviations `a`. -/
def mlweC (a : ℝ × ℝ) (D : Continuous) : ℝ :=
  |(∫⁻ e, mean (unif (Square × Mat)) fun A => mean (unif (Vec 7 Fq)) fun x =>
      D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i))
        (A.1.app x + modq fun i => round (e.1 i), A.2.app x + modq fun i => round (e.2 i)) ∂(normal 7 a.1).prod (normal 8 a.2)).toReal -
    (∫⁻ e, mean (unif (Square × Mat)) fun A => mean (unif (Vec 7 Fq × Vec 8 Fq)) fun u =>
      D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i))
        (u.1 + modq fun i => round (e.1 i), u.2 + modq fun i => round (e.2 i)) ∂(normal 7 a.1).prod (normal 8 a.2)).toReal|
namespace Ramp
open Glaze.Game (continuousMlwe noisy cancelling)
/-- The distinguisher that joins integers and differences to reals in `[0, q)`, reads them through `read`, and runs a program on the value. -/
def reading {Q V : Type} {R : Q → Type} (E : Env Q R) (read : RealPair → PMF V) (D : Square × Mat → V → Common.Prog Q R Prop) :
    Continuous := fun M f b => .ofReal (E.Pr do D M (← sample (read (noisy b.1 f.1, noisy b.2 f.2))))
/-- **One problem.** Glaze's form is `mlweC` at such distinguishers. -/
def SameProblem : Prop := ∀ (V : Type) [Inhabited V] [Countable V] (a : ℝ × ℝ) (read : RealPair → PMF V) D,
  (∀ v, Measurable (read · v)) → |continuousMlwe a read D| = mlweC a (reading World.rom.env read D)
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
def Roomy (a : ℝ × ℝ) : Prop := K.Keeps ρ ∧ 2⁻¹ ≤ a.1 ∧ 2⁻¹ ≤ a.2 ∧ 18 ≤ (K.room ρ a).1 ∧ 18 ≤ (K.room ρ a).2
/-- `A₀` is invertible. -/
def Regular (A : Square) : Prop := Injective A.app
/-- A game that reads the hidden draws through the open values, a fraction and an image. -/
structure Reader (K : Ramp) (ρ : Row) (Q : Type) (R : Q → Type) where
  X : Type
  /-- The code before the draws. -/
  before : Mat → Common.Prog Q R X
  /-- What is added to the hidden sum, in steps. It reads the result of the first code and the open values, and makes no call. -/
  shift : X → K.Draw ρ → Pair
  /-- The code after the draws, on the open values, the fraction and the image. -/
  after : X → K.Draw ρ → Pair → Vec 8 Fq → Common.Prog Q R Prop
namespace Reader
variable {Q : Type} {R : Q → Type} (G : Reader K ρ Q R)
/-- The game. -/
def play : Common.Prog Q R Prop := do
  let A ← sample (unif Mat); let x ← G.before A; let d ← sample (K.draw ρ)
  let z := d.hidden U + G.shift x (d.opened U)
  G.after x (d.opened U) (frac z) (image A (int z))
/-- The game of `Pr'`: the true fraction beside the vector `t`, which a solver takes from its instance. -/
def ideal (A : Mat) (t : Vec 8 Fq) : Common.Prog Q R Prop := do
  let x ← G.before A; let d ← sample (K.draw ρ)
  G.after x (d.opened U) (frac (d.hidden U + G.shift x (d.opened U))) t
/-- The reduction, on the matrices `M` and the rounded samples `b`. It gives up if `A₀` is singular, and else plants `A = -A₁ A₀⁻¹`. It forgets
the hidden pieces and adds a Gaussian around `m(y)` to the samples. The secret of the samples cancels in the image. -/
def reduce (a : ℝ × ℝ) (M : Square × Mat) (b : Pair) : Common.Prog Q R Prop := if Regular M.1 then do
    let x ← G.before (cancelling M); let o := (← sample (K.draw ρ)).opened U
    let z := b + (← sample (around (√(K.room ρ a).1, √(K.room ρ a).2) (o.centre U))) + G.shift x o
    G.after x o (frac z) (image (cancelling M) (int z))
  else pure False
end Reader

/-- The counts that the proofs read. -/
def Shaped (ρ : Row) : Prop := ρ.f + 1 ≤ ρ.active ∧ ρ.active ≤ ρ.N ∧ ρ.N ≤ 25
/-- **Embedding** (K7 on a ramp, Lemma 3 of proofs/pingo-keys.md, in the shape 8 by 7), for all oracles and each set `U` of `f` parties. The distinguisher is measurable and at most 1,
and the reduction makes the calls of the game. -/
def Embeds : Prop := ∀ (ρ : Row) (K : Ramp) (U : Finset (Fin ρ.N)) (a : ℝ × ℝ) (Q : Type) (R : Q → Type) (E : Env Q R)
    (G : Reader K ρ Q R), Shaped ρ → K.Roomy ρ a → #U = ρ.f → let D := reading E rounding (G.reduce U a)
    E.Pr (G.play U) ≤ (1 + 2⁻¹ ^ 14) * (mlweC a D + E.Pr do G.ideal U (← sample (unif _)) (← sample (unif _))) ∧
    (∀ M b, Measurable (D M · b)) ∧ (∀ M f b, D M f b ≤ 1) ∧ (∀ b, Measurable (rounding · b)) ∧
    ∀ o n m, (∀ A, Law.Calls o (G.before A) n) → (∀ x d φ t, Law.Calls o (G.after x d φ t) m) →
      ∀ M b, Law.Calls o (G.reduce U a M b) (n + m)
/-- The game with a dealer: it draws a seed, shifts by the other pieces, and runs `D`. -/
def dealer (D : K.Draw ρ × Pair → World.rom.Distinguisher (Vec 8 Fq)) : Reader K ρ Bytes fun _ => Out :=
  ⟨Rho × Mat, fun A => (·, A) <$> sample (unif Rho), fun _ o => o.total, fun x o φ t => D (o, φ) x t⟩
/-- The advantage of the reduction that runs `D`, in Glaze's form. -/
def advantage (a : ℝ × ℝ) (D : K.Draw ρ × Pair → World.rom.Distinguisher (Vec 8 Fq)) : ℝ :=
  |continuousMlwe a rounding ((dealer D).reduce U a)|
end Ramp
end Pingo
