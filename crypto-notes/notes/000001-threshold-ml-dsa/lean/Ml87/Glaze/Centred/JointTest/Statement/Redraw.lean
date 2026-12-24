import Ml87.Glaze.Centred.JointTest.Statement.Core
-- A copy of `Glaze.Centred.JointTest.Statement.Redraw` at the constants of ML-DSA-87.
/-! # From integer programs to exact draws

A signer draws its nonce and its score by integer programs, and the game on attempts is analysed for exact draws. `Redraws` is
the step between them: if nonce and score of one signer have a small Rényi divergence from their exact form, for every rule
that picks the challenge from the nonce, then the chance of a forgery changes by a factor and a power. `NoncePrice` bounds the
divergence of Glaze's nonce: an integer vector `n₀`, a centre that reads it, a rounding of deviation 16 by a
table and a coin, and a second draw if the image is not kept.

**Model.** The premise on the centre holds for each `n₀` that `base` can give, so a design whose bound holds for regular draws alone must cut
`base` to them and pay for the rest outside. A loop of independent tries is the distribution of a try given that it is kept. The number of tries is not shown here.
The specification opens these numbers, for the rounding, for `n₀` and for a second nonce, which has a chance of about `2⁻¹²`. Their price is in no claim: proofs/glaze.md puts it
under `2⁻⁹⁸` for an attempt.
The bit that a signer cannot prove its score is not carried over, and neither is the chance `reaches` of a state, so the step serves
the chance of a forgery alone. The moment `renyi a p p'` is `e^{(a - 1) d}` for the divergence `d` of order `a`. -/
noncomputable section
namespace JointTest
open Common Common.KeyOnly Classical Finset Real
open scoped ENNReal Matrix

namespace Test
variable (T : Test)

/-- The same design with other draws. -/
@[reducible] def redraw (L : Type) (draw : T.Known → Key → T.Team → T.Member → T.Twist → PMF (L × Pair))
    (score : T.Known → Key → T.Team → T.Member → L → Chal → PMF (ℤ × Bool)) : Test := { T with Latent := L, draw, score }

variable {T} {L : Type} {draw : T.Known → Key → T.Team → T.Member → T.Twist → PMF (L × Pair)}
  {score : T.Known → Key → T.Team → T.Member → L → Chal → PMF (ℤ × Bool)}

/-- The same call in the other game. -/
def Act.across : T.Act → (T.redraw L draw score).Act
  | .start A => .start A | .toss e => .toss e | .draw i tw => .draw i tw | .last i tw msg shift => .last i tw msg shift
  | .score i c => .score i c | .release n => .release n

/-- The same reply. -/
def Act.back : (x : T.Act) → (x.across : (T.redraw L draw score).Act).Reply → x.Reply
  | .start _, r | .toss _, r | .draw .., r | .last .., r | .score .., r | .release _, r => r

/-- The same adversary in the other game. -/
def Player.across {α : Type} (A : T.Player α) : (T.redraw L draw score).Player α := fun o => (A o).via fun
  | .inl x => call (R := Two (fun _ => Out) (T.redraw L draw score).Reply) (.inl x)
  | .inr (.inl u) => call (R := Two (fun _ => Out) (T.redraw L draw score).Reply) (.inr (.inl u))
  | .inr (.inr (a, x)) => x.back <$> call (R := Two (fun _ => Out) (T.redraw L draw score).Reply) (.inr (.inr (a, x.across)))

variable (T) in
/-- Nonce and score of one signer, where the rule `c` picks the challenge from the nonce, or asks for no score. -/
def shows (κ : T.Known) (k : Key) (A : T.Team) (i : T.Member) (tw : T.Twist) (c : Pair → Option Chal) : PMF (Pair × ℤ) := do
  let d ← T.draw κ k A i tw
  pure (d.2, ← (c d.2).elim (pure 0) fun c => (·.1) <$> T.score κ k A i d.1 c)
end Test

/-- **Other draws.** Let crews have at most `h` members, and let nonce and score of each member have a divergence of order `a` of at
most `d` from those under other draws, at each good key, twist and rule with admissible challenges. Then `N.a` attempts cost the
factor `e^{N.a h d}` and the power `1 - 1/a`. -/
def Redraws : Prop := ∀ (T : Test) (L : Type) draw score (good : T.Known → Key → Prop) (h : ℕ) (a d : ℝ) (N : Test.Counts)
  (deal : PMF (T.Known × Pair)) (A : T.Player (Bytes × Sig)), 1 < a → 0 ≤ d → (∀ B, #(T.crew B) ≤ h) →
  (∀ κ k, good κ k → ∀ B, ∀ i ∈ T.crew B, ∀ tw c, (∀ y, ∀ c' ∈ c y, Fit c') →
    renyi a (T.shows κ k B i tw c) ((T.redraw L draw score).shows κ k B i tw c) ≤ .ofReal (exp ((a - 1) * d))) →
  T.forgery N deal A ≤ spoilt deal good + exp (N.a * h * d) * (T.redraw L draw score).forgery N deal A.across ^ (1 - 1 / a)

/-! ## The nonce -/

/-- The mass of `v` in the table, in units of `2⁻¹²⁸`. -/
def tableMass (v : ℤ) : ℕ := if |v| ≤ 224 then ⌊2 ^ 128 * (gauss 16 0 v).toReal⌋₊ else 0

/-- `Table`: the value in `[-224, 224]` whose masses, summed in rising order, first pass a word of 128 bits, or none. -/
def table (x : Fin (2 ^ 128)) : Option ℤ :=
  ((List.range 449).find? fun j => x.val < ∑ i ∈ range (j + 1), tableMass (i - 224)).map fun j => (j : ℤ) - 224

/-- A coin that falls true with the chance `p`, cut to `[0, 1]`. -/
def flip (p : ℝ) : PMF Bool := mix (MeasureTheory.volume.restrict (Set.Ico 0 1)) fun w : ℝ => pure (decide (w < p))

/-- The rounding of a centre `c`: a value from the table, kept with the chance `keep v`, plus the integer nearest to `c`. -/
def rounded (c : ℝ) (keep : ℤ → ℝ) : PMF ℤ :=
  (given (do let v ← table <$> Common.unif _; pure (v, ← flip (v.elim 0 keep))) fun x => x.2).map fun x => ⌊c + 1 / 2⌋ + x.1.getD 0

/-- The chance to keep a value lies within the share `2^(-62.7)` of the one that gives the discrete Gaussian around `c`. -/
def Keeps (c : ℝ) (keep : ℤ → ℝ) : Prop := ∀ v : ℤ, |v| ≤ 224 →
  let f := c - ⌊c + 1 / 2⌋; |keep v / exp ((2 * v * f - f ^ 2 - 224) / 512) - 1| ≤ 2 ^ (-62.7 : ℝ)

/-- The nonce of the programs: `n₀` from `base`, each coefficient rounded around its centre, given that the image is kept. -/
def programNonce {d : ℕ} {W : Type} (I : Images d W) (base : PMF (Fin d → ℤ)) (centre : (Fin d → ℤ) → Fin d → ℝ)
    (keep : (Fin d → ℤ) → Fin d → ℤ → ℝ) : PMF (Fin d → ℤ) :=
  given (do let n ← base; indep fun i => rounded (centre n i) (keep n i)) fun y => I.image y ∈ I.good

/-- What the nonce asks of the signer: `Σ = Σ₀ + 16² I` for a diagonal `Σ₀` with deviations `s` of at least 1,000, a matrix `M` with
`M Σ₀ Mᵀ = Σ₀ - X κ⁻² Xᵀ` that stretches by at most 6.2, smoothing at `2⁻¹¹⁰`, and a share of kept images of at least `1 - 2^(-11.9)`. -/
structure Shapes {d m : ℕ} {W : Type} (I : Images d W) (P : Glaze.Party d m) (s : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : Prop where
  size : d ≤ 3840
  wide : ∀ i, 1000 ≤ s i
  cov : P.cov = Matrix.diagonal fun i => s i ^ 2 + 16 ^ 2
  shape : M * Matrix.diagonal (fun i => s i ^ 2) * Mᵀ = Matrix.diagonal (fun i => s i ^ 2) - P.lift * P.liftᵀ
  stretch : ∀ v : Fin d → ℝ, ∑ i, (M *ᵥ v) i ^ 2 ≤ 6.2 ^ 2 * ∑ i, v i ^ 2
  smooth : I.Smooth (noise P) (1 / 2 ^ 110)
  share : 1 - 2 ^ (-11.9 : ℝ) ≤ I.share * #I.good

/-- **The price of the nonce** at the order `2¹⁴`. Let `n₀` have the divergence `b ≤ 2⁻⁸⁰` from the discrete Gaussian with covariance `Σ₀`, let
the centre lie within `e ≤ 2⁻⁴⁰` of `X κ⁻¹ g₀ + M n₀` in Euclidean norm, and let each coin keep as asked. Then the nonce has the
divergence `(b + 64 e² + 2⁻⁹²)/(1 - 2⁻⁸)` at most from the exact nonce at the latent `g`. -/
def NoncePrice : Prop := ∀ (d m : ℕ) (W : Type) [Finite W] (I : Images d W) (P : Glaze.Party d m) s M (g : Glaze.Vec (m + 1)) (b e : ℝ)
  (base : PMF (Fin d → ℤ)) centre keep, Shapes I P s M → 0 ≤ b → b ≤ 2⁻¹ ^ 80 → e ^ 2 ≤ 2⁻¹ ^ 80 →
  renyi 16384 base (gaussVec s) ≤ .ofReal (exp (16383 * b)) →
  (∀ n ∈ base.support, (∀ i, Keeps (centre n i) (keep n i)) ∧
    ∑ i, (centre n i - (P.lift *ᵥ (Glaze.Party.head g).ofLp + M *ᵥ fun j => (n j : ℝ)) i) ^ 2 ≤ e ^ 2) →
  renyi 16384 (programNonce I base centre keep) (nonceLaw I P g) ≤
    .ofReal (exp (16383 * ((b + 64 * e ^ 2 + 2⁻¹ ^ 92) / (1 - 2⁻¹ ^ 8))))

end JointTest
