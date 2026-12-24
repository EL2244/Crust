import Pingo.Scores.Statement.Twist
import Pingo.Squares.Statement.Shape
import JointTest.Statement.Redraw
import Rime.Model.Functions

/-! # Pingo: the integer programs, and the step to exact draws (lemma F)

The programs Fix, Latent, Nonce and Score are a second instance of `Draws` (`programs`). The table of precisions (`Routine.Meets`)
stands between them and the price: any routine that meets the table has a small Rényi divergence from the exact draws
(`Priced`), and the printed programs give nonce and score the distribution of such a routine (`ProgramsMeet`). `FixedDraws` is the step on the game on attempts.

**Model.** Integers are exact, `/` rounds down, and each call of bits gives a uniform integer. A loop of independent tries is the
distribution of a try given that it is kept, and the number of tries is not shown. A rest is `x̂/D` with integers `x̂`. Behind the
state of a routine lies a real latent, whose distribution given the state is `behind`.

**Departures.** The table asks `2^(-81.72)` of the sampler for `n₀`, where `proofs/pingo-fixed.md` computes `2^(-81.8)`, and the sum stays under `2^(-81.6)`.
The counts of tries, which that file also prices, are left out, and so no claim reads the rate 1/32 of the radius. The table
allows no exceptional direction (`ε_dir = 0`), which the printed programs meet and Glaze's direction does not. The exact radius is above 8 (`latent'`), where
the exact form of that file has no floor.

**Limits.** The constants are exact roundings of real numbers, and no claim of this folder ties them to the tables of the code (`Refine.Pingo.scores`, `draws`
and `keyCheck` do, on the first ten rows). `FixedDraws` speaks
of the game on attempts, in which direction and radius show through nonce and score alone. `Pingo/Statement/Programs` joins it
to the protocol. The premise on the deal asks the key check for every set of
`T'` parties, which the keys for small families do not serve. -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory Finset Classical Real JointTest Pingo.Coin Pingo.Relation
open Pingo.Squares (horner isqrt atRoots fromRoots lowEnd highEnd variance)
open Common
open scoped ENNReal Matrix

/-- `bits(n)`. -/
def bits (n : ℕ) : PMF ℤ := interval 0 (2 ^ n - 1)

/-- Lines 2 and 3 of Score: the score from `X` at 80 bits. The three words are drawn again at their two extreme corners. -/
def dithered (X : ℤ) : PMF ℤ :=
  (given (do pure (← bits 70, ← bits 70, ← bits 80) : PMF (ℤ × ℤ × ℤ)) fun u =>
    let top := (u.1 / 2 ^ 44, u.2.1 / 2 ^ 44, u.2.2 / 2 ^ 44)
    top ≠ (2 ^ 26 - 1, 2 ^ 26 - 1, 0) ∧ top ≠ (0, 0, 2 ^ 36 - 1)).map fun u => Squares.scored X u.1 u.2.1 u.2.2

/-- **The price of the score.** If `X` lies within `2⁻⁵⁷` of `θ̂/δ`, the score has the divergence `2^(-86.5)` at most from the exact score. -/
def ScorePrice : Prop := ∀ (X : ℤ) (θ : ℝ), |X / 2 ^ 80 - θ / delta| ≤ 2⁻¹ ^ 57 →
  renyi 16384 (dithered X) (scoreLaw θ) ≤ .ofReal (exp (16383 * 2 ^ (-86.5 : ℝ)))

/-! ## The table of precisions -/

/-- The free parts of the programs of one signer in one attempt: a state with the latent behind it, the draw of `n₀`, the
centre, the coins of the rounding, and `X` at each challenge. -/
structure Routine (d m : ℕ) where
  State : Type
  law : PMF State
  behind : State → Measure (Glaze.Vec (m + 1))
  base : PMF (Fin d → ℤ)
  centre : State → (Fin d → ℤ) → Fin d → ℝ
  keep : State → (Fin d → ℤ) → Fin d → ℤ → ℝ
  units : State → Glaze.Vec m → ℤ

variable {d m : ℕ} {W : Type}

/-- Nonce and score under a routine, where the rule `c` picks the challenge from the nonce, or asks for no score. -/
def Routine.shows (R : Routine d m) (I : Images d W) (c : (Fin d → ℤ) → Option (Glaze.Vec m)) : PMF ((Fin d → ℤ) × ℤ) := do
  let s ← R.law
  let y ← programNonce I R.base (R.centre s) (R.keep s)
  pure (y, ← (c y).elim (pure 0) fun c => dithered (R.units s c))

/-- The same under exact draws, for a latent from `μ`. -/
def exactShows (I : Images d W) (P : Glaze.Party d m) (μ : Measure (Glaze.Vec (m + 1))) (c : (Fin d → ℤ) → Option (Glaze.Vec m)) :
    PMF ((Fin d → ℤ) × ℤ) := mix μ fun g => do
  let y ← nonceLaw I P g
  pure (y, ← (c y).elim (pure 0) fun c => scoreLaw ((atChallenge P c).padded g))

/-- The table, for a signer `P` with the deviations `s` and the matrix `M` of `Shapes`, the exact latent `μ` and the admissible challenges `ok`. -/
structure Routine.Meets (R : Routine d m) (P : Glaze.Party d m) (s : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (μ : Measure (Glaze.Vec (m + 1))) (ok : Glaze.Vec m → Prop) : Prop where
  /-- Direction and radius: the latent behind a run has at most `1 + 2^(-86.7)` times the exact distribution. -/
  latent : (∀ x, IsProbabilityMeasure (R.behind x)) ∧
    ∀ t, MeasurableSet t → mean R.law (fun x => R.behind x t) ≤ .ofReal (1 + 2 ^ (-86.7 : ℝ)) * μ t
  base : renyi 16384 R.base (gaussVec s) ≤ .ofReal (exp (16383 * 2 ^ (-81.72 : ℝ)))
  keeps : ∀ x ∈ R.law.support, ∀ n ∈ R.base.support, ∀ i, JointTest.Keeps (R.centre x n i) (R.keep x n i)
  centre : ∀ x ∈ R.law.support, ∀ᵐ g ∂(R.behind x), ∀ n ∈ R.base.support,
    ∑ i, (R.centre x n i - (P.lift *ᵥ (Glaze.Party.head g).ofLp + M *ᵥ fun j => (n j : ℝ)) i) ^ 2 ≤ (2 ^ (-46.9 : ℝ)) ^ 2
  units : ∀ x ∈ R.law.support, ∀ᵐ g ∂(R.behind x), ∀ c, ok c → |R.units x c / 2 ^ 80 - (atChallenge P c).padded g / delta| ≤ 2⁻¹ ^ 57

/-- **Lemma F for one signer.** A routine that meets the table has the divergence `2^(-81.6)` of order `2¹⁴` at most from the exact draws,
for each rule with admissible challenges. -/
def Priced : Prop := ∀ (d m : ℕ) (W : Type) [Finite W] (I : Images d W) (P : Glaze.Party d m) s M (μ : Measure (Glaze.Vec (m + 1)))
  [IsProbabilityMeasure μ] ok (R : Routine d m) c, Shapes I P s M → (noise P).PosDef → R.Meets P s M μ ok → (∀ y, ∀ c' ∈ c y, ok c') →
  renyi 16384 (R.shows I c) (exactShows I P μ c) ≤ .ofReal (exp (16383 * 2 ^ (-81.6 : ℝ)))

/-! ## The printed programs -/

/-- Lines 1 to 3 of Fix: the direction at 80 bits. -/
def hatLaw : PMF (Fin 257 → ℤ) := do
  let v ← given (each 128 fun _ => bits 192) fun v => ∃ j, 2 ^ 191 ≤ v j
  let p ← each 129 fun _ => given (do pure ((← bits 105) - 2 ^ 104, (← bits 105) - 2 ^ 104) : PMF (ℤ × ℤ)) fun p =>
    2 ^ 204 + 2 ^ 106 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 208 - 2 ^ 106
  let s : Fin 130 → ℤ := Fin.cons 0 (Fin.snoc (α := fun _ => ℤ) (v ∘ Tuple.sort v) (2 ^ 192))
  pure (Squares.Words.hat ⟨s, fun j => (p j).1, fun j => (p j).2, 0, 0, 0, 0, 0, 0, 0⟩)

/-- The radius at 112 bits that a word proposes in shell `l`. -/
def proposed (l : ℕ) (word : ℤ) : ℤ := lowEnd (reach 257) l + (highEnd (reach 257) l - lowEnd (reach 257) l) * word / 2 ^ 128

/-- `SC_l`. -/
def scaleOf (l : ℕ) : ℤ :=
  let width : ℝ := (highEnd (reach 257) l - lowEnd (reach 257) l) / 2 ^ 112
  ⌊2 ^ 124 * exp (-5 / 4) *
    (width / (32 * ((1 - cut) * (chance l - chance (l + 1))) * (2 ^ (127.5 : ℝ) * Gamma 128.5))) ^ (1 / 256 : ℝ)⌋

/-- The threshold `h` that keeps a proposed radius. -/
def threshold (l : ℕ) (rad : ℤ) : ℤ :=
  let e := horner (List.ofFn fun k : Fin 29 => 2 ^ 120 / k.val.factorial) (5 * 2 ^ 117 + -rad ^ 2 / 2 ^ 114) 120
  (fun h => h ^ 2 / 2 ^ 120)^[8] (scaleOf l * rad / 2 ^ 116 * (e ^ 2 / 2 ^ 120) / 2 ^ 120)

/-- Line 2 of Latent: the radius at 112 bits. -/
def radiusProgram (l : ℕ) : PMF ℤ :=
  (given (do pure (proposed l (← bits 128), ← bits 120) : PMF (ℤ × ℤ)) fun x => x.2 < threshold l x.1).map Prod.fst

/-- Line 1 of Nonce: Rime's sampler at the variances of the row, drawn again at a failure. -/
def sampled (r : Row) : PMF Nonce :=
  (given ((unif Rime.Strings).map (Rime.gaussianSample ((variance r false).toNat, 1) ((variance r true).toNat, 1))) (·.isSome)).map
    fun x i => if h : i.val < 5 * 256 then (x.getD 0).1 ⟨i, h⟩ else (x.getD 0).2 ⟨i - 5 * 256, by omega⟩

section Centre
variable (r : Row) (D : ℤ) (x : Fin 11 → Fin 256 → ℤ) (κ : Fin 128 → ℤ)
/-- Line 5 of Shape: `κ⁻¹` at the roots, at 96 bits. -/
def inverseAt (k : Fin 128) : ℤ := round (2 ^ 96 * varpi) * 2 ^ 96 / (atRoots κ k / 2 ^ 24)
/-- Line 6: `inv`. -/
def inv (t : Fin 128) : ℤ := fromRoots (inverseAt κ) t / 2 ^ 127
/-- Lines 5 and 6: `phi`. -/
def phi (t : Fin 128) : ℤ := fromRoots (fun k =>
  let j := inverseAt κ k ^ 2 / 2 ^ 96
  j * 2 ^ 96 / (2 ^ 96 + isqrt ((2 ^ 96 - atRoots (Squares.load r x D) k / 2 ^ 120 * j / 2 ^ 120) * 2 ^ 96))) t / 2 ^ 127
/-- Lines 2 and 3 of Nonce: the centre at 64 bits, for the latent `g` at 80 bits. -/
def centreOf (g : Fin 257 → ℤ) (n : Nonce) (i : Fin (11 * 256)) : ℤ :=
  let w : Fin 256 → ℤ := fun t => ∑ p : Bool, (∑ j with decide (5 ≤ j.val) = p,
    spin (adjoint (x j)) (fun e => n (finProdFinEquiv (j, e))) t) * 2 ^ 96 / (D * variance r p)
  let pull : Fin 256 → ℤ := fun t =>
    (spin (whole (inv κ)) (fun e => g e.castSucc) t * 2 ^ 16 - spin (whole (phi r D x κ)) w t) / 2 ^ 112
  n i * 2 ^ 64 + spin (x i.divNat) pull i.modNat / (D * 2 ^ 16)
end Centre

/-- Line 4 of Nonce: the chance to keep the value `v` at the centre `c` at 64 bits. A word of 80 bits is below an integer `h` with the
chance `h/2⁸⁰`. -/
def keepOf (c v : ℤ) : ℝ :=
  let f := c - (c + 2 ^ 63) / 2 ^ 64 * 2 ^ 64
  horner (List.ofFn fun k : Fin 22 => ⌊2 ^ 80 * exp (-7 / 8 - 1 / 2048) / k.val.factorial⌋)
    ((2 * v * f * 2 ^ 64 - f ^ 2 + 897 * 2 ^ 126) / 2 ^ 57) 80 / 2 ^ 80

/-- Line 1 of Score. -/
def unitsOf (r : Row) (κ : Fin 128 → ℤ) (c : Challenge) (g : Fin 257 → ℤ) : ℤ :=
  -(((∑ k, spin c (whole κ) k * g k.castSucc) * 2 ^ 64 +
    isqrt ((r.Bt ^ 2 - ∑ k, spin c (whole κ) k ^ 2) * 2 ^ 128) * g (Fin.last 256)) / 2 ^ 78) -
      round (2 ^ 51 * (r.Bt : ℝ) ^ 2 * Coin.delta)

/-- The scaled rest `x̂`. -/
def scaledRest (D : ℤ) (x : Part) (j : Fin 11) (t : Fin 256) : ℤ := round (D * x.rest j t)

/-- The programs, for the scale `D` and strings that give the vectors `vec`. A signer holds the direction, then the radius and the
latent. -/
def programs (r : Row) (D : ℤ) (tw : Twists) (vec : tw.W → Squares.Vectors) : Draws tw.W where
  Held := (Fin 257 → ℤ) × ℤ × (Fin 257 → ℤ)
  fix := do
    let hat ← hatLaw; let a ← Squares.direction hat; let u ← shift
    pure (fun | .dir t => a t | .u => u, hat, 0, 0)
  commit A x w e h := do
    let rad ← radiusProgram (shell (rank (e .u) (tw.shift w)))
    let g t := rad * (vec w).turned h.1 t / 2 ^ 112
    let c := centreOf r D (scaledRest D x) x.kappa g
    let y ← programNonce (images A) (sampled r) (fun n i => c n i / 2 ^ 64) fun n i => keepOf (c n i)
    pure (y, h.1, rad, g)
  score x c h := (·, h) <$> dithered (unitsOf r x.kappa c h.2.2)
  radius h := pure h.2.1

/-- The part has the rest `x̂/D`, and it passes the key check, as each part does whose `κ` comes from Shape (`Squares.Shaped`). -/
def OnScale (r : Row) (D : ℤ) (x : Part) : Prop := (∀ j t, x.rest j t = scaledRest D x j t / D) ∧ x.Passes r

/-- The vectors give the rotation of the string, they are long, and their squared norms sum to at most `2²⁰`. -/
def Turns (tw : Twists) (vec : tw.W → Squares.Vectors) : Prop :=
  ∀ w, tw.turn w = (vec w).turn ∧ (vec w).Long ∧ ∑ t, (vec w).square t ≤ 2 ^ 20 * 2 ^ 56

/-- Nonce and score of one signer under the draws `S`. -/
def drawnBy {W : Type} (S : Draws W) (A : Mat) (x : Part) (w : W) (c : Nonce → Option Challenge) : PMF (Nonce × ℤ) := do
  let f ← S.fix; let y ← S.commit A x w f.1 f.2
  pure (y.1, ← (c y.1).elim (pure 0) fun c => (·.1) <$> S.score x c y.2)

/-- A challenge as a real vector. -/
def realChallenge (c : Challenge) : Glaze.Vec 256 := WithLp.toLp 2 fun k => c k

/-- **The printed programs draw nonce and score as a routine that meets the table**, on each row, at a matrix with even cosets, for each such part and each string. -/
def ProgramsMeet : Prop := ∀ r ∈ rows, ∀ (D : ℤ) (tw : Twists) vec (A : Mat) (x : Part) (w : tw.W), 0 < D → Turns tw vec →
  Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A → OnScale r D x →
  ∃ (R : Routine (11 * 256) 256) (M : Matrix _ _ ℝ), let s i := (x.checked r).dev (Fin.divNat i)
    Shapes (images A) (x.party r 0) s M ∧
    R.Meets (x.party r 0) s M (latent' 257 (tw.turn w) (tw.shift w)) (fun c => ∃ c', Fit c' ∧ c = realChallenge c') ∧
    ∀ c, drawnBy (programs r D tw vec) A x w c = R.shows (images A) fun y => (c y).map realChallenge

/-- **The printed strings give such vectors.** -/
def PrintedTurns : Prop := ∀ [Nonempty KeptWords], Turns printed fun w => vectors w.2

/-- The same design with exact draws. -/
@[reducible] def _root_.Pingo.Family.exactly (Γ : Family) : Family := { Γ with draws := exact Γ.row Γ.tw }

/-- The same handed values. -/
def _root_.Pingo.Handed.exactly {Γ : Family} (h : Handed Γ) : Handed Γ.exactly :=
  ⟨h.Open, h.seen, h.more, h.part, h.rests, h.shares⟩

/-- **Lemma F on the game on attempts.** The programs give way to exact draws at the factor `e^Λ` with `Λ = Q_a T' 2^(-81.6)` and the
power `1 - 2⁻¹⁴`, for the same adversary and each deal whose parts lie on the scale and pass the key check. The term `2⁻²¹⁹` pays for
a matrix that does not smooth. -/
def FixedDraws : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (D : ℤ) vec
  (N : Test.Counts) (deal : PMF (Dealt Γ × Pair)) (A : (test Γ C h some).Player (Bytes × Sig)),
  Γ.row ∈ rows → 0 < D → Turns Γ.tw vec → Γ.draws = programs Γ.row D Γ.tw vec →
  (∀ d ∈ deal.support, ∀ B : Team Γ, ∀ i ∈ B.1, OnScale Γ.row D (d.1.2 i B.1)) →
  (test Γ C h some).forgery N deal A ≤ 1 / 2 ^ 219 + exp (N.a * Γ.row.active * 2 ^ (-81.6 : ℝ)) *
    (test Γ.exactly C h.exactly some).forgery N deal (Test.Player.across (T := test Γ C h some)
      (draw := (test Γ.exactly C h.exactly some).draw)
      (score := (test Γ.exactly C h.exactly some).score) A) ^ (1 - 1 / 16384 : ℝ)

end Pingo.Scores
