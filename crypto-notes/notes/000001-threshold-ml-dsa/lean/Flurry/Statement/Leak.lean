import Flurry.Statement.Vectors
/-! # The leak machine

Each answered session shows `c s + r`, where `s` is the hidden piece of the key, `c` the challenge and `r` the sum of the
`k` honest nonces, which is one exact Gaussian once nonces are deferred (`Vectors`). The machine gives such hints on request, for challenges and counts that the caller picks as it goes.
It keeps the precision matrix of what may still leak, and refuses a call that would use it up. So all hints together are
worth one noisy copy of `s`, and given that copy `s` is a discrete Gaussian of widths `a₁`, `a₂` around a known centre,
which is a stock secret plus an independent rest, up to the factor `splitting`. `Bridge` says that the vector `A s₁ + s₂` is then hidden under ML-DSA-65's
own MLWE, at a factor that depends on `a₁` and `a₂`, and slightly on the number of hints.

The reduction draws continuous Gaussians exactly and rounds them, and keeps the distribution of a real copy of the
secret. Each matrix below has one block for each polynomial, and the complex roots of `X^256 + 1` make every block
diagonal, so a hint costs a few transforms. `Grid` has the form that draws integers and keeps one vector. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Ladder
open scoped ENNReal

/-- The places of the 1,280 coefficients of the first part and the 1,536 of the second. -/
abbrev Place := Fin (5 * 256) ⊕ Fin (6 * 256)
abbrev Precision := Matrix Place Place ℝ
/-- One number for each part. -/
def perBlock (a1 a2 : ℝ) : Place → ℝ := Sum.elim (fun _ => a1) fun _ => a2
/-- The matrix of `v ↦ c v` on `n` polynomials. -/
def times (n : ℕ) (c : Fin 256 → ℤ) : Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ :=
  .of fun i k => scale c (Pi.single k 1) i
def times₂ (c : Fin 256 → ℤ) : Precision := fromBlocks (times 5 c) 0 0 (times 6 c)
/-- The rows, the widths `π` of the secret, and the widths `a` that it keeps given all that may leak. -/
structure Machine where (row : ℕ → Row) (π1 π2 a1 a2 : ℝ)
/-- A call names a row, the number `k` of nonces in the sum and the challenge `c`. -/
structure Ask where (T k : ℕ) (c : Fin 256 → ℤ)
variable (M : Machine)
/-- The precision that may leak in all. -/
def Machine.first : Precision := diagonal fun i => 1 / perBlock M.a1 M.a2 i ^ 2 - 1 / perBlock M.π1 M.π2 i ^ 2
/-- The variance `k (σ² - 4)` that a sum of `k` nonces keeps when rounding takes `4 k`. -/
def Machine.noise (x : Ask) : Place → ℝ := perBlock (x.k * ((M.row x.T).σ1 ^ 2 - 4)) (x.k * ((M.row x.T).σ2 ^ 2 - 4))
/-- The precision that is left after the call. -/
def Machine.less (x : Ask) (b : Precision) : Precision := b - (times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹ * times₂ x.c
abbrev Machine.Takes (x : Ask) (b : Precision) : Prop := 0 < x.k ∧ (M.less x b).PosDef
/-- A call gets `c s + r`, where `r` is the Gaussian that stands for a sum of `k` nonces of the row, unless no precision would be left. -/
def Machine.hint (s : Pair) (x : Ask) (b : Precision) : PMF (Option Pair × Precision) :=
  if M.Takes x b then (fun r => (some (scale₂ x.c s + r), M.less x b)) <$> (M.row x.T).wide x.k else pure (none, b)
/-- A Gaussian secret `s`, beside `A s₁ + s₂` or, in the ideal case, a uniform vector. -/
def Machine.draw (real : Prop) (A : Mat) : PMF (Pair × Vec 6 Fq) := do
  let s ← gauss₂ M.π1 M.π2; let t ← (if real then pure (image A s) else unif _); pure (s, t)
abbrev Hinted (α : Type) := Mat → Vec 6 Fq → Beside (fun _ : Ask => Option Pair) α
def Machine.chance (real : Prop) (D : Hinted Prop) : ℝ := Pr do
  let A ← sample (unif Mat); let x ← sample (M.draw real A); beside (M.hint x.1) (D A x.2) M.first

/-! ## The reduction -/
/-- Discrete Gaussian values of widths `σ` around `u`. -/
def around (σ u : Place → ℝ) : PMF Pair := do
  pure (← each _ fun i => gauss (σ (.inl i)) (u (.inl i)), ← each _ fun i => gauss (σ (.inr i)) (u (.inr i)))
/-- The fraction of each coefficient of a real vector. -/
def fracPart (e : Vec 5 ℝ × Vec 6 ℝ) : Vec 5 ℝ × Vec 6 ℝ := (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i))
/-- The copy of the secret that the reduction keeps: a real vector with an entry for each place. -/
abbrev Copy := EuclideanSpace ℝ Place
/-- The start. The secret is `s + ν + j`, where `s` is the stock secret of the sample. Let `f` be the fraction of a continuous
Gaussian `e` of widths `a`. The reduction draws `ν` so that `s + ν` is, up to the factor `splitting`, a discrete Gaussian of widths `a` around `-f`. -/
def Machine.rest (e : Vec 5 ℝ × Vec 6 ℝ) : PMF Pair := restAt M.a1 M.a2 (-fracPart e)
/-- It draws `j` around `f` at widths `√(π² - a²)`. -/
def Machine.wide (e : Vec 5 ℝ × Vec 6 ℝ) : PMF Pair :=
  around (fun i => √(perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2)) (Sum.elim (fracPart e).1 (fracPart e).2)
/-- It keeps the copy `(j - f)/a²`, which is distributed as `b` times the secret plus noise of covariance `b`, for `b = first`. -/
def Machine.copy (j : Pair) (e : Vec 5 ℝ × Vec 6 ℝ) : Copy :=
  WithLp.toLp 2 fun i => (Sum.elim j.1 j.2 i - Sum.elim (fracPart e).1 (fracPart e).2 i) / perBlock M.a1 M.a2 i ^ 2
/-- The measure holds the copy on the runs that draw `x = (ν, j)`, and its mass is the chance of `x`. -/
def Machine.opened (x : Pair × Pair) : Measure Copy :=
  (((normal 5 M.a1).prod (normal 6 M.a2)).withDensity fun e => M.rest e x.1 * M.wide e x.2).map (M.copy x.2)
/-- The distribution of `x`. -/
def Machine.opening : PMF (Pair × Pair) :=
  if h : HasSum (fun x => M.opened x Set.univ) 1 then @id (PMF _) ⟨_, h⟩ else PMF.pure 0
/-- The product of a matrix with a copy. -/
def onCopy (C : Precision) (V : Copy) : Copy := WithLp.toLp 2 (C *ᵥ V)
/-- The rounding of a real vector at width `2 √k`. -/
def Ask.round (x : Ask) (u : Copy) : PMF Pair := around (fun _ => 2 * √x.k) u
/-- The point `C b⁻¹ V + n`, for a copy `V` and a noise `n`. -/
def Ask.point (x : Ask) (b : Precision) (p : Copy × Copy) : Copy := onCopy (times₂ x.c * b⁻¹) p.1 + p.2
/-- A hint. Given the copy `V`, the reduction draws `u` around `C b⁻¹ V` with covariance `v - C b⁻¹ Cᵀ`, which is then distributed
as `c s` plus noise of variance `v`, rounds it to the hint `z`, and takes its part out of the copy. The measure
holds the new copy on the runs that give `z`, from the copy `μ`, and its mass is the chance of `z`. -/
def Machine.after (x : Ask) (b : Precision) (μ : Measure Copy) (z : Pair) : Measure Copy :=
  let C := times₂ x.c; let v := M.noise x
  ((μ.prod (multivariateGaussian 0 (diagonal v - C * b⁻¹ * Cᵀ))).withDensity fun p => x.round (x.point b p) z).map
    fun p => p.1 - onCopy (Cᵀ * diagonal v⁻¹) (x.point b p)
/-- The distribution of the hint. -/
def Machine.reply (x : Ask) (b : Precision) (μ : Measure Copy) : PMF Pair :=
  if h : HasSum (fun z => M.after x b μ z Set.univ) 1 then @id (PMF _) ⟨_, h⟩ else PMF.pure 0
/-- The reduction's answer to a call for a hint. Its state is the precision left and the distribution of the copy given all
that it has shown, which it updates with each hint. -/
def Machine.answer (x : Ask) (s : Precision × Measure Copy) : PMF (Option Pair × (Precision × Measure Copy)) :=
  if M.Takes x s.1 then
    (fun z => (some z, M.less x s.1, (M.after x s.1 s.2 z Set.univ)⁻¹ • M.after x s.1 s.2 z)) <$> M.reply x s.1 s.2
  else pure (none, s)
/-- **The reduction.** It draws `x`, shows the player the sample plus the image of `x.1 + x.2`, and serves each call for a
hint by `answer`. It forwards calls of `H` and runs the player once. An implementation keeps one sample of the copy in place
of its distribution: drawn with `x` and moved by each hint as in `after`, it gives the run the same distribution. -/
def Machine.toMlwe (D : Hinted Prop) : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let x ← sample M.opening
  beside M.answer (D a.2 (b + image a.2 (x.1 + x.2))) (M.first, (M.opened x Set.univ)⁻¹ • M.opened x)

/-! ## The claim -/
/-- Nonces are wider than 2, and the widths left are at least 2, with squares at least 4 under those of the secret's widths. The factor `splitting` is small
only from about 6 on. -/
def Machine.Fits : Prop := (∀ T, 2 < (M.row T).σ1 ∧ 2 < (M.row T).σ2) ∧ 2 ≤ M.a1 ∧ 2 ≤ M.a2 ∧ 0 < M.π1 ∧ 0 < M.π2 ∧
  4 ≤ M.π1 ^ 2 - M.a1 ^ 2 ∧ 4 ≤ M.π2 ^ 2 - M.a2 ^ 2
/-- The factor for rounding `v` hints. -/
def rounding (v : ℕ) : ℝ := Real.exp ((v + 1) / 2 ^ 100)
/-- The factor for splitting a stock secret off a Gaussian of widths `a₁`, `a₂`. -/
def splitting (a1 a2 : ℝ) : ℝ := Real.exp (1280 * slack a1 + 1536 * slack a2)
/-- **The bridge.** For a player with at most `v` calls for hints, the real case is the ideal one up to ML-DSA-65's MLWE. -/
def Bridge : Prop := ∀ M : Machine, M.Fits → ∀ (D : Hinted Prop) (v : ℕ), (∀ A t, Law.Calls Sum.isRight (D A t) v) →
  M.chance True D ≤ rounding v * splitting M.a1 M.a2 * (World.rom.mlwe65 (M.toMlwe D) + rounding v * M.chance False D)
end Flurry
