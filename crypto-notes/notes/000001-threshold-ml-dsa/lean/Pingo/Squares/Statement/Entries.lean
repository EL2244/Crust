import Pingo.Squares.Statement.Scan
import Pingo.Relation.Statement.Sound
import Pingo.Scores.Statement.Rounding
import Glaze.Statement.KeyCheck

/-! # Pingo: the entries of an honest proof (lemma B)

In step 8 a signer forms the 311 entries of its proof by the program `Entries`. The program makes one test on secrets: the
direction `a` has its length, and the gap between the sent and the proved score is at most `Θ`. If the test passes, the entries
meet all 37 equations (`Meets`) and the bounds of the table of entries (`Sizes`), which the masks need. The test fails with
chance at most `2⁻¹⁵⁹` over the 257 coins that round `a`, whatever all other values are (`Complete`): the rounding errors are
short along two directions that do not read these coins (`Tail`). `CompleteExact` is the same bound for a signer whose
direction, radius, latent and score are exact draws.

**Model.** `Entries`, line 4 of `Direction`, line 1 of `Latent` and line 3 of `Score` are written on integers as `proofs/pingo-fixed.md` prints
them, where `/` and `%` round down. A coin is a uniform word of 32 bits. All other values are fixed before these coins. A signer
reads the coins in step 3, before the toss and the challenge, and the games draw them last, which the salt of the leaf allows.

**Premises.** The row has `B ≤ 0.17` and the constants of its formulas (`Tuned`), and the numbers `q_l` have
`⌈2¹² q_l⌉ = H_l` (`Ceilings`, which `Scores.Ends` claims for the ends of the shells). `‖κ c‖ ≤ B̃`, which that file takes from the key check for an admissible challenge. The matrix
`2⁻²⁴ Õ` lies within `2.1 · 10⁻⁵` of an orthogonal map, which that file takes from the lemma on computed rotations for a rotation
that is not void, with the distance `2^(-16.2) + 257 · 2⁻²⁵` (`Rounds`). `Precise` lists what the lemma asks of the programs
for the direction, the radius, the latent and the score. That the printed programs have these precisions is stated with
the programs (`Accurate`).

**Departures.** The test in line 2 of `Score`, which draws the dither again at its ends, is not needed, so the first two words
are any values in their ranges. The third word is any integer, so no claim of this folder reads the constants `UP`, which `Scores.ScorePrice` reads. The bounds
`2⁻⁶⁰` may be met with equality. The row of the table for `κ` belongs to the key
check (`Room`). That no other step refuses on a secret, apart from the test of length on masked values and the engine's tests, is read off the steps of
the protocol and is not a claim here. The specification also tests each equation, which changes nothing by `Meets`. In
`CompleteExact` the direction is cut to 80 bits and rounded by words of 32 bits, and the radius is at least 8, as in the exact
draws of the game. The time of `Entries` outside the three programs for squares is not stated. -/
noncomputable section
namespace Pingo.Squares
open Finset Common Coin Relation
open scoped RealInnerProductSpace

/-! ## The program -/

/-- The secrets that `Entries` reads: `κ`, the leaf `(a, u)`, the radius at 112 bits, the score `n` and the bit sums. -/
structure Secrets where
  kappa : Fin 128 → ℤ
  a : Fin 257 → ℤ
  u : ℤ
  rho : ℤ
  n : ℤ
  sums : Fin 13 → ℤ

namespace Secrets
variable (x : Secrets) (r : Row) (P : Public)

/-- The rank. -/
def rank : ℤ := Scores.rank x.u P.shift
/-- The shell `l`, by line 1 of `Latent`. -/
def shell : ℕ := Scores.shell (x.rank P)
/-- The radius, rounded to 12 bits. -/
def radius : ℤ := (x.rho + 2 ^ 99) / 2 ^ 100
/-- `κ c`. -/
def kc : Fin 256 → ℤ := spin P.c (whole x.kappa)
/-- `N = B̃² - ‖κ c‖²`. -/
def room : ℤ := r.Bt ^ 2 - ∑ k, x.kc P k ^ 2
/-- The pad. -/
def pad : ℤ := isqrt (x.room r P)
/-- `k = (κ c, pad)`. -/
def key : Fin 257 → ℤ := Fin.snoc (α := fun _ => ℤ) (x.kc P) (x.pad r P)
/-- `ψ = ⟨k, Õ a⟩`. -/
def product : ℤ := ∑ i, x.key r P i * ∑ t, P.matrix i t * x.a t
/-- The gap `η`, by (R8). -/
def gap : ℤ := 2 ^ 63 * x.n + r.half + x.radius * x.product r P
/-- `x₁ = 8200² - ‖a‖²`. -/
def slack : ℤ := 8200 ^ 2 - ∑ t, x.a t ^ 2
/-- The mask `ρ` of the score, from the parities of the bit sums. -/
def mask : ℤ := ∑ l : Fin 13, 2 ^ l.val * (x.sums l % 2)

/-- The test of line 4. -/
def Passes : Prop := 0 ≤ x.slack ∧ x.slack < 2 ^ 18 ∧ |x.gap r P| ≤ r.theta

/-- The later entries, by lines 1, 2, 3 and 5. -/
def later : Later → ℤ
  | .wrap => (x.u + P.shift) / 2 ^ 32
  | .shell l => if x.shell P = l + 1 then 1 else 0
  | .radius => x.radius
  | .pad => x.pad r P
  | .product => x.product r P
  | .gap => x.gap r P
  | .half l => x.sums l / 2
  | .carry => (P.sent.val + x.mask - x.n) / 2 ^ 13
  | .root1 j => scan (4 * x.slack + 1) 20 32 j
  | .root3 j => four (4 * x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) + 1) j
  | .root4 j => scan (4 * x.radius * (Scores.ends (x.shell P) - x.radius) + 1) 34 34 j
  | .root5 j => scan (4 * (x.room r P - x.pad r P ^ 2) + 1) 24 43 j
  | .root6 j => scan (4 * (2 * x.pad r P - x.room r P + x.pad r P ^ 2) + 1) 24 43 j
  | .y1 => (rest (r.theta ^ 2 - x.gap r P ^ 2)).1
  | .y2 => (rest (r.theta ^ 2 - x.gap r P ^ 2)).2.1
  | .z => (rest (r.theta ^ 2 - x.gap r P ^ 2)).2.2

/-- The entries of the leaf. -/
def leaf : Leaf → ℤ
  | .dir t => x.a t
  | .u => x.u

/-- All shared values of the proof. -/
def filled : Shared ℤ := ⟨x.kappa, x.leaf, x.later r P, x.sums⟩

open Classical in
/-- `Entries`: the shared values, or nothing if the test fails. -/
def entries : Option (Shared ℤ) := if x.Passes r P then some (x.filled r P) else none

/-- What holds for an honest signer under all coins: the pad has room, `u` and the shift are words of 32 bits, the rounded
radius lies in the range of its shell, and the sent score is `n` less the mask. -/
structure Honest : Prop where
  room : ∑ k, x.kc P k ^ 2 ≤ r.Bt ^ 2
  u : 0 ≤ x.u ∧ x.u < 2 ^ 32
  shift : 0 ≤ P.shift ∧ P.shift < 2 ^ 32
  radius : least (x.shell P) ≤ x.radius ∧ x.radius ≤ Scores.ends (x.shell P)
  sent : P.sent = shown x.n x.mask
end Secrets

/-! ## The table of entries -/

/-- `D`, an entry less its centre. The centre of a half is the half of `known l`, the sum of all bits but one. -/
def distance (known : Fin 13 → ℤ) (s : Shared ℤ) : Entry → ℤ
  | .inr (.half l) => s.later (.half l) - known l / 2
  | e => s.entry e - e.centre

/-- `D²/4^m`. -/
def share (known : Fin 13 → ℤ) (s : Shared ℤ) (e : Entry) : ℝ := (distance known s e : ℝ) ^ 2 / 4 ^ e.size

/-- Each bit sum is `known l` plus one further bit. -/
def Known (known sums : Fin 13 → ℤ) : Prop := ∀ l, sums l = known l ∨ sums l = known l + 1

/-- The bounds of the table: on each `|D|`, on the sum of `D²/4^m` over each class, and on the sum over all entries. -/
structure Table (known : Fin 13 → ℤ) (s : Shared ℤ) : Prop where
  each : ∀ e, |distance known s e| ≤ 2 ^ (e.size + 4)
  others : ∀ e, (∀ t, e ≠ .inl (.dir t)) → |distance known s e| < 2 ^ (e.size + 2)
  dir : ∑ t, share known s (.inl (.dir t)) ≤ 256.51
  u : share known s (.inl .u) ≤ 1
  wrap : share known s (.inr .wrap) ≤ 1
  shell : ∑ l, share known s (.inr (.shell l)) ≤ 1
  radius : share known s (.inr .radius) ≤ 1.01
  pad : share known s (.inr .pad) ≤ 1
  product : share known s (.inr .product) ≤ 0.97
  gap : share known s (.inr .gap) + share known s (.inr .y1) ≤ 5.88
  half : ∑ l, share known s (.inr (.half l)) ≤ 13
  carry : share known s (.inr .carry) ≤ 1
  root1 : ∑ j, share known s (.inr (.root1 j)) ≤ 4
  root3 : share known s (.inr (.root3 0)) ≤ 3 ∧ ∑ j : Fin 3, share known s (.inr (.root3 j.succ)) ≤ 3.47
  root4 : ∑ j, share known s (.inr (.root4 j)) ≤ 4.41
  root56 : ∑ j, share known s (.inr (.root5 j)) + ∑ j, share known s (.inr (.root6 j)) ≤ 1.97
  y2 : share known s (.inr .y2) ≤ 2.43
  z : share known s (.inr .z) ≤ 2.43
  total : ∑ e, share known s e < 305

/-- The distance of `2⁻²⁴ Õ` from the exact rotation that the tolerance covers. -/
def close : ℝ := 21 / 10 ^ 6

/-! ## The draws -/

/-- Line 4 of `Direction`: the direction at 80 bits, times `2¹³` and rounded by one word of 32 bits for each coefficient. -/
def rounded (hat : Fin 257 → ℤ) (w : Fin 257 → Fin (2 ^ 32)) (t : Fin 257) : ℤ := (hat t / 2 ^ 35 + (w t).val) / 2 ^ 32

/-- The distribution of `a`. -/
def direction (hat : Fin 257 → ℤ) : PMF (Fin 257 → ℤ) := rounded hat <$> unif (Fin 257 → Fin (2 ^ 32))

/-- `Horner(c, x, F)`. -/
def horner (c : List ℤ) (x : ℤ) (F : ℕ) : ℤ := c.foldr (fun a e => a + e * x / 2 ^ F) 0

/-- The constants `UP₀, …, UP₈`. -/
def ups : List ℤ :=
  0 :: List.ofFn fun k : Fin 8 => ⌊2 ^ 80 * delta ^ (k.val + 1) / ((k.val + 1).factorial * (Real.exp delta - 1))⌋

/-- Line 3 of `Score`: the score from `X` at 80 bits and the three words. -/
def scored (X u₁ u₂ u₃ : ℤ) : ℤ :=
  let Y := X + u₁ + u₂ - 2 ^ 70 - round (2 ^ 80 * Scores.offset)
  Y / 2 ^ 80 + if u₃ < horner ups (Y % 2 ^ 80) 80 then 1 else 0

/-- The values of an attempt that do not read the coins of the rounding: `κ`, the direction at 80 bits, `u`, the radius at 112
bits, the computed latent as a real vector, `X` at 80 bits, the three words of the score, and the bit sums. -/
structure Draws where
  kappa : Fin 128 → ℤ
  hat : Fin 257 → ℤ
  u : ℤ
  rho : ℤ
  g : Glaze.Vec 257
  X : ℤ
  u₁ : ℤ
  u₂ : ℤ
  u₃ : ℤ
  sums : Fin 13 → ℤ

namespace Draws
variable (d : Draws) (r : Row) (P : Public)

/-- The secrets, once the direction is rounded to `a`. -/
def secrets (a : Fin 257 → ℤ) : Secrets := ⟨d.kappa, a, d.u, d.rho, scored d.X d.u₁ d.u₂ d.u₃, d.sums⟩
/-- `â`. -/
def unit : Glaze.Vec 257 := (2 ^ 80 : ℝ)⁻¹ • real d.hat
/-- `ϱ`. -/
def length : ℝ := d.rho / 2 ^ 112
/-- The shell. -/
def shell : ℕ := Scores.shell (Scores.rank d.u P.shift)
/-- `κ c`. -/
def kc : Fin 256 → ℤ := spin P.c (whole d.kappa)
/-- `κ c`, padded to the length `B̃` with an exact root. -/
def padded : Glaze.Vec 257 :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun k => (d.kc P k : ℝ)) √(r.Bt ^ 2 - ∑ k, (d.kc P k : ℝ) ^ 2))
/-- The padded score `θ̂ = -⟨k, g⟩ - B²/2` at the computed latent, in nats. -/
def theta : ℝ := -⟪varpi⁻¹ • d.padded r P, d.g⟫ - dev r ^ 2 / 2

/-- What the lemma asks of the programs, for the exact rotation `O` and the ends `q` of the shells. -/
structure Precise (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (q : ℕ → ℝ) : Prop where
  unit : |‖d.unit‖ - 1| ≤ 2⁻¹ ^ 60 ∧ ∀ t, |d.unit t| ≤ 1
  latent : ‖d.g - d.length • O d.unit‖ ≤ 2⁻¹ ^ 60
  score : |d.X / 2 ^ 80 - d.theta r P / delta| ≤ 2⁻¹ ^ 60
  radius : max 8 (if d.shell P = 0 then 0 else q (d.shell P - 1)) - 2⁻¹ ^ 60 ≤ d.length ∧ d.length ≤ q (d.shell P) + 2⁻¹ ^ 60

/-- The other premises: the pad has room, the words lie in their ranges, and the sent score is `n` less the mask. -/
structure Ranged : Prop where
  room : ∑ k, d.kc P k ^ 2 ≤ r.Bt ^ 2
  u : 0 ≤ d.u ∧ d.u < 2 ^ 32
  shift : 0 ≤ P.shift ∧ P.shift < 2 ^ 32
  dither : (0 ≤ d.u₁ ∧ d.u₁ < 2 ^ 70) ∧ 0 ≤ d.u₂ ∧ d.u₂ < 2 ^ 70
  sent : P.sent = shown (scored d.X d.u₁ d.u₂ d.u₃) (∑ l : Fin 13, 2 ^ l.val * (d.sums l % 2) : ℤ)
end Draws

/-- The values of an attempt with exact draws: `κ`, the real unit vector `â`, `u`, the real radius `ϱ`, the score and the bit
sums. -/
structure Exact where
  kappa : Fin 128 → ℤ
  unit : Glaze.Vec 257
  u : ℤ
  length : ℝ
  n : ℤ
  sums : Fin 13 → ℤ

namespace Exact
variable (e : Exact) (r : Row) (P : Public)

/-- The direction, cut to 80 bits. -/
def hat (t : Fin 257) : ℤ := ⌊2 ^ 80 * e.unit t⌋
/-- The secrets, with the radius cut to 112 bits, once the direction is rounded to `a`. -/
def secrets (a : Fin 257 → ℤ) : Secrets := ⟨e.kappa, a, e.u, ⌊2 ^ 112 * e.length⌋, e.n, e.sums⟩
/-- The shell. -/
def shell : ℕ := Scores.shell (Scores.rank e.u P.shift)

/-- What holds for exact draws. The party `p` of the padded latent has `κ/ϖ`, `c` and `B = B̃/ϖ`, with `‖κ c‖ ≤ B`. The radius lies in
its shell and is at least 8, and the score lies within `1.001 δ` of the padded score at `g = ϱ O â`. -/
structure Drawn (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (q : ℕ → ℝ) {d : ℕ} (p : Glaze.Party d 256) : Prop where
  party : p.kappa = Glaze.times (fun k => (whole e.kappa k : ℤ) / varpi) ∧ p.chal = real P.c ∧ p.len = dev r
  room : ‖p.kc‖ ≤ p.len
  unit : ‖e.unit‖ = 1
  radius : max 8 (if e.shell P = 0 then 0 else q (e.shell P - 1)) ≤ e.length ∧ e.length ≤ q (e.shell P)
  score : |delta * e.n - p.padded (e.length • O e.unit)| ≤ 1.001 * delta
  u : 0 ≤ e.u ∧ e.u < 2 ^ 32
  shift : 0 ≤ P.shift ∧ P.shift < 2 ^ 32
  sent : P.sent = shown e.n (∑ l : Fin 13, 2 ^ l.val * (e.sums l % 2) : ℤ)
end Exact

/-- The five calls of the scan, each with its number and its counts `b` and `J`. -/
def Secrets.calls (x : Secrets) (r : Row) (P : Public) : List (ℤ × ℕ × ℕ) :=
  let n := 4 * x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) + 1
  [(4 * x.slack + 1, 20, 32), (n - evenRoot n ^ 2, 34, 98), (4 * x.radius * (Scores.ends (x.shell P) - x.radius) + 1, 34, 34),
    (4 * (x.room r P - x.pad r P ^ 2) + 1, 24, 43), (4 * (2 * x.pad r P - x.room r P + x.pad r P ^ 2) + 1, 24, 43)]

/-! ## Claims -/

/-- **The entries meet all equations once the test passes**, and the score that they prove is the signer's `n`. -/
def Meets : Prop := ∀ (r : Row) (P : Public) (x : Secrets), dev r ≤ 0.17 → x.Honest r P → x.Passes r P →
  Holds r P (x.filled r P) ∧ (x.filled r P).score P = x.n

/-- **The calls lie in their ranges.** Each number lies in `[0, 2^b)`, the form of the specification returns the same roots, and the
steps at the printed lengths sum to 442,947. -/
def Calls : Prop := ∀ (r : Row) (P : Public) (x : Secrets), dev r ≤ 0.17 → x.Honest r P → x.Passes r P →
  (∀ c ∈ x.calls r P, 0 ≤ c.1 ∧ c.1 < 2 ^ c.2.1 ∧ ∀ L : ℕ → ℕ, (∀ j, length c.2.1 j ≤ L j) →
    standing c.1 L c.2.2 = some (scan c.1 c.2.1 c.2.2)) ∧ ((x.calls r P).map fun c => steps c.2.1 c.2.2).sum = 442947

/-- **They meet the bounds of the table once the test passes**, and the score is under 1,520 in size. -/
def Sizes : Prop := ∀ (r : Row) (P : Public) (x : Secrets) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (known : Fin 13 → ℤ),
  Tuned r → Near close P.matrix O → x.Honest r P → (∀ t, |x.a t| ≤ 2 ^ 13) → Known known x.sums → x.Passes r P →
  Table known (x.filled r P) ∧ |x.n| < 1520

/-- **What holds for all coins.** Under the premises on the draws, the secrets are honest and each `|a_t|` is at most `2¹³`, for
each value of the coins. The distance of the matrix in `proofs/pingo-fixed.md` is at most `2.1 · 10⁻⁵`. -/
def Rounds : Prop := (∀ (r : Row) (P : Public) (d : Draws) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (q : ℕ → ℝ),
    Ceilings q → d.Precise r P O q → d.Ranged r P → ∀ w,
      (d.secrets (rounded d.hat w)).Honest r P ∧ ∀ t, |rounded d.hat w t| ≤ 2 ^ 13) ∧
  (2 ^ (-16.2 : ℝ) + 257 / 2 ^ 25 : ℝ) ≤ close

/-- **The rounding errors are short along a fixed direction.** For each direction at 80 bits and each vector `v`, the inner
product of `v` with `a - 2¹³ â` passes `(7.47 + √257 · 2⁻³²) ‖v‖` in size with chance at most `2⁻¹⁶⁰`. Each error is under
`1 + 2⁻³²` in size. -/
def Tail : Prop := ∀ hat : Fin 257 → ℤ,
  (∀ v : Glaze.Vec 257, (direction hat).toOuterMeasure
    {a | (7.47 + √257 / 2 ^ 32) * ‖v‖ < |⟪v, real a - (2 ^ 67 : ℝ)⁻¹ • real hat⟫|} ≤ 2⁻¹ ^ 160) ∧
  ∀ w t, |(rounded hat w t : ℝ) - hat t / 2 ^ 67| < 1 + 2⁻¹ ^ 32

/-- **Lemma B.** Except with chance `2⁻¹⁵⁹` over the coins that round `a`, the program returns entries, and these meet all
equations and the bounds of the table. -/
def Complete : Prop := ∀ (r : Row) (P : Public) (d : Draws) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (q : ℕ → ℝ)
  (known : Fin 13 → ℤ), Tuned r → Ceilings q → Near close P.matrix O → d.Precise r P O q → d.Ranged r P → Known known d.sums →
  (direction d.hat).toOuterMeasure
    {a | ¬∃ s, (d.secrets a).entries r P = some s ∧ Holds r P s ∧ Table known s} ≤ 2⁻¹ ^ 159

/-- **Lemma B for exact draws.** The secrets are honest for each value of the coins, and the same bound holds. -/
def CompleteExact : Prop := ∀ (r : Row) (P : Public) (e : Exact) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (q : ℕ → ℝ) (d : ℕ)
  (p : Glaze.Party d 256) (known : Fin 13 → ℤ), Tuned r → Ceilings q → Near close P.matrix O → e.Drawn r P O q p →
  Known known e.sums →
  (∀ w, (e.secrets (rounded e.hat w)).Honest r P ∧ ∀ t, |rounded e.hat w t| ≤ 2 ^ 13) ∧
  (direction e.hat).toOuterMeasure
    {a | ¬∃ s, (e.secrets a).entries r P = some s ∧ Holds r P s ∧ Table known s} ≤ 2⁻¹ ^ 159

end Pingo.Squares
