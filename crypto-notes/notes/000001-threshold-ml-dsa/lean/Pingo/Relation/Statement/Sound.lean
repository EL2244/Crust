import Pingo.Relation.Statement.Equations

/-! # Pingo: soundness of the relation, and the scores that a cheater can prove (Lemmas 2 (a) and 8 (a))

The premise is that the 37 equations hold modulo the prime `2^255 - 19` (`HoldsMod`), which the check on shares is to show
(`Folds` in `Statement.Joins`). The lengths of the masked values bound all
entries, whatever the seeds are, so no equation can wrap modulo the prime and all hold over the integers (`NoWrap`). Then the
direction is short, the shell bits name one shell that the rank allows, the pad is fixed by `κ` and `c`, and the score agrees
with the sent score and its mask modulo `2¹³` (`Integers`). In real numbers, the score lies within `μ₀` of
`-B²/2 - ϱ' ⟨k/ϖ, O a/2¹³⟩` for a radius `ϱ'` between 0 and the end of the shell (`Reals`). `Sound` joins these steps. So the values
`(κ, a, u)` that a cheater fixed before the toss, with the challenge, matrix and shift, confine its score to a finite set
`allowed`, which lies between the extreme scores `m⁻` and `m⁺` (`Confined`, `Bracket`, `Extremes`, `Cheaters`).

**What stays free.** The relation confines a score and does not fix it. The element `κ` is any one with `‖κ c‖ ≤ B̃` and has no tie
to the key, the direction may be short or zero, the named shell may lie below the highest one, and the radius may take any value
from 0 to the end of the named shell. No equation reads a nonce, a share or a response.

**Premises.** The row has the derived numbers half, `Θ` and extra of its formulas, and `B = B̃/ϖ ≤ 0.17` (`Tuned`). The public
values lie in their ranges (`Public.Ranged`). Two premises enter the real claims only. The numbers `q_l` have
`⌈2¹² q_l⌉ = H_l` (`Ceilings`, which holds at the true ends of the shells by `Quantiles` in `Statement.Joins`). The matrix `2⁻²⁴ Õ` lies within `3 · 10⁻⁵` of an
orthogonal map `O` in operator norm (`Near`). The file `proofs/pingo-fixed.md` takes this from the lemma on computed rotations (Lemma R of `proofs/glaze.md`), for a rotation that is
not void and off the exception of that lemma, with the distance `257 · 2⁻²⁵ + 2^(-16.2) + 2^(-17.1)` (`Figures`). `Scores.Rotations`
states that lemma, and `Scores.Printed` claims it for the printed program. `Rounded` covers the first term only, and no claim here speaks of a
Haar rotation.

**Departures.** Each premise is weaker than that of `proofs/pingo.md`: up to 19 signers in place of 17, with any `f`; any challenge with
coefficients in `{-1, 0, 1}`; and entries of `Õ` up to `2²⁵`. In the cosine `ω`, the first unit vector stands for `k` or `a` if it is zero,
before the rotation. The set `allowed` with its least and largest member is not in that file.

**Left out.** These claims hold no game and no chance. That honest entries meet the relation, Lemma 2 (b), is `Squares.Complete`.
The extreme scores are wide in the worst case: at `|ω| = 1` in the top shell they reach about ±585 for one cheater at 5 of 5 on a ramp
key and about ±1,000 on the widest row, and the sums over eight cheaters at 17 of 25 cover most residues modulo `2¹³`. Their use rests on their distribution, Lemma 8 (b), in
`Scores.Statement.Cheaters`. An `Early` is any pair of values, and that a cheater is bound to it before the toss, Lemma 5 (c), is
a matter of the game, which no claim of this folder states. That the least and largest allowed scores may stand for `m⁻` and `m⁺` in
the draws of `proofs/pingo.md` is not claimed here either, apart from the order in `Extremes`. -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores
open scoped RealInnerProductSpace

/-- `B = B̃/ϖ`, the deviation that the relation reads. -/
def dev (r : Row) : ℝ := r.Bt / varpi

/-- `μ₀ = δ + 0.0236 B + 10⁻⁵`. -/
def mu (r : Row) : ℝ := delta + 0.0236 * dev r + 1 / 10 ^ 5

/-- What soundness asks of a row. -/
structure Tuned (r : Row) : Prop where
  signers : r.T ≤ 19
  deviation : dev r ≤ 0.17
  half : (r.half : ℤ) = round (2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta))
  theta : (r.theta : ℤ) = ⌊2 ^ 63 / delta * (delta + 0.0226 * dev r + 1 / 10 ^ 5)⌋
  extra : 44 ≤ r.extra ∧ IsLeast {e | 2574 ^ 2 * r.sets < 10 ^ 4 * 4 ^ e} (r.extra - 44)

/-- The ranges of the public values. -/
structure Public.Ranged (P : Public) : Prop where
  c : ∀ k, |P.c k| ≤ 1
  matrix : ∀ i t, |P.matrix i t| ≤ 2 ^ 25
  shift : 0 ≤ P.shift ∧ P.shift < 2 ^ 32

/-- The equations hold modulo the prime of the check. -/
def HoldsMod (r : Row) (P : Public) (s : Shared ℤ) : Prop := Holds r P (s.map (Int.cast : ℤ → ZMod prime))

/-- The pad that `κ` and `c` fix, `⌊√(B̃² - ‖κ c‖²)⌋`. -/
def padOf (r : Row) (c : Fin 256 → ℤ) (κ : Fin 128 → ℤ) : ℤ := Int.sqrt (r.Bt ^ 2 - ∑ k, spin c (whole κ) k ^ 2)

/-- The vector `k` as a function of `κ` and `c`. -/
def keyOf (r : Row) (c : Fin 256 → ℤ) (κ : Fin 128 → ℤ) : Fin 257 → ℤ :=
  Fin.snoc (α := fun _ => ℤ) (spin c (whole κ)) (padOf r c κ)

/-- The shell bits name shell `l`, and no other. -/
def Names (s : Shared ℤ) (l : Fin 16) : Prop := ∀ l', s.e l' = if l' = l then 1 else 0

/-- What the equations say over the integers, for the shell `l`. -/
structure Facts (r : Row) (P : Public) (s : Shared ℤ) (l : Fin 16) : Prop where
  norm : ∑ t, s.a t ^ 2 ≤ (2 ^ 13 + 8) ^ 2
  names : Names s l
  rank : s.rank P = rank (s.leaf .u) P.shift ∧ rank (s.leaf .u) P.shift < start l
  radius : 0 ≤ s.later .radius ∧ s.later .radius ≤ ends l
  room : ∑ k, s.kc P k ^ 2 ≤ r.Bt ^ 2
  key : s.key P = keyOf r P.c s.kappa ∧ ∑ i, s.key P i ^ 2 ≤ r.Bt ^ 2
  bits : ∀ j, s.beta j = s.sums j % 2
  score : ((s.score P : ℤ) : Score) = P.sent + (∑ j : Fin 13, 2 ^ j.val * (s.sums j % 2) : ℤ)
  gap : s.later .gap ^ 2 ≤ r.theta ^ 2 - s.later .z

/-- An integer vector as a real one. -/
def real {n : ℕ} (v : Fin n → ℤ) : Glaze.Vec n := WithLp.toLp 2 fun i => (v i : ℝ)

/-- `2⁻²⁴ Õ` lies within `ε` of `O` in operator norm. -/
def Near (ε : ℝ) (M : Fin 257 → Fin 257 → ℤ) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) : Prop :=
  ∀ v : Glaze.Vec 257, ‖(WithLp.toLp 2 fun i => ∑ t, (M i t : ℝ) / 2 ^ 24 * v t) - O v‖ ≤ ε * ‖v‖

/-- The distance that the margin of `μ₀` covers. -/
def near : ℝ := 3 / 10 ^ 5

/-- The integers `H_l` are the numbers `2¹² q_l`, rounded up. -/
def Ceilings (q : ℕ → ℝ) : Prop := ∀ l < 16, ⌈2 ^ 12 * q l⌉ = ends l

/-- The score `n` lies within `μ₀` of `-B²/2 - ϱ' ⟨k/ϖ, O a/2¹³⟩`, for some `ϱ'` in `[0, q]`. -/
def Close (r : Row) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (k a : Fin 257 → ℤ) (q : ℝ) (n : ℤ) : Prop :=
  ∃ ϱ ∈ Set.Icc 0 q, |n * delta - (-dev r ^ 2 / 2 - ϱ * ⟪varpi⁻¹ • real k, O ((2 ^ 13 : ℝ)⁻¹ • real a)⟫)| ≤ mu r

/-- The bound on `z` that its length gives, up to 19 signers. -/
def rest : ℤ := 2 ^ 96

/-! ## The scores that a cheater can prove -/

/-- The values `(κ, a, u)` that a signer fixes before the toss. -/
@[ext] structure Early where
  kappa : Fin 128 → ℤ
  leaf : Leaf → ℤ

/-- The early part of the shared values. -/
def Shared.early (s : Shared ℤ) : Early := ⟨s.kappa, s.leaf⟩

/-- The direction `a`. -/
def Early.a (x : Early) (t : Fin 257) : ℤ := x.leaf (.dir t)

section Scores
variable (r : Row) (c : Fin 256 → ℤ) (M : Fin 257 → Fin 257 → ℤ) (σ : ℤ)

/-- The integer scores that the equations allow, with `z` in its range, over all later entries, bit sums and sent scores. If
the early values are missing, no score is allowed. -/
def allowed (x : Option Early) : Set ℤ :=
  {n | ∃ (s : Shared ℤ) (o : Score), x = some s.early ∧ Holds r ⟨c, M, σ, o⟩ s ∧ |s.later .z| ≤ rest ∧
    s.score ⟨c, M, σ, o⟩ = n}

open Classical in
/-- The least allowed score, or `+∞` if there is none. -/
def least (x : Option Early) : WithTop ℤ := if (allowed r c M σ x).Nonempty then (sInf (allowed r c M σ x) : ℤ) else ⊤

open Classical in
/-- The largest allowed score, or `-∞` if there is none. -/
def largest (x : Option Early) : WithBot ℤ := if (allowed r c M σ x).Nonempty then (sSup (allowed r c M σ x) : ℤ) else ⊥
end Scores

/-- `m⁺` of one cheater, from its numbers `ν`, `q` and `ω`. -/
def upper (B μ ν q ω : ℝ) : ℤ := ⌊(-B ^ 2 / 2 + μ + ν * B * q * max ω 0) / delta⌋

/-- `m⁻` of one cheater. -/
def lower (B μ ν q ω : ℝ) : ℤ := -⌊(B ^ 2 / 2 + μ + ν * B * q * max (-ω) 0) / delta⌋

open Classical in
/-- The unit vector along `v`, or the first unit vector if `v` is zero. -/
def unit (v : Glaze.Vec 257) : Glaze.Vec 257 := if v = 0 then EuclideanSpace.single 0 1 else ‖v‖⁻¹ • v

section Extremes
variable (r : Row) (q : ℕ → ℝ) (c : Fin 256 → ℤ) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (σ : ℤ)

/-- `ν = ‖k‖ ‖a‖ / (2¹³ B̃)`. -/
def Early.nu (x : Early) : ℝ := ‖real (keyOf r c x.kappa)‖ * ‖real x.a‖ / (2 ^ 13 * r.Bt)

/-- `ω`, the negative of the cosine between `k` and `O a`. -/
def Early.omega (x : Early) : ℝ := -⟪unit (real (keyOf r c x.kappa)), O (unit (real x.a))⟫

/-- The highest shell that the rank allows. -/
def Early.top (x : Early) : ℕ := shell (rank (x.leaf .u) σ)

/-- The direction meets the bound of (R1), and `‖κ c‖ ≤ B̃`. -/
def Early.Proper (x : Early) : Prop :=
  ∑ t, x.a t ^ 2 ≤ (2 ^ 13 + 8) ^ 2 ∧ ∑ k, spin c (whole x.kappa) k ^ 2 ≤ r.Bt ^ 2

open Classical in
/-- The extreme score `m⁺` of a cheater. It is `-∞` if its early values are missing or not proper. -/
def plus : Option Early → WithBot ℤ
  | none => ⊥
  | some x => if x.Proper r c then upper (dev r) (mu r) (x.nu r c) (q (x.top σ)) (x.omega r c O) else ⊥

open Classical in
/-- The extreme score `m⁻` of a cheater. It is `+∞` if its early values are missing or not proper. -/
def minus : Option Early → WithTop ℤ
  | none => ⊤
  | some x => if x.Proper r c then lower (dev r) (mu r) (x.nu r c) (q (x.top σ)) (x.omega r c O) else ⊤
end Extremes

/-! ## Claims -/

/-- **The rows are tuned.** A row whose derived numbers are the values of their formulas, and whose sizes lie in the ranges of
`proofs/pingo.md`, meets the premise of soundness. -/
def RowsTuned : Prop := ∀ r : Row, r.Values → r.Sizes → Tuned r

/-- **Each of the sixteen rows is tuned.** -/
def AllTuned : Prop := ∀ r ∈ rows, Tuned r

/-- **Rounding the matrix.** If each entry of `Õ` lies within `η` of `2²⁴` times the entry of a real matrix that lies within `ε` of `O` in
operator norm, then `2⁻²⁴ Õ` lies within `257 η/2²⁴ + ε` of `O`. Rounding to nearest has `η = 1/2`. -/
def Rounded : Prop := ∀ (η ε : ℝ) (M : Fin 257 → Fin 257 → ℤ) (A : Fin 257 → Fin 257 → ℝ)
  (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257), (∀ i t, |M i t - 2 ^ 24 * A i t| ≤ η) →
  (∀ v : Glaze.Vec 257, ‖(WithLp.toLp 2 fun i => ∑ t, A i t * v t) - O v‖ ≤ ε * ‖v‖) → Near (257 * η / 2 ^ 24 + ε) M O

/-- **The figures.** The number `span` is at most `2⁶³` up to 19 signers, and with `2³²` for the centre it is under `2^60.8` up to 17. So
by `Bounded` an entry of size `m` lies within `2^(m+63)` of its centre, and is under `2^(m + 60.8)` in size up to 17 signers.
The distance of the matrix in `proofs/pingo-fixed.md` is at most `3 · 10⁻⁵`, and a matrix within 1 of an orthogonal map has its entries in range. -/
def Figures : Prop :=
  (∀ r, Tuned r → span r ≤ 2 ^ 63 ∧ r.sets ≤ 2 ^ 16 ∧ (r.T ≤ 17 → (span r : ℝ) + 2 ^ 32 < 2 ^ (60.8 : ℝ))) ∧
  (257 / 2 ^ 25 + 2 ^ (-16.2 : ℝ) + 2 ^ (-17.1 : ℝ) : ℝ) ≤ near ∧
  ∀ M O, Near 1 M O → ∀ i t, |M i t| ≤ 2 ^ 25

/-- **No equation wraps.** If all shared values lie within `2^(m+63)` of their centres, the two sides of each equation sum in
size to less than the prime. So the equations hold modulo the prime exactly if they hold over the integers. -/
def NoWrap : Prop := ∀ (r : Row) (P : Public) (s : Shared ℤ), Tuned r → P.Ranged → s.Within (2 ^ 63) (2 ^ 16) →
  (∀ ρ, |left r P s ρ| + |right r P s ρ| < prime) ∧ (HoldsMod r P s ↔ Holds r P s)

/-- **What the equations say over the integers**, for all constants and public values. -/
def Integers : Prop := ∀ (r : Row) (P : Public) (s : Shared ℤ), Holds r P s → ∃ l, Facts r P s l

/-- **What they say in real numbers.** -/
def Reals : Prop := ∀ (r : Row) (P : Public) (s : Shared ℤ) (l : Fin 16) (q : ℕ → ℝ)
  (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257), Tuned r → Ceilings q → Near near P.matrix O → Holds r P s →
  |s.later .z| ≤ rest → Names s l → Close r O (keyOf r P.c s.kappa) s.a (q l) (s.score P)

/-- **Lemma 2 (a).** Take any pieces and bits that seeds can give, and masked values that have their lengths. If the 37
equations hold modulo the prime for the integers behind the masked values, they hold over the integers. Then the facts
above hold for one shell `l`, the score is the sent score plus the mask `ρ_i` modulo `2¹³`, it is an allowed score for the early
values, and it lies within `μ₀` of its real form. -/
def Sound : Prop := ∀ (r : Row) (P : Public) (i : Fin r.T) (b : Fin 13 → Sets r.T r.f → Bool)
  (p : Shared (Sets r.T r.f → ℤ)) (v : Sent), Tuned r → P.Ranged → p.Pieces i b → v.Lengths r →
  HoldsMod r P (values i p v) →
  let s := values i p v
  Holds r P s ∧ ((s.score P : ℤ) : Score) = P.sent + mask i b ∧ s.score P ∈ allowed r P.c P.matrix P.shift (some s.early) ∧
  ∃ l, Facts r P s l ∧ ∀ q O, Ceilings q → Near near P.matrix O → Close r O (keyOf r P.c s.kappa) s.a (q l) (s.score P)

/-- **The allowed scores are finitely many**, so each lies between the least and the largest, and these two are allowed if any
score is. -/
def Confined : Prop := ∀ (r : Row) (c : Fin 256 → ℤ) (M : Fin 257 → Fin 257 → ℤ) (σ : ℤ) (x : Option Early),
  (allowed r c M σ x).Finite ∧ (∀ n ∈ allowed r c M σ x, least r c M σ x ≤ n ∧ n ≤ largest r c M σ x) ∧
  (∀ n : ℤ, least r c M σ x = n → n ∈ allowed r c M σ x) ∧ ∀ n : ℤ, largest r c M σ x = n → n ∈ allowed r c M σ x

/-- **The allowed scores in integers.** An allowed score `n` has proper early values, and `2⁶³ n + half + ϱ ψ` is at most `Θ + 2³²` in
size for an integer radius `ϱ` between 0 and the end of the highest shell, where `ψ = ⟨k, Õ a⟩` reads only `κ`, `c`, `Õ` and `a`. -/
def Bracket : Prop := ∀ (r : Row) (c : Fin 256 → ℤ) (M : Fin 257 → Fin 257 → ℤ) (σ : ℤ) (x : Early), Tuned r →
  ∀ n ∈ allowed r c M σ (some x), x.Proper r c ∧ ∃ ϱ : ℤ, 0 ≤ ϱ ∧ ϱ ≤ ends (x.top σ) ∧
    |2 ^ 63 * n + r.half + ϱ * ∑ i, keyOf r c x.kappa i * ∑ t, M i t * x.a t| ≤ (r.theta : ℤ) + 2 ^ 32

/-- **The allowed scores lie between the extreme scores**, and `0 ≤ ν ≤ 1 + 2⁻¹⁰` for proper early values. -/
def Extremes : Prop := ∀ (r : Row) (c : Fin 256 → ℤ),
  (∀ x : Early, x.Proper r c → 0 ≤ x.nu r c ∧ x.nu r c ≤ 1 + 1 / 2 ^ 10) ∧
  ∀ (q : ℕ → ℝ) (M : Fin 257 → Fin 257 → ℤ) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (σ : ℤ) (x : Option Early),
    Tuned r → Ceilings q → Near near M O → minus r q c O σ x ≤ least r c M σ x ∧ largest r c M σ x ≤ plus r q c O σ x

/-- **Lemma 8 (a).** If each cheater `j` has an allowed score for its early values, matrix and shift, then the scores sum to a
value between the sum of the least and the sum of the largest allowed scores, and so to a value in `[m⁻, m⁺]`. -/
def Cheaters : Prop := ∀ (J : Type) (C : Finset J) (r : Row) (c : Fin 256 → ℤ) (M : J → Fin 257 → Fin 257 → ℤ) (σ : J → ℤ)
  (x : J → Option Early) (n : J → ℤ), (∀ j ∈ C, n j ∈ allowed r c (M j) (σ j) (x j)) →
  (∑ j ∈ C, least r c (M j) (σ j) (x j) ≤ (∑ j ∈ C, n j : ℤ) ∧ (∑ j ∈ C, n j : ℤ) ≤ ∑ j ∈ C, largest r c (M j) (σ j) (x j)) ∧
  ∀ (q : ℕ → ℝ) (O : J → Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257), Tuned r → Ceilings q → (∀ j ∈ C, Near near (M j) (O j)) →
    ∑ j ∈ C, minus r q c (O j) (σ j) (x j) ≤ (∑ j ∈ C, n j : ℤ) ∧ (∑ j ∈ C, n j : ℤ) ≤ ∑ j ∈ C, plus r q c (O j) (σ j) (x j)

end Pingo.Relation
