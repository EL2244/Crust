import Ml87.Pingo.Statement.Base.Relation
-- A copy of `Pingo.Relation.Statement.Sound`, cut to what is used here.
/-! # Pingo: soundness of the relation, and the scores that a cheater can prove (Lemmas 2 (a) and 8 (a) of proofs/pingo.md) -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores
open scoped RealInnerProductSpace

/-- What soundness asks of a row. -/
structure Tuned (r : Row) : Prop where
  signers : r.T ≤ 19
  deviation : dev r ≤ 0.17
  half : (r.half : ℤ) = round (2 ^ 62 * (r.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta))
  theta : (r.theta : ℤ) = ⌊2 ^ 63 / delta * (delta + 0.0226 * dev r + 1 / 10 ^ 5)⌋
  extra : 44 ≤ r.extra ∧ IsLeast {e | 2574 ^ 2 * r.sets < 10 ^ 4 * 4 ^ e} (r.extra - 44)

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

/-- The integers `H_l` are the numbers `2¹² q_l`, rounded up. -/
def Ceilings (q : ℕ → ℝ) : Prop := ∀ l < 16, ⌈2 ^ 12 * q l⌉ = ends l

/-- The score `n` lies within `μ₀` of `-B²/2 - ϱ' ⟨k/ϖ, O a/2¹³⟩`, for some `ϱ'` in `[0, q]`. -/
def Close (r : Row) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (k a : Fin 257 → ℤ) (q : ℝ) (n : ℤ) : Prop :=
  ∃ ϱ ∈ Set.Icc 0 q, |n * delta - (-dev r ^ 2 / 2 - ϱ * ⟪varpi⁻¹ • real k, O ((2 ^ 13 : ℝ)⁻¹ • real a)⟫)| ≤ mu r

/-- The direction `a`. -/
def Early.a (x : Early) (t : Fin 257) : ℤ := x.leaf (.dir t)

section Scores
variable (r : Row) (c : Fin 256 → ℤ) (M : Fin 257 → Fin 257 → ℤ) (σ : ℤ)

open Classical in
/-- The least allowed score, or `+∞` if there is none. -/
def least (x : Option Early) : WithTop ℤ := if (allowed r c M σ x).Nonempty then (sInf (allowed r c M σ x) : ℤ) else ⊤

open Classical in
/-- The largest allowed score, or `-∞` if there is none. -/
def largest (x : Option Early) : WithBot ℤ := if (allowed r c M σ x).Nonempty then (sSup (allowed r c M σ x) : ℤ) else ⊥
end Scores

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

/-- **What the equations say over the integers**, for all constants and public values. -/
def Integers : Prop := ∀ (r : Row) (P : Public) (s : Shared ℤ), Holds r P s → ∃ l, Facts r P s l

/-- **What they say in real numbers.** -/
def Reals : Prop := ∀ (r : Row) (P : Public) (s : Shared ℤ) (l : Fin 16) (q : ℕ → ℝ)
  (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257), Tuned r → Ceilings q → Near near P.matrix O → Holds r P s →
  |s.later .z| ≤ rest → Names s l → Close r O (keyOf r P.c s.kappa) s.a (q l) (s.score P)

/-- **The allowed scores are finitely many**, so each lies between the least and the largest, and these two are allowed if any
score is. -/
def Confined : Prop := ∀ (r : Row) (c : Fin 256 → ℤ) (M : Fin 257 → Fin 257 → ℤ) (σ : ℤ) (x : Option Early),
  (allowed r c M σ x).Finite ∧ (∀ n ∈ allowed r c M σ x, least r c M σ x ≤ n ∧ n ≤ largest r c M σ x) ∧
  (∀ n : ℤ, least r c M σ x = n → n ∈ allowed r c M σ x) ∧ ∀ n : ℤ, largest r c M σ x = n → n ∈ allowed r c M σ x

/-- **The allowed scores lie between the extreme scores**, and `0 ≤ ν ≤ 1 + 2⁻¹⁰` for proper early values. -/
def Extremes : Prop := ∀ (r : Row) (c : Fin 256 → ℤ),
  (∀ x : Early, x.Proper r c → 0 ≤ x.nu r c ∧ x.nu r c ≤ 1 + 1 / 2 ^ 10) ∧
  ∀ (q : ℕ → ℝ) (M : Fin 257 → Fin 257 → ℤ) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (σ : ℤ) (x : Option Early),
    Tuned r → Ceilings q → Near near M O → minus r q c O σ x ≤ least r c M σ x ∧ largest r c M σ x ≤ plus r q c O σ x

end Pingo.Relation
