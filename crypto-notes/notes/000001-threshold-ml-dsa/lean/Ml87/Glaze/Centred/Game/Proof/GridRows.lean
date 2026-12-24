import Ml87.Glaze.Centred.Game.Proof.GridRenyi
import Ml87.Glaze.Centred.Game.Statement.Grid
-- A copy of `Glaze.Centred.Game.Proof.GridRows` at the constants of ML-DSA-87.
/-! # The budget and the figures of the map on the rows -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Gauss Common.Subgaussian Classical Real
open Finset
open scoped ENNReal
variable {ρ : Row} (U : PieceSet ρ)

/-- The variance of the noise of a group of `k` parties, or 0. -/
def Row.bySize (ρ : Row) (k : ℕ) (x : ℚ) : ℚ :=
  if k = 0 then ρ.m * ρ.variance x (ρ.α₀.getD 0 / ρ.m) else ρ.variance x (ρ.groups[k - 1]?.getD 0)
theorem Row.var_eq (G : Finset (Party ρ)) (x : ℚ) : ρ.var G x = ρ.bySize #G x := by
  by_cases h : G = ∅ <;> simp [Row.var, Row.bySize, Row.noise, h]
theorem sum_holder (h : #U.1ᶜ = ρ.m) (x : ℚ) (f : ℚ → ℚ) (f0 : f 0 = 0) :
    ∑ G : Holder U, f (ρ.var G.1 x) = ∑ k ∈ range (ρ.m + 1), ρ.m.choose k * f (ρ.bySize k x) := by
  rw [← sum_subtype (univ.filter (Holds U)) (by simp) fun G => f (ρ.var G x), sum_subset (s₂ := U.1ᶜ.powerset)
    (fun G hG => mem_powerset.2 (le_compl_iff_disjoint_left.2 (mem_filter.1 hG).2.1)) fun G hG no => ?_]
  · simp only [Row.var_eq]; rw [sum_powerset_apply_card fun k => f (ρ.bySize k x), h]; simp
  · have : ρ.noise G = none := by
      simpa [Holds, le_compl_iff_disjoint_left.1 (mem_powerset.1 hG)] using no
    simp [Row.var, Row.variance, this, f0]
theorem rows_budget : Budget := fun ρ h x hx => by
  have := (by decide +kernel : ∀ ρ ∈ rows, ∀ x ∈ [ρ.width.1, ρ.width.2], ρ.budget x ≤ 1 ∧
    x ^ 2 * (1 / ρ.piece x + ∑ k ∈ range (ρ.m + 1), ρ.m.choose k * (1 / ρ.bySize k x)) = ρ.budget x) ρ h x hx
  obtain ⟨h0, h1, -⟩ := rows_sizes ρ h
  exact ⟨this.1, fun U => by rw [sum_holder U (card_compl_set U h0 h1) x (1 / ·) (div_zero _), this.2]⟩

/-! ## Rational bounds -/
/-- Rounds up to a multiple of `2⁻⁴⁰`. -/
def up (x : ℚ) : ℚ := ⌈x * 2 ^ 40⌉ / 2 ^ 40
/-- At least `exp (-x)`. -/
def low (x : ℚ) : ℚ := up (1 / ∑ i ∈ range 30, (-up (-x)) ^ i / i.factorial)
/-- At most `exp (-x)`. -/
def under (n : ℕ) (x : ℚ) : ℚ := (1 - up x / n) ^ n
/-- The distance to the nearest integer. -/
def off (t : ℚ) : ℚ := |t - ⌊t + 1 / 2⌋|
/-- At most `-ln (chi V t)`. -/
def drop (V t : ℚ) : ℚ := max 0 (19.7392 * V * off t ^ 2 - 3 / 2 ^ min 40 ⌊28 * V * (1 - 2 * off t)⌋₊)
/-- At most `-ln (spin k)`, in a part where `ρ` is `x`. -/
def Row.sink (ρ : Row) (x k : ℚ) : ℚ := let v := x ^ 2 / ρ.budget x
  drop (ρ.piece x) (k * (1 - v / ρ.piece x)) +
    ∑ j ∈ range (ρ.m + 1), ρ.m.choose j * drop (ρ.bySize j x) (k * (v / ρ.bySize j x))
/-- What the map asks of one part of a row, in rational numbers. The divergence of one coefficient is at most `exp r`. -/
def Row.Fine (ρ : Row) (x σ r : ℚ) : Prop := let v := x ^ 2 / ρ.budget x; let g := v - σ ^ 2; let w := g + (v - g) * g / v
  let D := 2 * low (19.7392 * v + 0); let D' := 2 * low (19.7392 * w + ρ.sink x 1)
  let A := up (D * (1 - under 64 (19.7393 * w + 1 / 10 ^ 5)))
  let ε := ∑ k ∈ range 32, 2 * low (19.7392 * (g * (k + 1) ^ 2) + ρ.sink x (k + 1))
  let η := ∑ k ∈ range 31, 2 * low (19.7392 * (w * (k + 2) ^ 2) + ρ.sink x (k + 2))
  let B := 6.2832 * D' * (g / v); let E := η + 1.002 * ε ^ 2 + D * (D' + η + 2 * ε ^ 2) + 1 / 10 ^ 8
  let a : ℚ := 0.74; let b : ℚ := 0.245; let e := 1 - a - b
  let y := 2 * ((16396 * B) ^ 2 / b) * v; let G := up (1 / (1 - y / 2 - y ^ 2 / 7)); let d := D + 1 / 10 ^ 9
  0 < x ∧ 0.6 ≤ σ ∧ (1 / 800 ≤ g ∧ g ≤ 1 / 500) ∧ (0.4397 ≤ v ∧ v ≤ 1.01) ∧ 1.6 ≤ ρ.piece x ∧
    (∀ k ≤ ρ.groups.length, (k = 0 → ρ.α₀.isSome) → 1.6 ≤ ρ.bySize k x) ∧ D ≤ 0.00035 ∧ D' ≤ 0.00035 ∧ D' - 2 * under 4096 (19.7393 * v) ≤ A ∧
    ε ≤ 0.001 ∧ η ≤ 0.00002 ∧ low (ρ.sink x 2) ≤ 1 / 1000 ∧ 0 ≤ G ∧ 1 ≤ G ^ 2 * (1 - y) ∧
    (16396 * E) ^ 2 / e ≤ 1 ∧ (16396 * A) ^ 2 / a ≤ 1 ∧ 0 ≤ r ∧
    (1 + 0.5351 * ((under 256 ((16396 * E) ^ 2 / e))⁻¹ * (1 + 0.5005 * ((under 256 ((16396 * A) ^ 2 / a))⁻¹ - 1)) *
      (G * ((1 + d) / (1 - d))) - 1)) * low r ≤ 1
theorem Row.Fine.congr {ρ ρ' : Row} {x σ r : ℚ} (h : ρ.Fine x σ r)
    (e : ρ'.T = ρ.T ∧ ρ'.N = ρ.N ∧ ρ'.α = ρ.α ∧ ρ'.α₀ = ρ.α₀ ∧ ρ'.groups = ρ.groups ∧ ρ'.fixed = ρ.fixed) : ρ'.Fine x σ r := by
  cases ρ; cases ρ'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e; exact h
theorem fine₁ : rows[5].Fine 1 0.9995 0.0001 ∧ rows[5].Fine 0.663 0.6622 0.044 := by unfold Row.Fine; decide +kernel
theorem fine₂ : rows[8].Fine 1 0.9995 0.0001 ∧ rows[8].Fine 0.663 0.6622 0.044 := by unfold Row.Fine; decide +kernel
theorem fine₃ : rows[18].Fine 1 0.9995 0.0001 ∧ rows[18].Fine 0.663 0.6622 0.044 := by unfold Row.Fine; decide +kernel
theorem fine₄ : rows[21].Fine 1 0.9995 0.0001 ∧ rows[21].Fine 0.663 0.6622 0.044 := by unfold Row.Fine; decide +kernel
theorem rows_fine : ∀ ρ ∈ rows, ρ.T < ρ.N → ρ.N ≤ 25 ∧ ρ.Fine ρ.width.1 ρ.grid.1 0.0001 ∧
    ρ.Fine ρ.width.2 ρ.grid.2 (if ρ.width.2 = 1 then 0.0001 else 0.044) := fun ρ h lt => by
  obtain ⟨n, w₁, w₂, σ, hσ, e⟩ := (by decide +kernel : ∀ ρ ∈ rows, ρ.T < ρ.N → ρ.N ≤ 25 ∧ ρ.width.1 = 1 ∧ (ρ.width.2 = 1 ∨ ρ.width.2 = 0.663) ∧
    ∃ σ ∈ [rows[5], rows[8], rows[18], rows[21]], ρ.T = σ.T ∧ ρ.N = σ.N ∧ ρ.α = σ.α ∧ ρ.α₀ = σ.α₀ ∧ ρ.groups = σ.groups ∧ ρ.fixed = σ.fixed) ρ h lt
  have f : σ.Fine 1 0.9995 0.0001 ∧ σ.Fine 0.663 0.6622 0.044 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl
    exacts [fine₁, fine₂, fine₃, fine₄]
  refine ⟨n, w₁ ▸ f.1.congr e, ?_⟩
  rcases w₂ with w | w <;> rw [Row.grid, w]
  · simpa using f.1.congr e
  · simpa [show (0.663 : ℚ) ≠ 1 by norm_num] using f.2.congr e

/-! ## The rational bounds hold -/
theorem le_up (x : ℚ) : x ≤ up x := (le_div_iff₀ (by positivity)).2 (Int.le_ceil _)
theorem up_le {x : ℚ} {n : ℤ} (h : x ≤ n) : up x ≤ n := (div_le_iff₀ (by positivity)).2 (by
  exact_mod_cast Int.ceil_le.2 (show x * 2 ^ 40 ≤ (n * 2 ^ 40 : ℤ) by push_cast; linarith))
theorem exp_le_low {x : ℚ} (hx : 0 ≤ x) : exp (-x) ≤ low x := by
  have y0 : (0 : ℝ) ≤ (-up (-x) : ℚ) := by exact_mod_cast neg_nonneg.2 (by simpa using up_le (n := 0) (by simpa using hx))
  have yx : ((-up (-x) : ℚ) : ℝ) ≤ x := by exact_mod_cast neg_le.2 (le_up _)
  refine le_trans ?_ (Rat.cast_le.2 (le_up _))
  generalize -up (-x) = y at y0 yx
  push_cast
  rw [exp_neg, one_div]
  exact inv_anti₀ (sum_pos' (fun _ _ => by positivity) ⟨0, by simp, by simp⟩) ((sum_le_exp_of_nonneg y0 30).trans (exp_le_exp.2 yx))
theorem under_le {x : ℚ} {n : ℕ} (h : x ≤ n) : under n x ≤ exp (-x) := by
  have u : (up x : ℝ) ≤ n := by exact_mod_cast up_le (n := n) (by simpa using h)
  rw [under]; push_cast
  exact (one_sub_div_pow_le_exp_neg u).trans (exp_le_exp.2 (neg_le_neg (Rat.cast_le.2 (le_up x))))
theorem exp_le_under {x : ℚ} (h : x ≤ 1) : exp x ≤ (under 256 x : ℝ)⁻¹ := by
  have u := up_le (n := 1) (by simpa using h)
  have p : 0 < under 256 x := pow_pos (by push_cast at u ⊢; linarith) _
  rw [← inv_inv (exp _), ← exp_neg]
  exact inv_anti₀ (Rat.cast_pos.2 p) (under_le (h.trans (by norm_num)))
theorem pi_sq_lt : π ^ 2 < 9.86965 := by nlinarith [pi_lt_d6, pi_pos]
theorem wave_le {y s : ℚ} {S : ℝ} (hy : 0 ≤ y) (hs : 0 ≤ s) (h : S ≤ exp (-s)) : exp (-(2 * π ^ 2 * y)) * S ≤ low (19.7392 * y + s) := by
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (le_trans ?_ (exp_le_low (by positivity)))
  rw [← exp_add]; push_cast
  exact exp_le_exp.2 (by nlinarith [pi_sq_gt, Rat.cast_nonneg (K := ℝ).2 hy])
theorem chi_le_drop {V t : ℚ} (hV : 1 / 16 ≤ V) : Grid.chi V t ≤ exp (-drop V t) := by
  have hV' : (1 / 16 : ℝ) ≤ V := by simpa using Rat.cast_le (K := ℝ).2 hV
  have o : off t ≤ 1 / 2 := abs_le.2 ⟨by linarith [Int.floor_le (t + 1 / 2)], by linarith [Int.lt_floor_add_one (t + 1 / 2)]⟩
  have e : |(t : ℝ) - (⌊t + 1 / 2⌋ : ℤ)| = off t := by rw [off]; push_cast; rfl
  have o' : (off t : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).2 o
  have n := Rat.cast_le (K := ℝ).2 ((Nat.cast_le.2 (min_le_right 40 _)).trans
    (Nat.floor_le (a := 28 * V * (1 - 2 * off t)) (mul_nonneg (by linarith) (by linarith))))
  rw [drop]
  generalize min 40 _ = m at n
  rcases max_choice 0 (19.7392 * V * off t ^ 2 - 3 / 2 ^ m) with h | h <;> rw [h]
  · simpa using Grid.chi_le_one (by linarith) _
  refine (Grid.chi_le hV' _ (e.trans_le o')).trans (exp_le_exp.2 ?_)
  rw [← sq_abs ((t : ℝ) - _), e]
  push_cast at n ⊢
  have y : 0 ≤ (V : ℝ) * (1 - 2 * off t) := mul_nonneg (by linarith) (by linarith)
  have := Grid.exp_le_half_pow (x := 2 * π ^ 2 * V * (1 - 2 * off t)) m (by nlinarith [pi_sq_gt])
  rw [inv_pow] at this
  rw [div_eq_mul_inv]
  nlinarith [pi_sq_gt, mul_nonneg (show (0 : ℝ) ≤ V by linarith) (sq_nonneg (off t : ℝ))]
theorem Row.sink_nonneg (ρ : Row) (x k : ℚ) : 0 ≤ ρ.sink x k :=
  add_nonneg (le_max_left ..) (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left ..))

/-- The variances of the noises on the piece of `U`, in a part where `ρ` is `x`. -/
abbrev noises (x : ℚ) (G : Holder U) : ℝ := ρ.var G.1 x
variable {x σ r : ℚ} (row : ρ ∈ rows) (part : x ∈ [ρ.width.1, ρ.width.2]) (small : ρ.N ≤ 25)
include row part small
theorem Row.Fine.facts (h : ρ.Fine x σ r) :
    Grid.Facts (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2) := by
  obtain ⟨hx, -, gap, post, prior, each, -⟩ := h
  have mem (G : Holder U) := each #G.1 (by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 G.2.2
    unfold Row.noise at hb
    split at hb
    · simp [*]
    · have := (List.getElem?_eq_some_iff.1 hb).1; omega) fun z => by simpa [Row.noise, card_eq_zero.1 z] using G.2.2
  have c {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := Rat.cast_le.2 h
  refine ⟨⟨by simpa using c gap.1, by simpa using c gap.2⟩, ⟨by simpa using c post.1, by simpa using c post.2⟩, ?_, by simpa using c prior,
    fun G => by simpa [noises, Row.var_eq] using c (mem G), (Fintype.card_subtype_le _).trans ?_⟩
  · have : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [← (rows_budget ρ row x part).2 U]; push_cast
    rw [one_div_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 this)]
  · rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos small
theorem Row.Fine.spin_le (h : ρ.Fine x σ r) (k : ℚ) :
    Grid.spin (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) k ≤ exp (-ρ.sink x k) := by
  have f := h.facts U row part small
  obtain ⟨h0, h1, -⟩ := rows_sizes ρ row
  have c {a : ℚ} (h : 1.6 ≤ (a : ℝ)) : 1 / 16 ≤ a := Rat.cast_le (K := ℝ).1 (by push_cast; linarith)
  rw [Row.sink, ← sum_holder U (card_compl_set U h0 h1) x (fun a => drop a (k * (x ^ 2 / ρ.budget x / a)))
    (by simp [drop]), Rat.cast_add, neg_add, exp_add, Rat.cast_sum, ← sum_neg_distrib, exp_sum]
  refine mul_le_mul ?_ (prod_le_prod₀ (fun _ _ => Grid.chi_nonneg ..) fun G _ => ?_) (prod_nonneg fun _ _ => Grid.chi_nonneg ..) (exp_pos _).le
  · exact_mod_cast chi_le_drop (c f.prior)
  · have := chi_le_drop (t := k * (x ^ 2 / ρ.budget x / ρ.var G.1 x)) (c (f.wide G))
    rwa [Rat.cast_mul k, Rat.cast_div, Rat.cast_div, Rat.cast_pow] at this
theorem Row.Fine.holds (h : ρ.Fine x σ r) :
    ∑ k ∈ range 32, Grid.height (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2) (k + 1) ≤ 1 / 1000 ∧
    renyi (2 ^ 14) (Grid.joint (ρ.piece x) (noises U x))
      (Grid.mapped (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2)) ≤ .ofReal (exp r) := by
  have f := h.facts U row part small
  have s := h.spin_le U row part small
  have s0 := ρ.sink_nonneg x
  unfold Row.Fine at h
  extract_lets v g w D D' A ε η B E a b e y G d at h
  obtain ⟨-, -, gap, post, -, -, hD, hD', hA, hε, hη, two, hG, wide, x₀, x₁, r0, top⟩ := h
  rw [show ((x : ℝ) ^ 2 / ρ.budget x - σ ^ 2) = g by simp [g, v], show ((x : ℝ) ^ 2 / ρ.budget x) = v by simp [v]] at *
  generalize (ρ.piece x : ℝ) = p at *
  generalize noises U x = V at *
  have c {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := Rat.cast_le.2 h
  have v0 : 0 < v := by linarith [post.1]
  have g0 : 0 < g := by linarith [gap.1]
  have w1 : (v - g) * g / v ≤ g := by rw [div_le_iff₀ v0]; nlinarith
  have w0 : 0 ≤ w := add_nonneg g0.le (div_nonneg (mul_nonneg (by linarith [gap.2, post.1]) g0.le) v0.le)
  have both (k : ℝ) : Grid.height p V v g k * Grid.fall ((v - g) * g / v) k = 2 * (exp (-(2 * π ^ 2 * (w * k ^ 2))) * Grid.spin p V v k) := by
    rw [Grid.height, mul_right_comm, mul_assoc 2, Grid.fall, Grid.fall, ← exp_add, mul_assoc]
    congr 3; simp only [w]; push_cast; ring
  have one : 2 * Grid.fall v 1 ≤ D := by simpa [D, Grid.fall] using wave_le (s := 0) (S := 1) v0.le le_rfl (by simp)
  have first : Grid.height p V v g 1 * Grid.fall ((v - g) * g / v) 1 ≤ D' := by simpa [D', both] using wave_le w0 (s0 1) (s 1)
  have z : Grid.Sizes p V v g D D' A ε η := by
    refine ⟨⟨one, by simpa using c hD⟩, ⟨first, by simpa using c hD'⟩, abs_le.2 ⟨?_, ?_⟩, ⟨?_, by simpa using c hε⟩, ?_, by simpa using c hη⟩
    · have := (under_le (n := 4096) (x := 19.7393 * v) (by push_cast; linarith [post.2])).trans (exp_le_exp.2
        (show _ ≤ -(2 * π ^ 2 * v * 1 ^ 2 : ℝ) by push_cast; nlinarith [pi_sq_lt, Rat.cast_pos (K := ℝ).2 v0]))
      have := c hA
      push_cast at this
      rw [Grid.fall]; linarith
    · have u := (under_le (n := 64) (x := 19.7393 * w + 1 / 10 ^ 5) (by push_cast; simp only [w]; linarith [gap.2])).trans (exp_le_exp.2
        (show _ ≤ -(2 * π ^ 2 * (w * 1 ^ 2) : ℝ) + -(1 / 10 ^ 5) by push_cast; nlinarith [pi_sq_lt, Rat.cast_nonneg (K := ℝ).2 w0]))
      have l := mul_le_mul_of_nonneg_left (Grid.le_spin_one f) (exp_pos (-(2 * π ^ 2 * (w * 1 ^ 2)))).le
      have u1 : exp (-(2 * π ^ 2 * (w * 1 ^ 2) : ℝ) + -(1 / 10 ^ 5)) ≤ 1 := exp_le_one_iff.2 (by
        nlinarith [pi_sq_gt, Rat.cast_nonneg (K := ℝ).2 w0])
      have := c (le_up (D * (1 - under 64 (19.7393 * w + 1 / 10 ^ 5))))
      rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at this
      rw [exp_add] at u u1
      rw [both]
      have a := mul_le_mul one (sub_le_sub_left u 1) (sub_nonneg.2 u1) ((mul_pos two_pos (Grid.fall_pos ..)).le.trans one)
      exact le_trans (by linarith) (a.trans this)
    · simp only [ε]; push_cast
      refine sum_le_sum fun k _ => ?_
      have := wave_le (y := g * (k + 1) ^ 2) (by positivity) (s0 (k + 1)) (s (k + 1))
      push_cast at this
      rw [Grid.height, Grid.fall, mul_assoc (2 * π ^ 2)]; linarith
    · simp only [η]; push_cast
      refine sum_le_sum fun k _ => ?_
      have := wave_le (y := w * (k + 2) ^ 2) (by positivity) (s0 (k + 2)) (s (k + 2))
      push_cast at this
      rw [both]; linarith
  have all := z.all.1.trans (z.all.2.trans_eq (show (0.001 : ℝ) = 1 / 1000 by norm_num))
  have sh : 0 < a ∧ 0 < b ∧ 0 < e ∧ a + b + e ≤ 1 := by simp only [a, b, e]; norm_num
  have d1 : (d : ℝ) < 1 := by have := z.true.2; simp only [d]; push_cast; linarith
  have d0 : delta √v ≤ d := by have := Grid.delta_le f; simp only [d]; push_cast; linarith
  refine ⟨all, (Grid.renyi_one f all (((s 2).trans (exp_le_low (s0 2))).trans (by simpa using c two)) (A := A) (B := B) (E := E) (a := a) (b := b)
    (e := e) (G := G) (d := d) (fun u s => by simpa [B, E] using Grid.ratio_near f z u s) (by exact_mod_cast sh) (by simpa using c hG)
    (by simpa [y] using c wide) d0 d1).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have e₀ := exp_le_under x₀
  have e₁ := exp_le_under x₁
  have t := c top
  have l := exp_le_low r0
  have G0 : 0 ≤ (G : ℝ) * ((1 + d) / (1 - d)) := mul_nonneg (by simpa using c hG) (div_nonneg (by linarith [delta_nonneg √v]) (by linarith))
  push_cast at e₀ e₁ t
  generalize (G : ℝ) * _ = K at *
  have k₀ := exp_pos ((16396 * E) ^ 2 / e : ℝ)
  have k₁ := exp_pos ((16396 * A) ^ 2 / a : ℝ)
  generalize exp ((16396 * E) ^ 2 / e : ℝ) = e₀' at *
  generalize exp ((16396 * A) ^ 2 / a : ℝ) = e₁' at *
  have m : e₀' * (1 + 0.5005 * (e₁' - 1)) * K ≤ (under 256 ((16396 * E) ^ 2 / e) : ℝ)⁻¹ *
      (1 + 0.5005 * ((under 256 ((16396 * A) ^ 2 / a) : ℝ)⁻¹ - 1)) * K := by gcongr <;> linarith
  have m0 : 0 ≤ e₀' * (1 + 0.5005 * (e₁' - 1)) * K := mul_nonneg (mul_nonneg k₀.le (by linarith)) G0
  rw [← inv_inv (exp r), ← exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact le_trans (mul_le_mul (by linarith) l (exp_pos _).le (by linarith)) t
omit row part small

theorem root (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : √(a * x ^ 2) = √a * x := by rw [sqrt_mul' _ (sq_nonneg x), sqrt_sq hx]
theorem trial_eq (x : ℚ) (σ : ℝ) (r : ℤ) :
    trial U x σ r = Grid.trial (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2) r := by
  have seen : Grid.seen (ρ.piece x) (noises U x) = bare U x := by
    simp only [Grid.seen, Grid.joint, PMF.map_bind, PMF.map_comp, indep_eq_pi, bare]
    exact congrArg _ (funext fun s => (pi_map _ fun _ => (s + ·)).symm)
  simp only [Grid.trial, Grid.marked, seen, Grid.centre, mul_comm ((x : ℝ) ^ 2 / _), PMF.bind_bind, PMF.bind_map, trial]
  push_cast; rfl

theorem trials_kept : Keeps := fun ρ row lt U r => by
  obtain ⟨small, f₁, f₂⟩ := rows_fine ρ row lt
  rw [trial_eq U, trial_eq U]
  exact ⟨Grid.keeps_one (f₁.facts U row (by simp) small) (f₁.holds U row (by simp) small).1 r,
    Grid.keeps_one (f₂.facts U row (by simp) small) (f₂.holds U row (by simp) small).1 r⟩

end Glaze.Game
