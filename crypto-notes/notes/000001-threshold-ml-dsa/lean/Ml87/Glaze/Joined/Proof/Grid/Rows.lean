import Ml87.Glaze.Centred.Game.Proof.Grid
import Ml87.Glaze.Joined.Proof.Grid.Moment
import Ml87.Glaze.Joined.Statement.Numbers
/-! # The budget and the figures of the map on the keys -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Gauss Common.Subgaussian Classical Real
open Finset
open scoped ENNReal
variable {ρ : Row} (U : PieceSet ρ)

theorem keys_sizes : ∀ ρ ∈ keys, 0 < ρ.T ∧ ρ.T ≤ ρ.N ∧
    (ρ.T = ρ.N → ρ.α = 1 ∧ ρ.α₀ = none ∧ ρ.groups = [] ∧ ρ.fixed = false ∧ 0 ≤ ρ.width.1 ∧ 0 ≤ ρ.width.2) := by decide +kernel
theorem keys_budget : Budget := fun ρ h x hx => by
  have := (by decide +kernel : ∀ ρ ∈ keys, ∀ x ∈ [ρ.width.1, ρ.width.2], ρ.budget x ≤ 1 ∧
    x ^ 2 * (1 / ρ.piece x + ∑ k ∈ range (ρ.m + 1), ρ.m.choose k * (1 / ρ.bySize k x)) = ρ.budget x) ρ h x hx
  obtain ⟨h0, h1, -⟩ := keys_sizes ρ h
  exact ⟨this.1, fun U => by rw [sum_holder U (card_compl_set U h0 h1) x (1 / ·) (div_zero _), this.2]⟩
/-- What the map asks of one part of a key, in rational numbers. The divergence of order `b + 1` of one coefficient is at most `exp r`. -/
def Sharp (ρ : Row) (x σ b r : ℚ) : Prop := let v := x ^ 2 / ρ.budget x; let g := v - σ ^ 2; let w := g + (v - g) * g / v
  let D := 2 * low (19.7392 * v + 0); let D₁ := 2 * low (19.7392 * w + ρ.sink x 1); let A := up (D * (1 - under 64 (19.7393 * w + 1 / 10 ^ 5)))
  let η := ∑ k ∈ range 127, 2 * low (19.7392 * (g * (k + 2) ^ 2) + ρ.sink x (k + 2)); let ε := 3 * low (19.7392 * (v * 4) + 0); let d₀ := 1 - D - ε
  let φ := 6.2832 * (g / v); let B := b * D₁ * φ / d₀; let κ := b * D₁ * (3 * φ ^ 2) / d₀; let u := v / (1 - 2 * κ * v); let X := b * A / d₀
  let y := 2 * κ * v; let G := up (1 / (1 - y / 2 - y ^ 2 / 7))
  let z := b * ((η + ε + 1 / 10 ^ 7) / d₀ + 1 / 10 ^ 7) + (B ^ 2 * u / 2 + (D * (19.74 * (u - v) + 6.2832 * B * u) + 2 * ε) / d₀)
  0 < x ∧ 0 ≤ σ ∧ (1 / 4000 ≤ g ∧ g ≤ 1 / 500) ∧ (0.2 ≤ v ∧ v ≤ 1.01) ∧ 1 ≤ ρ.piece x ∧ (∀ k ≤ ρ.groups.length, (k = 0 → ρ.α₀.isSome) → 1.6 ≤ ρ.bySize k x) ∧
    0 < b ∧ 2 * low (19.7392 * (g * 1) + ρ.sink x 1) + η ≤ 1 / 20 ∧ ε ≤ 1 / 100 ∧ D₁ - 2 * under 4096 (19.7393 * v) ≤ A ∧ 0 < d₀ ∧ X ≤ 1 ∧ 0 ≤ G ∧ y < 1 ∧ 1 ≤ G ^ 2 * (1 - y) ∧ z ≤ r ∧
    G * (1 + b * A * low (ρ.sink x 1) + X * ε + (X * D + (1 / 2 + X / 6 + 5 * X ^ 2 / 96) * X ^ 2) * ((1 + low (ρ.sink x 2)) / 2)) * low (r - z) ≤ 1
theorem Sharp.congr {ρ ρ' : Row} {x σ b r : ℚ} (h : Sharp ρ x σ b r)
    (e : ρ'.T = ρ.T ∧ ρ'.N = ρ.N ∧ ρ'.α = ρ.α ∧ ρ'.α₀ = ρ.α₀ ∧ ρ'.groups = ρ.groups ∧ ρ'.fixed = ρ.fixed) : Sharp ρ' x σ b r := by
  cases ρ; cases ρ'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e; exact h
variable {x σ b r : ℚ} (row : ρ ∈ keys) (part : x ∈ [ρ.width.1, ρ.width.2]) (small : ρ.N ≤ 25)
include row part small
theorem Sharp.facts (h : Sharp ρ x σ b r) :
    Grid.Narrow.Facts (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2) := by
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
    rw [← (keys_budget ρ row x part).2 U]; push_cast
    rw [one_div_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 this)]
  · rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos small
theorem Sharp.spin_le (h : Sharp ρ x σ b r) (k : ℚ) :
    Grid.spin (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) k ≤ exp (-ρ.sink x k) := by
  have f := h.facts U row part small
  obtain ⟨h0, h1, -⟩ := keys_sizes ρ row
  have c {a : ℚ} (h : 1.6 ≤ (a : ℝ)) : 1 / 16 ≤ a := Rat.cast_le (K := ℝ).1 (by push_cast; linarith)
  rw [Row.sink, ← sum_holder U (card_compl_set U h0 h1) x (fun a => drop a (k * (x ^ 2 / ρ.budget x / a)))
    (by simp [drop]), Rat.cast_add, neg_add, exp_add, Rat.cast_sum, ← sum_neg_distrib, exp_sum]
  refine mul_le_mul ?_ (prod_le_prod₀ (fun _ _ => Grid.chi_nonneg ..) fun G _ => ?_) (prod_nonneg fun _ _ => Grid.chi_nonneg ..) (exp_pos _).le
  · exact_mod_cast chi_le_drop (Rat.cast_le (K := ℝ).1 (by push_cast; linarith [f.prior]))
  · have := chi_le_drop (t := k * (x ^ 2 / ρ.budget x / ρ.var G.1 x)) (c (f.wide G))
    rwa [Rat.cast_mul k, Rat.cast_div, Rat.cast_div, Rat.cast_pow] at this
theorem Sharp.holds (h : Sharp ρ x σ b r) :
    ∑ k ∈ range 128, Grid.height (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2) (k + 1) ≤ 1 / 20 ∧
    renyi (b + 1) (Grid.joint (ρ.piece x) (noises U x))
      (Grid.mapped (ρ.piece x) (noises U x) (x ^ 2 / ρ.budget x) (x ^ 2 / ρ.budget x - σ ^ 2)) ≤ .ofReal (exp r) := by
  have f := h.facts U row part small
  have s := h.spin_le U row part small
  have s0 := ρ.sink_nonneg x
  unfold Sharp at h
  extract_lets v g w D D₁ A η ε d₀ φ B κ u X y G z at h
  obtain ⟨-, -, gap, post, -, -, b0, hε, ε1, hA, d0, X1, hG, y1, wide, zr, top⟩ := h
  rw [show ((x : ℝ) ^ 2 / ρ.budget x - σ ^ 2) = g by simp [g, v], show ((x : ℝ) ^ 2 / ρ.budget x) = v by simp [v]] at *
  generalize (ρ.piece x : ℝ) = p at *
  generalize noises U x = V at *
  have c {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := Rat.cast_le.2 h
  have c' {a b : ℚ} (h : a < b) : (a : ℝ) < b := Rat.cast_lt.2 h
  have v0 : 0 < v := by linarith [post.1]
  have g0 : 0 < g := by linarith [gap.1]
  have w1 : (v - g) * g / v ≤ g := by rw [div_le_iff₀ v0]; nlinarith
  have w0 : 0 ≤ w := add_nonneg g0.le (div_nonneg (mul_nonneg (by linarith [gap.2, post.1]) g0.le) v0.le)
  have both : Grid.Narrow.damped p V v g = 2 * (exp (-(2 * π ^ 2 * w)) * Grid.spin p V v 1) := by
    rw [Grid.Narrow.damped, Grid.height, mul_right_comm, mul_assoc 2, Grid.fall, Grid.fall, ← exp_add, mul_assoc]
    congr 3; simp only [w]; push_cast; ring
  have one : 2 * Grid.fall v 1 ≤ D := by simpa [D, Grid.fall] using wave_le (s := 0) (S := 1) v0.le le_rfl (by simp)
  have first : Grid.Narrow.damped p V v g ≤ D₁ := by simpa [D₁, both] using wave_le w0 (s0 1) (s 1)
  have two : 3 * Grid.fall v 2 ≤ ε := by
    have := wave_le (y := v * 4) (s := 0) (S := 1) (by positivity) le_rfl (by simp)
    simp only [ε]; push_cast at this ⊢
    rw [Grid.fall, show 2 * π ^ 2 * (v : ℝ) * 2 ^ 2 = 2 * π ^ 2 * (v * 4) by ring]; linarith
  have later : ∑ k ∈ range 127, Grid.height p V v g (k + 2) ≤ η := by
    simp only [η]; push_cast
    refine sum_le_sum fun k _ => ?_
    have := wave_le (y := g * (k + 2) ^ 2) (by positivity) (s0 (k + 2)) (s (k + 2))
    push_cast at this
    rw [Grid.height, Grid.fall, mul_assoc (2 * π ^ 2)]; linarith
  have head : Grid.height p V v g 1 ≤ 2 * low (19.7392 * (g * 1) + ρ.sink x 1) := by
    have := wave_le (y := g * 1) (by positivity) (s0 1) (s 1)
    push_cast at this
    rw [Grid.height, Grid.fall, mul_assoc (2 * π ^ 2), one_pow]; linarith
  have hε' := c hε
  push_cast at hε'
  have all : ∑ k ∈ range 128, Grid.height p V v g (k + 1) ≤ 1 / 20 := by
    rw [sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_assoc, one_add_one_eq_two]
    linarith
  have apart : |2 * Grid.fall v 1 - Grid.Narrow.damped p V v g| ≤ A := by
    refine abs_le.2 ⟨?_, ?_⟩
    · have a₁ := (under_le (n := 4096) (x := 19.7393 * v) (by push_cast; linarith [post.2])).trans (exp_le_exp.2
        (show _ ≤ -(2 * π ^ 2 * v * 1 ^ 2 : ℝ) by push_cast; nlinarith [pi_sq_lt, Rat.cast_pos (K := ℝ).2 v0]))
      have a₂ := c hA
      push_cast at a₂
      exact (fun {a u e k d : ℝ} (h₁ : u ≤ e) (h₂ : d - 2 * u ≤ a) (h₃ : k ≤ d) => show -a ≤ 2 * e - k by linarith) a₁ a₂ first
    · have u := (under_le (n := 64) (x := 19.7393 * w + 1 / 10 ^ 5) (by push_cast; simp only [w]; linarith [gap.2])).trans (exp_le_exp.2
        (show _ ≤ -(2 * π ^ 2 * w : ℝ) + -(1 / 10 ^ 5) by push_cast; nlinarith [pi_sq_lt, Rat.cast_nonneg (K := ℝ).2 w0]))
      have l := mul_le_mul_of_nonneg_left (Grid.Narrow.le_spin_one f) (exp_pos (-(2 * π ^ 2 * w))).le
      have u1 : exp (-(2 * π ^ 2 * w : ℝ) + -(1 / 10 ^ 5)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [pi_sq_gt, Rat.cast_nonneg (K := ℝ).2 w0])
      have := c (le_up (D * (1 - under 64 (19.7393 * w + 1 / 10 ^ 5))))
      rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at this
      rw [exp_add] at u u1
      rw [both]
      have a := mul_le_mul one (sub_le_sub_left u 1) (sub_nonneg.2 u1) ((mul_pos two_pos (Grid.fall_pos ..)).le.trans one)
      exact le_trans (by linarith) (a.trans this)
  have key := Grid.Narrow.renyi_one f (b := b) (η := η) (ε := ε) (D := D) (D₁ := D₁) (A := A) (d₀ := d₀) (s₁ := low (ρ.sink x 1)) (s₂ := low (ρ.sink x 2)) (G := G)
    (by simpa using c' b0) all later (by linarith [Grid.height_nonneg (p := p) (V := V) (v := v) (g := g) 1]) two (by simpa using c ε1) one first apart (by simp [d₀])
    (by simpa using c' d0) (by simpa [X] using c X1) (by simpa using (s 1).trans (exp_le_low (s0 1))) (by simpa using (s 2).trans (exp_le_low (s0 2))) (by simpa using c hG)
    (by simpa [y, κ, φ] using c' y1) (by simpa [y, κ, φ] using c wide)
  refine ⟨all, key.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have t := c top
  have l := exp_le_low (sub_nonneg.2 zr)
  have ez : (z : ℝ) = b * ((η + ε + 1 / 10 ^ 7) / d₀ + 1 / 10 ^ 7) + ((b * D₁ * (6.2832 * (g / v)) / d₀) ^ 2 * (v / (1 - 2 * (b * D₁ * (3 * (6.2832 * (g / v)) ^ 2) / d₀) * v)) / 2 +
      (D * (19.74 * (v / (1 - 2 * (b * D₁ * (3 * (6.2832 * (g / v)) ^ 2) / d₀) * v) - v) + 6.2832 * (b * D₁ * (6.2832 * (g / v)) / d₀) *
        (v / (1 - 2 * (b * D₁ * (3 * (6.2832 * (g / v)) ^ 2) / d₀) * v))) + 2 * ε) / d₀) := by simp only [z, B, u, κ, φ]; push_cast; rfl
  have eX : (X : ℝ) = b * A / d₀ := by simp [X]
  rw [← ez, ← eX, mul_assoc]
  rw [Rat.cast_mul, Rat.cast_one] at t
  have e : ((G * (1 + b * A * low (ρ.sink x 1) + X * ε + (X * D + (1 / 2 + X / 6 + 5 * X ^ 2 / 96) * X ^ 2) * ((1 + low (ρ.sink x 2)) / 2)) : ℚ) : ℝ) =
      G * (1 + b * A * low (ρ.sink x 1) + X * ε + (X * D + (1 / 2 + X / 6 + 5 * X ^ 2 / 96) * X ^ 2) * ((1 + low (ρ.sink x 2)) / 2)) := by push_cast; rfl
  rw [← e]
  generalize ((G * _ : ℚ) : ℝ) = M at t ⊢
  rw [Rat.cast_sub] at l
  rcases le_total M 0 with q | q
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le q).trans (exp_pos _).le
  · have := (mul_le_mul_of_nonneg_left l q).trans t
    rw [neg_sub, exp_sub, ← mul_div_assoc, div_le_one (exp_pos _)] at this
    linarith

end Glaze.Game.Joined
