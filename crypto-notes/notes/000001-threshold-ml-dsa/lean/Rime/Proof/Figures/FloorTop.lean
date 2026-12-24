import Rime.Proof.Figures.FloorCount
import Rime.Proof.Figures.FloorExp
import Rime.Proof.Figures.Plan
noncomputable section
namespace Rime.Constants
open Finset Real Shared.Games

theorem mark_sized : ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, 2 ^ 32 ≤ P.Z ∧ P.Z ≤ 2 ^ 40 ∧ 0 < P.Phi ∧ P.Phi < 2 ^ 64 := by decide +kernel

theorem mark_arith {φ a u x x' ε η : ℝ} (hφ : φ < 1) (hε : 0 ≤ ε) (hη : 0 ≤ η) (u1 : u ≤ min φ a)
    (u2 : min φ a - φ * ε ≤ u) (a1 : a ≤ min 1 x) (a2 : min 1 x' - η ≤ a) :
    max (φ - x) 0 ≤ φ - u ∧ φ - u ≤ max (φ - x') 0 + (ε + η) := by
  have : φ * ε ≤ ε := by nlinarith
  constructor
  · refine max_le ?_ ?_ <;> linarith [min_le_left φ a, min_le_right φ a, min_le_right 1 x]
  · rcases le_total φ a with h | h <;> rcases le_total 1 x' with h' | h' <;>
      simp only [min_eq_left h, min_eq_right h, min_eq_left h', min_eq_right h'] at * <;>
      linarith [le_max_left (φ - x') 0, le_max_right (φ - x') 0]

theorem high_arith {φ a a' u v e x' ε η : ℝ} (hφ : φ < 1) (u1 : u ≤ min φ a') (u2 : min φ a' - φ * ε ≤ u)
    (v1 : v ≤ min (1 - φ) (a - min φ a')) (v2 : min (1 - φ) (a - min φ a') - (1 - φ) * ε ≤ v)
    (a1 : a ≤ e) (a2 : e - η ≤ a) (b2 : min 1 x' - η ≤ a') :
    u + v ≤ e ∧ e - max (e - 1 + max (φ - x') 0) 0 - (ε + η) ≤ u + v := by
  have m : φ - max (φ - x') 0 - η ≤ min φ a' := by
    refine le_min ?_ ?_
    · linarith [le_max_right (φ - x') 0]
    · rcases le_total 1 x' with h' | h' <;> simp only [min_eq_left h', min_eq_right h'] at b2 <;>
        linarith [le_max_left (φ - x') 0, le_max_right (φ - x') 0]
  have e1 := le_max_left (e - 1 + max (φ - x') 0) 0
  have e2 := le_max_right (e - 1 + max (φ - x') 0) 0
  have s : φ * ε + (1 - φ) * ε = ε := by ring
  constructor
  · linarith [min_le_right (1 - φ) (a - min φ a')]
  · rcases le_total (1 - φ) (a - min φ a') with h | h <;> simp only [min_eq_left h, min_eq_right h] at v2 <;> linarith

theorem low_arith {φ a' u v x x' ε η : ℝ} (u1 : u ≤ min φ a') (u2 : min φ a' - φ * ε ≤ u)
    (v1 : v ≤ min (1 - φ) (max (a' - φ) 0)) (v2 : min (1 - φ) (max (a' - φ) 0) - (1 - φ) * ε ≤ v) (hφ : φ < 1)
    (b1 : a' ≤ min 1 x) (b2 : min 1 x' - η ≤ a') : u + v ≤ x ∧ min 1 x' - (ε + η) ≤ u + v := by
  have s : φ * ε + (1 - φ) * ε = ε := by ring
  have h1 := min_le_left 1 x
  have h2 := min_le_right 1 x
  have h3 := min_le_right (1 - φ) (max (a' - φ) 0)
  rcases le_total φ a' with h | h
  · rw [min_eq_left h] at u1 u2
    rw [max_eq_left (by linarith)] at v1 v2 h3
    rw [min_eq_right (by linarith)] at v2
    constructor <;> linarith
  · rw [min_eq_right h] at u1 u2
    rw [max_eq_right (by linarith)] at v1 v2 h3
    rw [min_eq_right (by linarith)] at v2
    constructor <;> linarith

theorem over96 {a m : ℝ} (h1 : a ≤ 2 ^ 96 * m) (h2 : 2 ^ 96 * m - 2 ^ 8 ≤ a) : a / 2 ^ 96 ≤ m ∧ m - 1 / 2 ^ 88 ≤ a / 2 ^ 96 := by
  constructor
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ (by positivity)]; norm_num at h2 ⊢; linarith

theorem counts : Counts := by
  intro ℓ hℓ P hP E Q hQ0 hQ law s l l' e φ δ
  obtain ⟨z1, z2, p0, p1⟩ := mark_sized ℓ hℓ P hP
  have zp : (0 : ℝ) < P.Z := by exact_mod_cast (show 0 < P.Z by omega)
  have X := expOf_bounds (2 ^ 32 * P.Z) (by omega) (by omega)
  set r : ℕ := (2 ^ 65 * (P.Qb - Q) * P.Z : ℤ).toNat.sqrt with hr
  set T := powers (2 ^ 32 * P.Z) 80 160
  set a := expOf T (2 ^ 32 * E) with ha
  let a' (xi : ℤ) := expOf T (2 ^ 32 * (E + P.Qb - Q) + r * xi / 2 ^ 28 + 1)
  let g (xi : ℤ) : ℤ := if (2 ^ 32 * P.Phi : ℤ) ≤ a then a - min (2 ^ 32 * P.Phi : ℤ) (a' xi) else max (a' xi - 2 ^ 32 * P.Phi) 0
  have hφ1 : φ < 1 := by
    change (P.Phi : ℝ) / 2 ^ 64 < 1
    rw [div_lt_one (by positivity)]; exact_mod_cast p1
  have hδ : δ = 1 / 2 ^ 64 + 1 / 2 ^ 64 := by change (2 : ℝ) ^ (-63 : ℤ) = _; norm_num
  have hη : (1 : ℝ) / 2 ^ 88 ≤ 1 / 2 ^ 64 := by norm_num
  obtain ⟨a0, a1, a2⟩ := X (2 ^ 32 * E)
  have ea : -((2 ^ 32 * E : ℤ) : ℝ) / ((2 ^ 32 * P.Z : ℕ) : ℝ) = -(E : ℝ) / P.Z := by push_cast; field_simp
  rw [ea] at a1 a2
  obtain ⟨A1, A2⟩ : (a : ℝ) / 2 ^ 96 ≤ e ∧ e - 1 / 2 ^ 88 ≤ (a : ℝ) / 2 ^ 96 := over96 a1 a2
  have B (xi : ℤ) : 0 ≤ a' xi ∧ (a' xi : ℝ) / 2 ^ 96 ≤ min 1 (exp (l xi)) ∧ min 1 (exp (l' xi)) - 1 / 2 ^ 88 ≤ (a' xi : ℝ) / 2 ^ 96 := by
    obtain ⟨b0, b1, b2⟩ := X (2 ^ 32 * (E + P.Qb - Q) + r * xi / 2 ^ 28 + 1)
    obtain ⟨f1, f2⟩ := ediv_pow (r * xi) 28
    set f : ℤ := r * xi / 2 ^ 28
    have hl : l xi = -(2 ^ 32 * ((E + P.Qb - Q : ℤ) : ℝ) + ((r * xi : ℤ) : ℝ) / 2 ^ 28) / (2 ^ 32 * P.Z) := by
      change -((E + P.Qb - Q : ℤ) : ℝ) / P.Z - (r : ℝ) / (2 ^ 60 * P.Z) * xi = _
      push_cast; field_simp; ring
    have hl' : l' xi = -(2 ^ 32 * ((E + P.Qb - Q : ℤ) : ℝ) + ((r * xi : ℤ) : ℝ) / 2 ^ 28 + 1) / (2 ^ 32 * P.Z) := by
      change l xi - 1 / (2 ^ 32 * P.Z) = _
      rw [hl]; field_simp; ring
    have ex : -((2 ^ 32 * (E + P.Qb - Q) + f + 1 : ℤ) : ℝ) / ((2 ^ 32 * P.Z : ℕ) : ℝ) =
        -(2 ^ 32 * ((E + P.Qb - Q : ℤ) : ℝ) + f + 1) / (2 ^ 32 * P.Z) := by push_cast; ring
    rw [ex] at b1 b2
    have c1 : exp (-(2 ^ 32 * ((E + P.Qb - Q : ℤ) : ℝ) + f + 1) / (2 ^ 32 * P.Z)) ≤ exp (l xi) := by
      rw [hl]; exact exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have c2 : exp (l' xi) ≤ exp (-(2 ^ 32 * ((E + P.Qb - Q : ℤ) : ℝ) + f + 1) / (2 ^ 32 * P.Z)) := by
      rw [hl']; exact exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have d1 := min_le_min_left 1 c1
    have d2 := min_le_min_left 1 c2
    obtain ⟨o1, o2⟩ := over96 b1 b2
    exact ⟨b0, o1.trans d1, (sub_le_sub_right d2 _).trans o2⟩
  have g0 (xi : ℤ) : 0 ≤ g xi := by
    simp only [g]; split_ifs with h
    · omega
    · exact le_max_right _ _
  have V (xi : ℤ) := verdict_law P.Phi p0 p1 (a' xi) (g xi)
  have U (xi : ℤ) := mark_weigh P.Phi (a' xi) (by exact_mod_cast p0) (B xi).1
  have W (xi : ℤ) := mark_weigh (2 ^ 64 - P.Phi) (g xi) (by omega) (g0 xi)
  have c1 : (((P.Phi : ℕ) : ℤ) : ℝ) / 2 ^ 64 = φ := by change _ = (P.Phi : ℝ) / 2 ^ 64; push_cast; rfl
  have c2 : ((2 ^ 64 - P.Phi : ℤ) : ℝ) / 2 ^ 64 = 1 - φ := by
    change _ = 1 - (P.Phi : ℝ) / 2 ^ 64; push_cast; field_simp; norm_num
  have c3 : ((2 ^ 32 * P.Phi : ℤ) : ℝ) / 2 ^ 96 = φ := by
    change _ = (P.Phi : ℝ) / 2 ^ 64; push_cast; field_simp; norm_num
  simp only [c1, c2, div_eq_mul_one_div φ, div_eq_mul_one_div (1 - φ)] at U W V
  have acc (xi : ℤ) : (law xi .accept).toReal = φ * passes P.Phi (2 ^ 32 * a' xi) +
      (1 - φ) * passes (2 ^ 64 - P.Phi) (2 ^ 32 * g xi) := (V xi).1
  have mrk (xi : ℤ) : (law xi .mark).toReal = φ - φ * passes P.Phi (2 ^ 32 * a' xi) := (V xi).2
  refine ⟨fun xi => ?_, ?_⟩
  · rw [mrk]
    have := mark_arith (ε := 1 / 2 ^ 64) (η := 1 / 2 ^ 88) hφ1 (by positivity) (by positivity) (U xi).1 (U xi).2 (B xi).2.1 (B xi).2.2
    exact ⟨this.1, by rw [hδ]; linarith [this.2]⟩
  · have mn (xi : ℤ) : ((min (2 ^ 32 * P.Phi : ℤ) (a' xi) : ℤ) : ℝ) / 2 ^ 96 = min φ ((a' xi : ℝ) / 2 ^ 96) := by
      rw [Int.cast_min, ← c3, min_div_div_right (by positivity)]
    by_cases h : (2 ^ 32 * P.Phi : ℤ) ≤ a
    · refine .inl fun xi => ?_
      have hg : (g xi : ℝ) / 2 ^ 96 = a / 2 ^ 96 - min φ ((a' xi : ℝ) / 2 ^ 96) := by
        simp only [g, if_pos h]; rw [Int.cast_sub, sub_div, mn]
      have w := W xi
      rw [hg] at w
      have := high_arith hφ1 (U xi).1 (U xi).2 w.1 w.2 A1 A2 (B xi).2.2
      rw [acc]; exact ⟨this.1, by rw [hδ]; linarith [this.2]⟩
    · refine .inr ⟨?_, fun xi => ?_⟩
      · have : (a : ℝ) / 2 ^ 96 ≤ φ := by
          rw [← c3]; exact div_le_div_of_nonneg_right (by exact_mod_cast (not_le.1 h).le) (by positivity)
        have e88 : (2 : ℝ) ^ (-88 : ℤ) = 1 / 2 ^ 88 := by norm_num
        rw [e88]; linarith
      · have hg : (g xi : ℝ) / 2 ^ 96 = max ((a' xi : ℝ) / 2 ^ 96 - φ) 0 := by
          simp only [g, if_neg h]
          rw [Int.cast_max, Int.cast_sub, ← c3, ← sub_div, ← max_div_div_right (by positivity), Int.cast_zero, zero_div]
        have w := W xi
        rw [hg] at w
        have := low_arith (U xi).1 (U xi).2 w.1 w.2 hφ1 (B xi).2.1 (B xi).2.2
        rw [acc]; exact ⟨this.1, by rw [hδ]; linarith [this.2]⟩
end Rime.Constants
