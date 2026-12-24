import Common.Tools.SpectrumMgf
import Common.Tools.SpectrumCells

/-! # The tail of a weighted sum of the mean and the deviation of 128 values

The deviation is at most `(mean (v - c)² + d²)/(2 d)`, so a large sum makes `Σ φ(v_j)` large for a convex quadratic `φ`. The largest value
lies in one of a list of shells. Within a shell, mixtures of exponentials lie above `e^(t (φ - q))`, and the joint generating
function bounds the mean of their product. A certificate lists the shells and is checked by computing. -/
namespace Common.Spectrum
open Finset Real Function
open scoped ENNReal

variable {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {C : ℝ≥0∞}

theorem gen_nonneg {a b l : ℝ} (h : l * a < 1) : 0 ≤ gen a b l :=
  mul_nonneg (pow_nonneg (inv_nonneg.2 (sub_nonneg.2 h.le)) _) (by positivity)

/-- Products of positive mixtures, one for each value. -/
theorem Mgf.mixed {a b μ : ℝ} (h : Mgf P s a b μ C) {ι : Fin 128 → Type} [∀ j, Fintype (ι j)] (c l : ∀ j, ι j → ℝ)
    (c0 : ∀ j k, 0 ≤ c j k) (hl : ∀ j k, -μ ≤ l j k ∧ l j k * a < 1 ∧ l j k * b < 1) :
    mean P (fun x => .ofReal (∏ j, ∑ k, c j k * exp (l j k * s x j))) ≤ C * .ofReal (∏ j, ∑ k, c j k * gen a b (l j k)) := by
  classical
  have p0 : ∀ κ : ∀ j, ι j, 0 ≤ ∏ j, c j (κ j) := fun κ => prod_nonneg fun j _ => c0 j _
  simp only [Fintype.prod_sum, prod_mul_distrib, ← exp_sum]
  rw [ENNReal.ofReal_sum_of_nonneg fun κ _ => mul_nonneg (p0 κ) (prod_nonneg fun j _ => gen_nonneg (hl j _).2.1), mul_sum]
  simp only [fun x => ENNReal.ofReal_sum_of_nonneg (s := univ) fun (κ : ∀ j, ι j) _ =>
    mul_nonneg (p0 κ) (exp_pos (∑ j, l j (κ j) * s x j)).le]
  rw [mean_sum]
  refine sum_le_sum fun κ _ => ?_
  simp only [ENNReal.ofReal_mul (p0 κ)]
  rw [mean_mul, mul_left_comm]
  exact mul_le_mul_right (h _ fun j => hl j _) _

/-- The mean of a mixture under `a G₅ + b G₆`. -/
def Mix.mass (h : Mix) (a b : ℚ) : ℚ := (h.map fun p => p.1 * ((1 - p.2 * a)⁻¹ ^ 5 * (1 - p.2 * b)⁻¹ ^ 6)).sum
/-- Weights and exponents are in range. -/
def Mix.fits (h : Mix) (a b μ : ℚ) : Bool := h.all fun p => decide (0 ≤ p.1 ∧ -μ ≤ p.2 ∧ p.2 * a < 1 ∧ p.2 * b < 1)

theorem Mix.mass_eq (h : Mix) (a b : ℚ) : (h.mass a b : ℝ) = ∑ k : Fin h.length, h[k.1].1 * gen a b h[k.1].2 := by
  rw [Fin.sum_univ_fun_getElem h fun p => (p.1 : ℝ) * gen a b p.2, Mix.mass, Rat.cast_list_sum, List.map_map]
  congr 2; funext p; simp [gen]
theorem Mix.fits_at {h : Mix} {a b μ : ℚ} (fit : h.fits a b μ = true) (k : Fin h.length) :
    (0 : ℝ) ≤ h[k.1].1 ∧ -(μ : ℝ) ≤ h[k.1].2 ∧ (h[k.1].2 : ℝ) * a < 1 ∧ (h[k.1].2 : ℝ) * b < 1 := by
  exact_mod_cast of_decide_eq_true (List.all_eq_true.1 fit _ (List.getElem_mem k.2))
theorem Mix.mass_nonneg {h : Mix} {a b μ : ℚ} (fit : h.fits a b μ = true) : (0 : ℝ) ≤ h.mass a b := by
  rw [Mix.mass_eq]; exact sum_nonneg fun k _ => mul_nonneg (Mix.fits_at fit k).1 (gen_nonneg (Mix.fits_at fit k).2.2.1)

theorem Mgf.mixes {a b μ : ℚ} (h : Mgf P s a b μ C) (m : Fin 128 → Mix) (fit : ∀ j, (m j).fits a b μ = true) :
    mean P (fun x => .ofReal (∏ j, (m j).at (s x j))) ≤ C * .ofReal (∏ j, ((m j).mass a b : ℝ)) := by
  simp only [Mix.mass_eq, Mix.at, ← Fin.sum_univ_fun_getElem]
  exact h.mixed (fun j (k : Fin (m j).length) => (m j)[k.1].1) (fun j k => (m j)[k.1].2) (fun j k => (Mix.fits_at (fit j) k).1)
    fun j k => (Mix.fits_at (fit j) k).2

/-- One value under the mixture `top`, at any place, and the others under `all`. -/
theorem Mgf.one_apart {a b μ M T : ℚ} (h : Mgf P s a b μ C) {all top : Mix} (f1 : all.fits a b μ = true) (f2 : top.fits a b μ = true)
    (m1 : all.mass a b ≤ M) (m2 : top.mass a b ≤ T) {E : X → Prop}
    (hE : ∀ x ∈ P.support, E x → ∃ i, 1 ≤ ∏ j, (update (fun _ => all) i top j).at (s x j)) :
    mean P (fun x => ind (E x)) ≤ C * .ofReal (128 * T * M ^ 127 : ℚ) := by
  have m0 := Mix.mass_nonneg f1
  have t0 := Mix.mass_nonneg f2
  have m1 : (all.mass a b : ℝ) ≤ M := by exact_mod_cast m1
  have m2 : (top.mass a b : ℝ) ≤ T := by exact_mod_cast m2
  calc mean P (fun x => ind (E x))
      ≤ mean P fun x => ∑ i, .ofReal (∏ j, (update (fun _ => all) i top j).at (s x j)) := mean_mono _ fun x hx => by
        unfold ind; split_ifs with e
        · obtain ⟨i, hi⟩ := hE x hx e
          exact (ENNReal.one_le_ofReal.2 hi).trans (single_le_sum (f := fun i => ENNReal.ofReal
            (∏ j, (update (fun _ => all) i top j).at (s x j))) (fun _ _ => zero_le) (mem_univ i))
        · exact zero_le
    _ ≤ ∑ _i : Fin 128, C * .ofReal (T * M ^ 127) := by
        rw [mean_sum]
        refine sum_le_sum fun i _ => (h.mixes _ fun j => ?_).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
        · rcases eq_or_ne j i with rfl | e
          · rwa [update_self]
          · rwa [update_of_ne e]
        · simp only [apply_update (fun _ (m : Mix) => (m.mass a b : ℝ))]
          rw [prod_update_of_mem (mem_univ i), prod_const, card_sdiff_of_subset (subset_univ _)]
          simp only [card_univ, Fintype.card_fin, card_singleton]
          exact mul_le_mul m2 (pow_le_pow_left₀ m0 m1 _) (by positivity) (t0.trans m2)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; push_cast; ring

/-- `τ` times the mean plus `A` times the deviation. -/
noncomputable def stat (τ A : ℝ) (v : Fin 128 → ℝ) : ℝ :=
  τ * ((∑ j, v j) / 128) + A * √((∑ j, (v j - (∑ i, v i) / 128) ^ 2) / 128)

/-- The numbers of a tail: the weights, the level, the floor on the values, and the terms of the generating function. -/
structure Plan where (τ A q f a b μ : ℚ)
/-- A shell: the tilt `t`, the centre `c` and deviation `d` of the quadratic, a mixture for all values with its points from 0 on and a
bound on its mean, and the same for the largest value, from the end of the last shell on. -/
structure Shell where (t c d : ℚ) (all : Mix) (points : List ℚ) (M : ℚ) (top : Mix) (topPoints : List ℚ) (T : ℚ)

namespace Plan
variable (p : Plan) (S : Shell)
/-- `t (φ - q)`. -/
def expo {R : Type} [DivisionRing R] (g : R) : R := S.t * (p.τ * g + p.A * ((g - S.c) ^ 2 + S.d ^ 2) / (2 * S.d) - p.q)
/-- The end of the shell. -/
def _root_.Common.Spectrum.Shell.hi : ℚ := S.points.getLastD 0
def inner : Bool := decide (0 ≤ S.t ∧ 0 < S.d ∧ 0 ≤ p.A ∧ p.τ * S.d ≤ p.A * (S.c - p.f) ∧ S.points ≠ [] ∧ S.all.mass p.a p.b ≤ S.M) &&
  S.all.fits p.a p.b p.μ && covers S.all (p.expo S) 0 S.points
def outer (lo : ℚ) : Bool := decide (S.topPoints ≠ [] ∧ S.hi ≤ S.topPoints.getLastD lo ∧ S.top.mass p.a p.b ≤ S.T) &&
  S.top.fits p.a p.b p.μ && covers S.top (p.expo S) lo S.topPoints
/-- The later shells, and one exponential `last` past them. -/
def later (last : ℚ × ℚ) : ℚ → List Shell → Bool
  | lo, [] => decide (0 ≤ last.2 ∧ 0 ≤ p.μ) && Mix.fits [last] p.a p.b p.μ && cell [last] lo 0 lo 0
  | lo, S :: l => p.inner S && p.outer S lo && later last S.hi l
def beyond (last : ℚ × ℚ) : List Shell → ℚ
  | [] => 128 * Mix.mass [last] p.a p.b * 1 ^ 127
  | S :: l => 128 * S.T * S.M ^ 127 + beyond last l
/-- The whole check, for the bound `ε`. -/
def check (l : List Shell) (last : ℚ × ℚ) (ε : ℚ) : Bool :=
  p.inner S && p.later last S.hi l && decide (S.M ^ 128 + p.beyond last l ≤ ε)

variable {p S}
theorem expo_cast (x : ℚ) : p.expo S (x : ℝ) ≤ (p.expo S x : ℚ) := le_of_eq (by unfold expo; push_cast; rfl)

theorem inner_sound (h : p.inner S = true) : ConvexOn ℝ Set.univ (p.expo S : ℝ → ℝ) ∧ S.all.fits p.a p.b p.μ = true ∧
    S.all.mass p.a p.b ≤ S.M ∧ (∀ g : ℝ, 0 ≤ g → g ≤ S.hi → exp (p.expo S g) ≤ S.all.at g) ∧
    ∀ v : Fin 128 → ℝ, p.q < stat p.τ p.A (fun j => max (v j) p.f) → 1 ≤ ∏ j, exp (p.expo S (v j)) := by
  simp only [inner, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨t0, d0, A0, hf, ne, hM⟩, fit⟩, cov⟩ := h
  have t0 : (0 : ℝ) ≤ S.t := by exact_mod_cast t0
  have d0 : (0 : ℝ) < S.d := by exact_mod_cast d0
  have A0 : (0 : ℝ) ≤ p.A := by exact_mod_cast A0
  have hf : (p.τ : ℝ) * S.d ≤ p.A * (S.c - p.f) := by exact_mod_cast hf
  have k0 : 0 ≤ p.A / (2 * (S.d : ℝ)) := by positivity
  have cvx : ConvexOn ℝ Set.univ (p.expo S : ℝ → ℝ) := ⟨convex_univ, fun x _ y _ u w u0 w0 e => by
    obtain rfl : w = 1 - u := by linarith
    have := mul_nonneg t0 (mul_nonneg k0 (mul_nonneg (mul_nonneg u0 w0) (sq_nonneg (x - y))))
    simp only [expo, smul_eq_mul]
    rw [← sub_nonneg]
    exact this.trans_eq (by ring)⟩
  refine ⟨cvx, fit, hM, fun g g0 g1 => covers_sound cvx expo_cast _ _ cov g (by exact_mod_cast g0) g1 ne, fun v hv => ?_⟩
  rw [← exp_sum, one_le_exp_iff]
  set w := fun j => max (v j) (p.f : ℝ)
  have drop : ∀ j, p.expo S (w j) ≤ p.expo S (v j) := fun j => by
    rcases le_total (v j) p.f with e | e
    · have k1 : p.τ + p.A / (2 * (S.d : ℝ)) * (2 * (p.f - S.c)) ≤ 0 := by
        rw [show p.τ + p.A / (2 * (S.d : ℝ)) * (2 * (p.f - S.c)) = (p.τ * S.d - p.A * (S.c - p.f)) / S.d by field_simp; ring]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) d0.le
      have k2 := mul_nonneg k0 (sub_nonneg.2 e)
      have := mul_nonneg t0 (mul_nonneg (sub_nonneg.2 e) (by linarith : 0 ≤ p.A / (2 * (S.d : ℝ)) * (p.f - v j) -
        (p.τ + p.A / (2 * (S.d : ℝ)) * (2 * (p.f - S.c)))))
      simp only [w, max_eq_right e, expo]
      rw [← sub_nonneg]
      exact this.trans_eq (by ring)
    · simp only [w, max_eq_left e, le_refl]
  refine le_trans ?_ (sum_le_sum fun j _ => drop j)
  set m := (∑ j, w j) / 128 with hm
  set V := (∑ j, (w j - m) ^ 2) / 128 with hV
  have V0 : 0 ≤ V := by positivity
  have amgm : √V * (2 * S.d) ≤ V + S.d ^ 2 := by nlinarith [sq_nonneg (√V - S.d), sq_sqrt V0]
  have shift : ∑ j, (w j - S.c) ^ 2 = 128 * V + 128 * (m - S.c) ^ 2 := by
    have e : ∀ j, (w j - S.c) ^ 2 = (w j - m) ^ 2 + 2 * (m - S.c) * w j + (S.c ^ 2 - m ^ 2) := fun j => by ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hV, show ∑ j, w j = 128 * m by rw [hm]; ring]; push_cast; ring
  have e : ∑ j, p.expo S (w j) = S.t * (128 * (p.τ * m + p.A / (2 * S.d) * (V + (m - S.c) ^ 2 + S.d ^ 2) - p.q)) := by
    have e : ∀ j, p.expo S (w j) = S.t * p.τ * w j + S.t * (p.A / (2 * S.d)) * (w j - S.c) ^ 2 +
      S.t * (p.A / (2 * S.d) * S.d ^ 2 - p.q) := fun j => by unfold expo; ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [shift, show ∑ j, w j = 128 * m by rw [hm]; ring]; push_cast; ring
  have k3 : p.A * √V ≤ p.A / (2 * (S.d : ℝ)) * (V + (m - S.c) ^ 2 + S.d ^ 2) :=
    (show p.A * √V = p.A / (2 * (S.d : ℝ)) * (√V * (2 * S.d)) by field_simp).trans_le
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (m - S.c)]) k0)
  have hv : (p.q : ℝ) < p.τ * m + p.A * √V := hv
  rw [e]
  exact mul_nonneg t0 (by linarith)

variable (h : Mgf P s p.a p.b p.μ C) (s0 : ∀ x ∈ P.support, ∀ j, 0 ≤ s x j)
include h s0
theorem later_sound (last : ℚ × ℚ) : ∀ (l : List Shell) (lo : ℚ), p.later last lo l = true →
    mean P (fun x => ind (p.q < stat p.τ p.A (fun j => max (s x j) p.f) ∧ ∃ i, lo ≤ s x i)) ≤ C * .ofReal (p.beyond last l) ∧
      0 ≤ p.beyond last l
  | [], lo, hc => by
    simp only [later, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨l0, μ0⟩, fit⟩, c⟩ := hc
    have m0 : 0 ≤ Mix.mass [last] p.a p.b := by exact_mod_cast Mix.mass_nonneg fit
    refine ⟨h.one_apart (all := [(1, 0)]) (M := 1) (by simp [Mix.fits, μ0]) fit (by simp [Mix.mass]) le_rfl ?_, by
      unfold beyond; positivity⟩
    rintro x - ⟨-, i, hi⟩
    refine ⟨i, ?_⟩
    have c := cell_sound c le_rfl zero_le_one
    have c0 := (Mix.fits_at fit ⟨0, Nat.one_pos⟩).1
    simp only [apply_update (fun j (m : Mix) => m.at (s x j))]
    rw [prod_update_of_mem (mem_univ i), prod_eq_one (by simp [Mix.at]), mul_one]
    simp [Mix.at] at c c0 ⊢
    have c0 : (0 : ℝ) ≤ last.1 := by exact_mod_cast c0
    have l0 : (0 : ℝ) ≤ last.2 := by exact_mod_cast l0
    exact c.trans (by gcongr)
  | S :: l, lo, hc => by
    simp only [later, outer, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hi, ⟨⟨ne, reach, hT⟩, fit⟩, cov⟩, hl⟩ := hc
    obtain ⟨cvx, fit', hM, under, one⟩ := inner_sound hi
    obtain ⟨ih, b0⟩ := later_sound last l S.hi hl
    have M0 : 0 ≤ S.M := le_trans (by exact_mod_cast Mix.mass_nonneg fit') hM
    have T0 : 0 ≤ S.T := le_trans (by exact_mod_cast Mix.mass_nonneg fit) hT
    have k := h.one_apart fit' fit hM hT (E := fun x => (p.q < stat p.τ p.A (fun j => max (s x j) p.f) ∧ ∃ i, lo ≤ s x i) ∧
      ∀ j, s x j ≤ S.hi) fun x hx ⟨⟨e, i, hi⟩, below⟩ => ⟨i, (one _ e).trans (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j _ => by
        rcases eq_or_ne j i with rfl | e
        · rw [update_self]
          exact covers_sound cvx expo_cast _ _ cov _ hi ((below j).trans (by exact_mod_cast reach)) ne
        · rw [update_of_ne e]; exact under _ (s0 x hx j) (below j))⟩
    refine ⟨?_, by unfold beyond; positivity⟩
    rw [beyond, Rat.cast_add, ENNReal.ofReal_add (by positivity) (by exact_mod_cast b0), mul_add]
    refine le_trans ?_ (add_le_add k ih)
    rw [← mean_add]
    refine mean_mono _ fun x _ => ?_
    by_cases below : ∀ j, s x j ≤ S.hi
    · exact le_add_right (ind_mono fun e => ⟨e, below⟩)
    · obtain ⟨j, hj⟩ := not_forall.1 below
      exact le_add_left (ind_mono fun e => ⟨e.1, j, (not_le.1 hj).le⟩)

/-- **The tail.** A certificate that checks bounds the chance that the sum passes the level `q`. -/
theorem tail {l : List Shell} {last : ℚ × ℚ} {ε : ℚ} (hc : p.check S l last ε = true) :
    mean P (fun x => ind (p.q < stat p.τ p.A fun j => max (s x j) p.f)) ≤ C * .ofReal ε := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hi, hl⟩, hε⟩ := hc
  obtain ⟨-, fit, hM, under, one⟩ := inner_sound hi
  obtain ⟨ih, b0⟩ := later_sound h s0 last l S.hi hl
  have m0 := Mix.mass_nonneg fit
  have hM : (S.all.mass p.a p.b : ℝ) ≤ S.M := by exact_mod_cast hM
  have k := (h.mixes (fun _ => S.all) fun _ => fit).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (show _ ≤ (S.M : ℝ) ^ 128 by rw [prod_const, card_univ, Fintype.card_fin]; exact pow_le_pow_left₀ m0 hM _)) C)
  refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 hε)) C)
  rw [Rat.cast_add, Rat.cast_pow, ENNReal.ofReal_add (by positivity) (by exact_mod_cast b0), mul_add]
  refine le_trans ?_ (add_le_add k ih)
  rw [← mean_add]
  refine mean_mono _ fun x hx => ?_
  by_cases below : ∀ j, s x j ≤ S.hi
  · refine le_add_right ?_
    unfold ind; split_ifs with e
    · exact ENNReal.one_le_ofReal.2 ((one _ e).trans (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j _ => under _ (s0 x hx j) (below j)))
    · exact zero_le
  · obtain ⟨j, hj⟩ := not_forall.1 below
    exact le_add_left (ind_mono fun e => ⟨e, j, (not_le.1 hj).le⟩)
end Plan

/-- Points from `x` on, by runs of equal steps. -/
def steps : ℚ → List (ℕ × ℚ) → List ℚ
  | _, [] => []
  | x, (n, w) :: l => ((List.range n).map fun i => x + (i + 1 : ℕ) * w) ++ steps (x + n * w) l
end Common.Spectrum
