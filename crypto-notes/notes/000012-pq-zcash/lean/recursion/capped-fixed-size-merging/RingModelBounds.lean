import Mathlib
import GaussianPlaceSteps
set_option linter.unusedSectionVars false
section
open Finset Real
namespace Walk
noncomputable def cap (k : ℕ) (c s : ℝ) : ℝ := min 1 ((c / s)^k)
noncomputable def pot (k : ℕ) (r : ℝ) {u : ℕ} (a : Fin u → ℝ) : ℝ := cap k (2 * r^2) (r^2 + ∑ j, a j ^ 2)
theorem pot_le (k : ℕ) (r : ℝ) {u : ℕ} (a : Fin u → ℝ) : pot k r a ≤ 1 := min_le_left _ _

theorem pot_one (k : ℕ) (r : ℝ) (hr : 0 < r) {u : ℕ} (a : Fin u → ℝ) (h : ∑ j, a j ^ 2 ≤ r^2) : pot k r a = 1 := by
  refine min_eq_left (one_le_pow₀ ?_)
  rw [le_div_iff₀ (by positivity)]; linarith

theorem pot_shift (k : ℕ) (r b : ℝ) (hr : 0 < r) (hb : 0 ≤ b) {u : ℕ} (a a' e : Fin u → ℝ)
    (h0 : ∀ j, 0 ≤ a' j) (h : ∀ j, a' j ≤ a j + e j) (he : ∑ j, e j ^ 2 ≤ b^2) :
    pot k r a ≤ pot k (r + b) a' := by
  set x := √(∑ j, a j ^ 2) with hx
  have x0 : 0 ≤ x := sqrt_nonneg _
  have x2 : ∑ j, a j ^ 2 = x^2 := (sq_sqrt (by positivity)).symm
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ a e
  have eb : √(∑ j, e j ^ 2) ≤ b := sqrt_le_iff.2 ⟨hb, he⟩
  have s : ∑ j, a' j ^ 2 ≤ (x + b)^2 := by
    have : ∑ j, a' j ^ 2 ≤ ∑ j, (a j ^ 2 + 2 * (a j * e j) + e j ^ 2) :=
      sum_le_sum fun j _ => (pow_le_pow_left₀ (h0 j) (h j) 2).trans (le_of_eq (by ring))
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, x2] at this
    nlinarith [mul_le_mul_of_nonneg_left eb x0]
  rcases le_total x r with c | c
  · rw [pot_one k (r + b) (by linarith) a' (s.trans (by gcongr))]; exact pot_le _ _ _
  · refine min_le_min le_rfl (pow_le_pow_left₀ (by positivity) ?_ k)
    rw [x2, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (r * (x + b))^2 ≤ ((r + b) * x)^2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    nlinarith [mul_le_mul_of_nonneg_left s (sq_nonneg r)]

/-- 2^k G_r(R/2) -/
noncomputable def far (k : ℕ) (r R : ℝ) : ℝ := (2 * r^2 / (r^2 + (R / 2)^2))^k
theorem pot_far (k : ℕ) (r r0 R : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hR : 0 ≤ R) {u : ℕ} (a : Fin u → ℝ) (j : Fin u)
    (h : R / 2 ≤ a j) : pot k r a ≤ far k r0 R := by
  refine (min_le_right _ _).trans (pow_le_pow_left₀ (by positivity) ?_ k)
  have p : 0 < r0 := by linarith
  have s : (R / 2)^2 ≤ ∑ j, a j ^ 2 :=
    (pow_le_pow_left₀ (by linarith) h 2).trans (single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
  have r2 : r^2 ≤ r0^2 := by gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul r2 s (sq_nonneg _) (sq_nonneg _)]

end Walk
end

namespace RingWalk
open Finset Polynomial
section alg
variable {d : ℕ} [NeZero d]
def rot {A : Type*} [CommRing A] (b : Fin d → A) (i k : Fin d) : A := if k ≤ i then b (i - k) else - b (i - k)
/-- product in A[X]/(X^d+1) on coefficient vectors (see evd_mul) -/
def nmul {A : Type*} [CommRing A] (a b : Fin d → A) (i : Fin d) : A := ∑ k, a k * rot b i k
def evd {S : Type*} [CommRing S] (ζ : S) (c : Fin d → ℤ) : S := ∑ i, (c i : S) * ζ^(i:ℕ)
theorem evd_add {S : Type*} [CommRing S] (ζ : S) (a b : Fin d → ℤ) : evd ζ (a + b) = evd ζ a + evd ζ b := by
  simp [evd, add_mul, sum_add_distrib]
theorem evd_sum {S : Type*} [CommRing S] (ζ : S) {t : ℕ} (a : Fin t → Fin d → ℤ) : evd ζ (∑ l, a l) = ∑ l, evd ζ (a l) := by
  simp only [evd, Finset.sum_apply, Int.cast_sum, sum_mul]; rw [sum_comm]
theorem evd_mul {S : Type*} [CommRing S] (ζ : S) (a b : Fin d → ℤ) : ζ^d + 1 ∣ evd ζ a * evd ζ b - evd ζ (nmul a b) := by
  simp only [evd, nmul, Int.cast_sum, sum_mul]
  rw [sum_comm (f := fun i k : Fin d => ((a k * rot b i k : ℤ) : S) * ζ^(i:ℕ)), ← sum_sub_distrib]
  refine dvd_sum fun k _ => ?_
  rw [← (Equiv.subRight k).sum_comp, mul_sum, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  simp only [rot, Equiv.subRight_apply]
  split_ifs with h
  · have : (i:ℕ) = k + (i - k : Fin d) := by rw [Fin.sub_val_of_le h]; have : (k:ℕ) ≤ i := h; omega
    conv_rhs => enter [2, 2]; rw [this, pow_add]
    exact ⟨0, by push_cast; ring⟩
  · have : (k:ℕ) + (i - k : Fin d) = d + i := by
      rw [Fin.coe_sub_iff_lt.2 (not_le.1 h)]; have := k.2; omega
    refine ⟨a k * b (i - k) * ζ^(i:ℕ), ?_⟩
    have e : ζ^(k:ℕ) * ζ^((i - k : Fin d):ℕ) = ζ^d * ζ^(i:ℕ) := by rw [← pow_add, ← pow_add, this]
    push_cast; linear_combination (a k * b (i - k) : S) * e
theorem rot_sq (b : Fin d → ℤ) (i : Fin d) : ∑ k, ((rot b i k : ℤ) : ℝ)^2 = ∑ k, (b k : ℝ)^2 := by
  rw [← (Equiv.subLeft i).sum_comp fun k => (b k : ℝ)^2]
  exact sum_congr rfl fun k _ => by unfold rot; split_ifs <;> simp

noncomputable def root (v : Fin d) : ℂ := Complex.exp (Real.pi * Complex.I / d) ^ (2 * (v:ℕ) + 1)
theorem root_pow (v : Fin d) : root v ^ d = -1 := by
  have : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [root, pow_right_comm, ← Complex.exp_nat_mul, mul_div_cancel₀ _ this, Complex.exp_pi_mul_I, pow_succ, pow_mul]; simp
theorem parseval (b : Fin d → ℤ) : ∑ v : Fin d, ‖evd (root v) b‖^2 = d * ∑ i, (b i : ℝ)^2 := by
  have d0 := NeZero.ne d
  set w := Complex.exp (Real.pi * Complex.I / d) with hw
  have w0 : w ≠ 0 := Complex.exp_ne_zero _
  have cw : (starRingEnd ℂ) w = w⁻¹ := by rw [hw, ← Complex.exp_conj, ← Complex.exp_neg]; simp [neg_div]
  have pr : IsPrimitiveRoot (w^2) d := by
    have := Complex.isPrimitiveRoot_exp d d0
    rwa [hw, ← Complex.exp_nat_mul, show ((2:ℕ):ℂ) * (Real.pi * Complex.I / d) = 2 * Real.pi * Complex.I / d by push_cast; ring]
  have o : ∀ i k : Fin d, ∑ v : Fin d, root v ^ (i:ℕ) * (starRingEnd ℂ) (root v ^ (k:ℕ)) = if i = k then (d:ℂ) else 0 := by
    intro i k
    have e : ∀ v : Fin d, root v ^ (i:ℕ) * (starRingEnd ℂ) (root v ^ (k:ℕ)) = (w^(i:ℕ) / w^(k:ℕ)) * ((w^2)^(i:ℕ) / (w^2)^(k:ℕ))^(v:ℕ) := by
      intro v; rw [root, ← hw]; simp only [map_pow, cw, div_eq_mul_inv, ← inv_pow]; ring
    simp only [e, ← mul_sum]
    split_ifs with h
    · subst h; simp [w0]
    · rw [Fin.sum_univ_eq_sum_range (fun v => ((w^2)^(i:ℕ) / (w^2)^(k:ℕ))^v), geom_sum_eq, div_pow, pow_right_comm _ _ d, pow_right_comm _ (k:ℕ) d, pr.pow_eq_one]
      · simp
      · intro c
        exact h (Fin.ext (pr.pow_inj i.2 k.2 (eq_of_div_eq_one c)))
  have : ∑ v : Fin d, evd (root v) b * (starRingEnd ℂ) (evd (root v) b) = d * ∑ i, (b i : ℂ)^2 := by
    simp only [evd, map_sum, sum_mul_sum, map_mul, map_intCast, mul_mul_mul_comm _ (root _ ^ _)]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; simp only [← mul_sum, o]; simp; ring
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
  exact_mod_cast this
/-- all places ≤ R -/
def Pl (R : ℝ) (b : Fin d → ℤ) : Prop := ∀ v : Fin d, ‖evd (root v) b‖ ≤ R
theorem l2_le (R : ℝ) (b : Fin d → ℤ) (h : Pl R b) : ∑ i, (b i : ℝ)^2 ≤ R^2 := by
  have d0 : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  refine le_of_mul_le_mul_left ?_ d0
  rw [← parseval]
  exact (sum_le_sum fun v _ => pow_le_pow_left₀ (norm_nonneg _) (h v) 2).trans (by simp)
theorem coef_le (R : ℝ) (b : Fin d → ℤ) (h : Pl R b) (i : Fin d) : |(b i : ℝ)| ≤ R :=
  abs_le_of_sq_le_sq ((single_le_sum (f := fun i => (b i : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans (l2_le R b h))
    ((norm_nonneg _).trans (h i))
end alg
theorem cent (q : ℕ) [NeZero q] (x : ZMod q) (n : ℤ) (h : (n : ZMod q) = x) (b : |(n:ℝ)| < q / 2) : x.valMinAbs = n := by
  rw [ZMod.valMinAbs_spec]
  have : ((|n| * 2 : ℤ) : ℝ) < ((q:ℤ):ℝ) := by push_cast; linarith
  have : |n| * 2 < q := by exact_mod_cast this
  refine ⟨h.symm, ?_, ?_⟩ <;> cases abs_cases n <;> omega
theorem cent_tri (q : ℕ) [NeZero q] (x : ZMod q) (n : ℤ) : |(x.valMinAbs : ℝ)| ≤ |((x + n).valMinAbs : ℝ)| + |(n:ℝ)| := by
  have a := (ZMod.natAbs_min_of_le_div_two q x.valMinAbs ((x + n).valMinAbs - n) (by simp) (ZMod.natAbs_valMinAbs_le x))
  have : |x.valMinAbs| ≤ |(x + n).valMinAbs| + |n| := by simp only [Int.abs_eq_natAbs]; omega
  exact_mod_cast this
theorem two_pow (e : ℕ) : (X^(2^e) + 1 : (ZMod 2)[X]) = (X - C 1)^(2^e) := by
  rw [sub_pow_char_pow, C_1, one_pow, CharTwo.sub_eq_add]

open MeasureTheory IntegerGaussian GaussianCoinWalk Real
open Walk (far)
variable {a : ℝ} {μ : Measure ℤ} [IsProbabilityMeasure μ]
theorem tailF (hμ : IsDG a μ) (ha : 0 < a) (h1 : eps a < 1) {ι : Type} [Fintype ι] (η : ι → ℝ) (V T : ℝ) (hV : 0 < V) (hv : (∑ k, η k ^ 2) / (π * a) ≤ V) (hT : 0 ≤ T) :
    ∫ ω, (if T < ∑ k, (ω k : ℝ) * η k then (1:ℝ) else 0) ∂(Measure.pi fun _ : ι => μ) ≤ exp (-(T^2 / V)) := by
  have := pi_pos
  set l := 2 * T / V with hl
  have o := fun k => int_w hμ (fun n => l * (n * η k)) (l^2 * (η k ^ 2 / (π * a)) / 4) a (l * η k / (2 * π * a)) ha h1
    fun n => by field_simp; ring
  have i : Integrable (fun ω : ι → ℤ => ∏ k, exp (l * (ω k * η k))) (Measure.pi fun _ : ι => μ) := Integrable.fintype_prod fun k => (o k).1
  have b : ∫ ω, ∏ k, exp (l * (ω k * η k)) ∂(Measure.pi fun _ : ι => μ) ≤ exp (l^2 * ((∑ k, η k ^ 2) / (π * a)) / 4) := by
    rw [integral_fintype_prod_eq_prod (fun k (n : ℤ) => exp (l * (n * η k)))]
    simp only [Finset.sum_div, Finset.mul_sum, exp_sum]
    refine Finset.prod_le_prod₀ (fun k _ => integral_nonneg fun _ => (exp_pos _).le) fun k _ => ?_
    rw [(o k).2]
    refine mul_le_of_le_one_right (exp_pos _).le ((div_le_one (Z0_pos a ha)).2 (le_of_mul_le_mul_left ?_ (sqrt_pos.2 ha)))
    linarith [Z0 a ha, (abs_le.1 (smooth a (l * η k / (2 * π * a)) ha)).2]
  refine (integral_mono_of_nonneg (.of_forall fun ω => by positivity) (i.const_mul (exp (-(l * T)))) (.of_forall fun ω => ?_)).trans ?_
  · simp only [← exp_sum, ← exp_add, ← Finset.mul_sum]
    split_ifs with c
    · have : 0 ≤ l := by positivity
      exact one_le_exp (by nlinarith)
    · positivity
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    have : -(T^2 / V) = -(l * T) + l^2 * V / 4 := by rw [hl]; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg l)]

variable {m u t q : ℕ} [NeZero (m+m)] [NeZero q]
abbrev Ix (u t d : ℕ) := Fin u × Fin t × Fin d
noncomputable abbrev Fl (μ : Measure ℤ) (u t d : ℕ) : Measure (Ix u t d → ℤ) := Measure.pi fun _ => μ
def zI {d : ℕ} [NeZero d] (H : Fin t → Fin d → ℤ) (ρ : Ix u t d → ℤ) (j : Fin u) : Fin d → ℤ := ∑ l, nmul (fun i => ρ (j, l, i)) (H l)

theorem tailsF (hμ : IsDG a μ) (ha : 0 < a) (h1 : eps a < 1) {d : ℕ} [NeZero d] (H : Fin t → Fin d → ℤ) (R V T : ℝ) (hH : ∀ l, Pl R (H l))
    (hV : 0 < V) (hv : t * R^2 / (π * a) ≤ V) (hT : 0 ≤ T) :
    ∫ ρ, (if ∀ j i, |(zI H ρ j i : ℝ)| ≤ T then (0:ℝ) else 1) ∂Fl μ u t d ≤ 2 * u * d * exp (-(T^2 / V)) := by
  have := pi_pos
  let c : (Fin u × Fin d) × Bool → Ix u t d → ℝ := fun p x =>
    if x.1 = p.1.1 then (if p.2 then 1 else -1) * (rot (H x.2.1) p.1.2 x.2.2 : ℤ) else 0
  have e : ∀ p (ρ : Ix u t d → ℤ), ∑ x, (ρ x : ℝ) * c p x = (if p.2 then 1 else -1) * (zI H ρ p.1.1 p.1.2 : ℝ) := fun p ρ => by
    rw [Fintype.sum_prod_type, sum_eq_single p.1.1 (fun b _ h => by simp [c, h]) (by simp), Fintype.sum_prod_type]
    simp only [c, zI, nmul, Finset.sum_apply, Int.cast_sum, Int.cast_mul, mul_sum, ite_true, mul_left_comm]
  have v : ∀ p, (∑ x, c p x ^ 2) / (π * a) ≤ V := fun p => by
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hv
    rw [Fintype.sum_prod_type, sum_eq_single p.1.1 (fun b _ h => by simp [c, h]) (by simp), Fintype.sum_prod_type]
    refine (sum_le_sum (g := fun _ => R^2) fun l _ => le_trans (le_of_eq ?_) (l2_le R _ (hH l))).trans (by simp)
    rw [← rot_sq _ p.1.2]
    exact sum_congr rfl fun k _ => by cases h : p.2 <;> simp [c, h]
  have i : ∀ p, Integrable (fun ρ : Ix u t d → ℤ => if T < ∑ x, (ρ x : ℝ) * c p x then (1:ℝ) else 0) (Fl μ u t d) :=
    fun p => bdd _ _ fun _ => by split_ifs <;> simp
  refine (integral_mono_of_nonneg (.of_forall fun ω => by positivity)
    (integrable_finsetSum univ fun p _ => i p) (.of_forall fun ρ => ?_)).trans ?_
  · simp only []
    split_ifs with h
    · positivity
    · push Not at h
      obtain ⟨j, k, h⟩ := h
      obtain ⟨b, hb⟩ : ∃ b, T < ∑ x, (ρ x : ℝ) * c ((j, k), b) x := by
        rcases lt_abs.1 h with h | h
        · exact ⟨true, by rw [e]; simpa using h⟩
        · exact ⟨false, by rw [e]; simpa using h⟩
      exact le_trans (le_of_eq (ite_eq_left hb).symm) (single_le_sum (f := fun p => if T < ∑ x, (ρ x : ℝ) * c p x then (1:ℝ) else 0)
        (fun _ _ => by positivity) (mem_univ ((j, k), b)))
  · rw [integral_finsetSum _ fun p _ => i p]
    exact (sum_le_sum fun p _ => tailF hμ ha h1 (c p) V T hV (v p) hT).trans (le_of_eq (by simp; ring))

def pr (ρ : Ix u t (m+m) → ℤ) : Fin u → Fin (t * m) → ℤ × ℤ := fun j p =>
  (ρ (j, (finProdFinEquiv.symm p).1, Fin.castAdd m (finProdFinEquiv.symm p).2), ρ (j, (finProdFinEquiv.symm p).1, Fin.natAdd m (finProdFinEquiv.symm p).2))
theorem pr_map : (Fl μ u t (m+m)).map pr = Qut μ u (t * m) := by
  refine Measure.ext_of_singleton fun x => ?_
  let y : Ix u t (m+m) → ℤ := fun p => Fin.addCases (fun i => (x p.1 (finProdFinEquiv (p.2.1, i))).1) (fun i => (x p.1 (finProdFinEquiv (p.2.1, i))).2) p.2.2
  have : pr ⁻¹' {x} = {y} := by
    ext ρ; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl; ext ⟨j, l, i⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [y, pr, Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply]
    · rintro rfl; ext j p <;> simp only [y, pr, Fin.addCases_left, Fin.addCases_right, Prod.mk.eta, Equiv.apply_symm_apply]
  rw [Measure.map_apply Measurable.of_discrete (.of_discrete), this]
  simp only [Measure.pi_singleton, Fintype.prod_prod_type, Fin.prod_univ_add, y, Fin.addCases_left, Fin.addCases_right]
  refine prod_congr rfl fun j _ => ?_
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun l _ => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [← Measure.prod_prod, Set.singleton_prod_singleton]

theorem placeF (hμ : IsDG a μ) (ha : 0 < a) (X ε δ : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) (hX : 3 ≤ m * X)
    (k : ℕ) (hu : k + 2 ≤ u) (hδ : 2^(k+1) * (1 / (1 + m * X))^u ≤ δ / 4) (hδ1 : δ ≤ 1)
    (r : ℝ) (hr : 0 < r) (ζ : ℂ) (hζ : ζ^(m+m) = -1) (H : Fin t → Fin (m+m) → ℤ) (Y : Fin u → Fin (m+m) → ℤ) :
    1 - potC (k+1) r (fun j => evd ζ (Y j)) ≤ (1 + δ) * (1 - ∫ ρ, potC (k+1) r (fun j => evd ζ (Y j + zI H ρ j)) ∂Fl μ u t (m+m)) +
      2 * ((1 + ε)^(2 * (t * m) * u) - 1) := by
  wlog h : ζ^m = Complex.I generalizing ζ
  · have c : (ζ^m - Complex.I) * (ζ^m + Complex.I) = 0 := by rw [pow_add] at hζ; linear_combination hζ - Complex.I_mul_I
    have c := eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 c).resolve_left (sub_ne_zero.2 h))
    have n : ∀ b : Fin (m+m) → ℤ, ‖evd ((starRingEnd ℂ) ζ) b‖ = ‖evd ζ b‖ := fun b => by
      rw [← Complex.norm_conj (evd ζ b)]; simp [evd]
    simpa only [potC, n] using this ((starRingEnd ℂ) ζ) (by rw [← map_pow, hζ]; simp) (by rw [← map_pow, c]; simp)
  have := place hμ ha X ε δ hε h1 hX k hu hδ hδ1 r hr ζ h (fun l => evd ζ (H l)) (fun j => evd ζ (Y j))
  rw [← pr_map, integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable] at this
  convert this using 7 with ρ
  ext j
  rw [evd_add, zI, evd_sum]; congr 1
  refine sum_congr rfl fun l _ => ?_
  have := evd_mul ζ (fun i => ρ (j, l, i)) (H l)
  rw [hζ, neg_add_cancel, zero_dvd_iff, sub_eq_zero] at this
  rw [← this]; congr 1
  simp only [evd, ev, pr, Fin.sum_univ_add, Equiv.symm_apply_apply, sum_add_distrib, Fin.val_castAdd, Fin.val_natAdd]

theorem pl_evd {d : ℕ} (c : Fin d → ℤ) : pl c = evd X c := by
  simp [pl, evd, ← C_mul_X_pow_eq_monomial]
/-- min(d, ord_(1-X) Y), read mod 2 -/
noncomputable def ord {d : ℕ} (Y : Fin u → Fin d → ℤ) : ℕ := ordc d fun j => pl (Y j)
theorem ordc_congr {d : ℕ} (A B : Fin u → F) (h : ∀ j, (X - C 1)^d ∣ A j - B j) : ordc d A = ordc d B := by
  classical
  have : ∀ (A B : Fin u → F), (∀ j, (X - C 1)^d ∣ A j - B j) → ordc d A ≤ ordc d B := fun A B h => by
    have dv : Dv A (ordc d A) := Nat.findGreatest_spec (P := Dv _) (Nat.zero_le _) fun _ => by simp
    have ld : ordc d A ≤ d := Nat.findGreatest_le d
    exact Nat.le_findGreatest ld fun j => (dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ ld).trans (h j))).1 (dv j)
  exact le_antisymm (this A B h) (this B A fun j => dvd_sub_comm.1 (h j))
theorem pl_two {d : ℕ} (c : Fin d → ℤ) : pl (2 * c) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have : (((2 * c) i : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨c i, rfl⟩
  rw [this, map_zero]

noncomputable def gI {d : ℕ} [NeZero d] (κ : ℕ) (r C : ℝ) (Y : Fin u → Fin d → ℤ) : ℝ :=
  min (univ.inf' univ_nonempty fun v : Fin d => potC κ r fun j => evd (root v) (Y j)) (C * (1/2)^(d - ord Y))
/-- [2y]_q -/
def dbl {d n : ℕ} (y : Fin n → Fin d → ZMod q) : Fin n → Fin d → ℤ := fun j i => (2 * y j i).valMinAbs
/-- g = min(1, 2^κ min_v G_r(Y_v), C 2^-k), Y = [2y]_q, k = d - min(d, ord Y) -/
noncomputable def gR {d : ℕ} [NeZero d] (κ : ℕ) (r C : ℝ) (y : Fin u → Fin d → ZMod q) : ℝ := gI κ r C (dbl y)
/-- y + ρ η in R'_q -/
def stepR {d : ℕ} [NeZero d] (y : Fin u → Fin d → ZMod q) (η : Fin t → Fin d → ZMod q) (ρ : Ix u t d → ℤ) :
    Fin u → Fin d → ZMod q := fun j => y j + ∑ l, nmul (fun i => (ρ (j, l, i) : ZMod q)) (η l)
def cst (q : ℕ) {d : ℕ} (ξ : Fin u → Fin d → ℤ) : Fin u → Fin d → ZMod q := fun j i => ξ j i

theorem gI_le {d : ℕ} [NeZero d] (κ : ℕ) (r C : ℝ) (Y : Fin u → Fin d → ℤ) (v : Fin d) : gI κ r C Y ≤ potC κ r fun j => evd (root v) (Y j) :=
  (min_le_left _ _).trans (inf'_le _ (mem_univ v))
theorem gI_mem {d : ℕ} [NeZero d] (κ : ℕ) (r C : ℝ) (hC : 0 ≤ C) (Y : Fin u → Fin d → ℤ) : 0 ≤ gI κ r C Y ∧ gI κ r C Y ≤ 1 :=
  ⟨le_min (le_inf' _ _ fun _ _ => le_min zero_le_one (by positivity)) (by positivity), (gI_le _ _ _ _ 0).trans (min_le_left _ _)⟩
theorem gI_far {d : ℕ} [NeZero d] (κ : ℕ) (r r0 R1 C : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hR : 0 ≤ R1) (Y : Fin u → Fin d → ℤ) (j : Fin u)
    (h : ¬ Pl R1 (Y j)) : gI κ r C Y ≤ far κ r0 (2 * R1) := by
  obtain ⟨v, hv⟩ := not_forall.1 h
  exact (gI_le _ _ _ _ v).trans (Walk.pot_far κ r r0 _ hr h0 (by linarith) (fun j => ‖evd (root v) (Y j)‖) j (by linarith [not_le.1 hv]))
theorem colb (B : ℝ) (x : Fin u → ℂ) (h : ∀ j, ‖x j‖ ≤ B) : ∑ j, ‖x j‖^2 ≤ (√u * B)^2 := by
  rw [mul_pow, sq_sqrt (by positivity)]
  exact (sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2).trans (by simp)
theorem two_mul_stepR {d : ℕ} [NeZero d] (y : Fin u → Fin d → ZMod q) (η : Fin t → Fin d → ZMod q) (ρ : Ix u t d → ℤ) (j i) :
    2 * stepR y η ρ j i = 2 * y j i + (zI (dbl η) ρ j i : ℤ) := by
  simp only [stepR, zI, nmul, Pi.add_apply, Finset.sum_apply, mul_add, mul_sum, Int.cast_sum, Int.cast_mul]
  congr 1
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  unfold rot dbl; split_ifs <;> simp <;> ring

/-- **ring_const_good** (B bounds the places of 2ξ) -/
theorem ring_const_good {d : ℕ} [NeZero d] (κ : ℕ) (r C B : ℝ) (hr : 0 < r) (hB : 0 ≤ B) (h : √u * B ≤ r) (hC : 1 ≤ C) (hq : B < q / 2)
    (ξ : Fin u → Fin d → ℤ) (hξ : ∀ j, Pl B (2 * ξ j)) : gR κ r C (cst q ξ) = 1 := by
  classical
  have e : dbl (cst q ξ) = fun j => 2 * ξ j := by
    ext j i; exact cent q _ _ (by simp [cst]) ((coef_le B _ (hξ j) i).trans_lt hq)
  refine le_antisymm (gI_mem _ _ _ (by linarith) _).2 ?_
  rw [gR, e]
  refine le_min (le_inf' _ _ fun v _ => (Walk.pot_one κ r hr (fun j => ‖evd (root v) (2 * ξ j)‖)
    ((colb B _ fun j => hξ j v).trans (by gcongr))).ge) ?_
  have : d ≤ ord fun j => 2 * ξ j := Nat.le_findGreatest le_rfl fun j => by simp only [pl_two]; exact dvd_zero _
  rw [Nat.sub_eq_zero_of_le this]; simpa using hC

/-- **ring_tail_bound**: d = m+m = 2^e, any q; s = a^(-1/2) ≥ √(1+X) η_ε(Z), X ≥ 3; c = 1+P/(1-2P). -/
theorem ring_tail_bound (hμ : IsDG a μ) (ha : 0 < a) (e : ℕ) (he : m + m = 2^e) (X ε δ : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) (hX : 3 ≤ X)
    (k : ℕ) (hu : k + 2 ≤ u) (hδ : 2^(k+1) * (1 / (1 + m * X))^u ≤ δ / 4) (hδ1 : δ ≤ 1)
    (P : ℝ) (hP : P = ((1 + ε) / 2)^u) (h2 : 2 * P < 1)
    (r r0 R R1 B T V C : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hR : 0 ≤ R1) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : B ≤ T)
    (hq : 2 * T + R1 < q / 2) (hV : 0 < V) (hV' : t * R^2 / (π * a) ≤ V) (hfar : far (k+1) r0 (2 * R1) ≤ δ / 2)
    (y : Fin u → Fin (m+m) → ZMod q) (ξ : Fin u → Fin (m+m) → ℤ) (η : Fin t → Fin (m+m) → ZMod q)
    (hη : ∀ l, Pl R (dbl η l)) (hξ : ∀ j, Pl B (2 * ξ j)) :
    1 - gR (k+1) (r + √u * B) ((1 + P / (1 - 2 * P)) * C) (y + cst q ξ) ≤
      (1 + δ) * (1 - ∫ ρ, gR (k+1) r C (stepR y η ρ) ∂Fl μ u t (m+m)) +
      (2 * ((1 + ε)^(2 * (t * m) * u) - 1) + 4 * u * (m + m : ℕ) * exp (-(T^2 / V))) := by
  have ε0 : 0 ≤ ε := (eps_nn _).trans hε
  have K1 : 1 ≤ (1 + ε)^(2 * (t * m) * u) := one_le_pow₀ (by linarith)
  have f0 : 0 ≤ far (k+1) r0 (2 * R1) := by unfold far; positivity
  have m1 : (1:ℝ) ≤ m := by have := NeZero.ne (m+m); exact_mod_cast (by omega : 1 ≤ m)
  have c0 : 0 ≤ (1 + P / (1 - 2 * P)) * C := by
    have : 0 ≤ P := by rw [hP]; positivity
    have : 0 < 1 - 2 * P := by linarith
    positivity
  have tl := tailsF (u := u) hμ ha (((eps_mono ha (by nlinarith)).trans hε).trans_lt h1) (dbl η) R V T hη hV hV' (hB.trans hT)
  have τ0 : 0 ≤ 2 * u * (m + m : ℕ) * exp (-(T^2 / V)) := by positivity
  have ig := bdd (Fl μ u t (m+m)) (fun ρ => gR (k+1) r C (stepR y η ρ)) fun _ => gI_mem _ _ _ hC _
  have E1 : ∫ ρ, gR (k+1) r C (stepR y η ρ) ∂Fl μ u t (m+m) ≤ 1 :=
    (integral_mono ig (integrable_const 1) fun ω => (gI_mem _ _ _ hC _).2).trans (by simp)
  have key : ∀ f : (Ix u t (m+m) → ℤ) → ℝ, (∀ ρ, 0 ≤ f ρ) → Integrable f (Fl μ u t (m+m)) →
      (∀ ρ, (∀ j i, |(zI (dbl η) ρ j i : ℝ)| ≤ T) → gR (k+1) r C (stepR y η ρ) ≤ f ρ) →
      ∫ ρ, gR (k+1) r C (stepR y η ρ) ∂Fl μ u t (m+m) ≤ ∫ ρ, f ρ ∂Fl μ u t (m+m) + 2 * u * (m + m : ℕ) * exp (-(T^2 / V)) := fun f hf fi hh => by
    have ib := bdd (Fl μ u t (m+m)) (fun ρ => if ∀ j i, |(zI (dbl η) ρ j i : ℝ)| ≤ T then (0:ℝ) else 1) fun ρ => by split_ifs <;> simp
    refine le_trans ?_ (add_le_add le_rfl tl)
    rw [← integral_add fi ib]
    refine integral_mono ig (fi.add ib) fun ρ => ?_
    simp only []
    split_ifs with c
    · linarith [hh ρ c]
    · linarith [show gR (k+1) r C (stepR y η ρ) ≤ 1 from (gI_mem _ _ _ hC _).2, hf ρ]
  by_cases w : ∀ j i, |(dbl y j i : ℝ)| + T < q / 2
  swap
  · push Not at w
    obtain ⟨j, i, w⟩ := w
    have := key (fun _ => far (k+1) r0 (2 * R1)) (fun _ => f0) (integrable_const _) fun ρ zb =>
      gI_far _ r r0 R1 C hr h0 hR _ j fun c => by
        have c := coef_le _ _ c i
        have := cent_tri q (2 * y j i) (zI (dbl η) ρ j i)
        rw [← two_mul_stepR] at this
        unfold dbl at c w; linarith [zb j i]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    nlinarith [show 0 ≤ gR (k+1) (r + √u * B) ((1 + P / (1 - 2 * P)) * C) (y + cst q ξ) from (gI_mem _ _ _ c0 _).1]
  have e1 : dbl (y + cst q ξ) = fun j => dbl y j + 2 * ξ j := by
    ext j i
    refine cent q _ _ (by simp [cst, dbl, mul_add]) ?_
    rw [Pi.add_apply, Int.cast_add]
    linarith [abs_add_le (dbl y j i : ℝ) ((2 * ξ j) i : ℤ), coef_le B _ (hξ j) i, w j i]
  have e2 : ∀ ρ, (∀ j i, |(zI (dbl η) ρ j i : ℝ)| ≤ T) → dbl (stepR y η ρ) = fun j => dbl y j + zI (dbl η) ρ j := fun ρ zb => by
    ext j i
    refine cent q _ _ (by rw [two_mul_stepR]; simp [dbl]) ?_
    rw [Pi.add_apply, Int.cast_add]
    linarith [abs_add_le (dbl y j i : ℝ) (zI (dbl η) ρ j i : ℤ), zb j i, w j i]
  have δ0 : 0 ≤ δ := by linarith
  rw [gR, e1, gI]
  rcases min_choice (univ.inf' univ_nonempty fun v : Fin (m+m) => potC (k+1) (r + √u * B) fun j => evd (root v) (dbl y j + 2 * ξ j))
    ((1 + P / (1 - 2 * P)) * C * (1/2)^(m + m - ord fun j => dbl y j + 2 * ξ j)) with h | h <;> rw [h]
  · obtain ⟨v, -, hv⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (m+m))) fun v : Fin (m+m) => potC (k+1) (r + √u * B) fun j => evd (root v) (dbl y j + 2 * ξ j)
    rw [hv]
    have s : potC (k+1) r (fun j => evd (root v) (dbl y j)) ≤ potC (k+1) (r + √u * B) fun j => evd (root v) (dbl y j + 2 * ξ j) :=
      Walk.pot_shift (k+1) r _ hr (by positivity) _ _ (fun j => ‖evd (root v) (2 * ξ j)‖) (fun _ => norm_nonneg _)
        (fun j => by simp only [evd_add]; exact norm_add_le _ _) (colb B _ fun j => hξ j v)
    have p := placeF hμ ha X ε δ hε h1 (by nlinarith) k hu hδ hδ1 r hr (root v) (root_pow v) (dbl η) (dbl y)
    have pm : ∀ y : Fin u → ℂ, 0 ≤ potC (k+1) r y ∧ potC (k+1) r y ≤ 1 := fun y => ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
    have := key (fun ρ => potC (k+1) r (fun j => evd (root v) (dbl y j + zI (dbl η) ρ j))) (fun _ => (pm _).1) (bdd _ _ fun _ => pm _)
      fun ρ zb => by rw [gR, e2 ρ zb]; exact gI_le _ _ _ _ v
    nlinarith
  · have hp : ∀ A : Fin u → F, (1/2:ℝ)^(m + m - ordc (m+m) A) = (1/2)^(m+m) * 2^ordc (m+m) A := fun A => by
      classical
      rw [pow_sub₀ _ (by norm_num) (show ordc (m+m) A ≤ m + m from Nat.findGreatest_le _)]; simp
    have o1 : (ord fun j => dbl y j + 2 * ξ j) = ord (dbl y) := by
      unfold ord; congr 1; ext1 j; rw [pl_evd, evd_add, ← pl_evd, ← pl_evd, pl_two, add_zero]
    have o2 : ∀ ρ, (ord fun j => dbl y j + zI (dbl η) ρ j) = ordc (m+m) (stepF (fun j => pl (dbl y j)) (fun l => pl (dbl η l)) ρ) := fun ρ => by
      refine (ordc_congr _ _ fun j => ?_).symm
      have : (Polynomial.X - Polynomial.C 1 : F)^(m+m) = Polynomial.X^(m+m) + 1 := by rw [he, two_pow]
      simp only [this, stepF, pl_evd, evd_add, zI, evd_sum, add_sub_add_left_eq_sub, ← sum_sub_distrib]
      exact dvd_sum fun l _ => evd_mul _ _ _
    have l := ladder (d := m+m) hμ ha ε ((eps_mono (by positivity) (by nlinarith)).trans hε) h1 P hP h2 (fun j => pl (dbl y j)) (fun l => pl (dbl η l))
    have := key (fun ρ => C * (1/2)^(m + m - ordc (m+m) (stepF (fun j => pl (dbl y j)) (fun l => pl (dbl η l)) ρ))) (fun _ => by positivity)
      ((bdd _ _ fun _ => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩).const_mul _)
      fun ρ zb => by rw [gR, e2 ρ zb, ← o2]; exact min_le_right _ _
    simp only [hp, integral_const_mul] at this
    rw [o1, ord, hp]
    have l2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ (1/2)^(m+m) by positivity)) hC
    linarith [mul_nonneg δ0 (sub_nonneg.2 E1)]

/-! Setting of ring_class_bound and ring_coeff_lift: O is any model of Z[X]/(X^d+1), a domain with θ^d = -1 and evd θ bijective. -/
variable {O : Type} [CommRing O] [IsDomain O]
theorem lift2 {d : ℕ} (θ : O) (f : ℤ[X]) (g : ℤ[X]) (h : f.map (Int.castRingHom (ZMod 2)) = g.map (Int.castRingHom (ZMod 2))) :
    ∃ W : ℤ[X], f = g + 2 * W := by
  have : Polynomial.C (2:ℤ) ∣ f - g := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
    have := congrArg (Polynomial.coeff · i) h
    simp only [coeff_map, eq_intCast] at this
    rw [coeff_sub]; exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 this.symm
  obtain ⟨W, hW⟩ := this
  exact ⟨W, by rw [← sub_eq_iff_eq_add', hW]; rfl⟩
theorem pi_two (e : ℕ) (θ : O) (hθ : θ^(2^e) = -1) (n : ℕ) (hn : n ≤ 2^e) : (θ - 1)^n ∣ 2 := by
  obtain ⟨W, hW⟩ := lift2 (d := 0) θ ((Polynomial.X - 1)^(2^e)) (Polynomial.X^(2^e) + 1) (by simpa using (two_pow e).symm)
  have w1 : W.eval 1 = -1 := by have := congrArg (Polynomial.eval 1) hW; simp at this; omega
  obtain ⟨x, hx⟩ := X_sub_C_dvd_sub_C_eval (p := W) (a := 1)
  have a := congrArg (aeval θ) hW
  have b := congrArg (aeval θ) hx
  simp [hθ, w1, map_ofNat] at a b
  induction n with
  | zero => simp
  | succ n ih =>
    have : (2:O) = 2 * (θ - 1) * aeval θ x - (θ - 1)^(2^e) := by linear_combination a + 2 * b
    rw [this]
    exact dvd_sub ((pow_succ (θ - 1) n ▸ mul_dvd_mul_right (ih (by omega)) _).mul_right _) (pow_dvd_pow _ hn)
theorem pi_link {d : ℕ} (e : ℕ) (θ : O) (hθ : θ^(2^e) = -1) (n : ℕ) (hn : n ≤ 2^e) (Y : Fin d → ℤ)
    (h : (Polynomial.X - Polynomial.C 1)^n ∣ pl Y) : (θ - 1)^n ∣ evd θ Y := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod 2))) Q
  obtain ⟨W, hW⟩ := lift2 (d := 0) θ (evd Polynomial.X Y) ((Polynomial.X - 1)^n * Q) (by
    rw [pl_evd] at hQ; simpa [evd, Polynomial.map_sum] using hQ)
  have a := congrArg (aeval θ) hW
  simp only [evd, map_sum, map_mul, map_intCast, map_pow, aeval_X, map_add, map_sub, map_one, map_ofNat] at a
  rw [evd, a]; exact dvd_add (dvd_mul_right _ _) ((pi_two e θ hθ n hn).mul_right _)
theorem evd_sub {d : ℕ} {S : Type*} [CommRing S] (ζ : S) (a b : Fin d → ℤ) : evd ζ (a - b) = evd ζ a - evd ζ b := by
  simp [evd, sub_mul]
theorem evd_mul' {d : ℕ} [NeZero d] {S : Type*} [CommRing S] (ζ : S) (h : ζ^d = -1) (a b : Fin d → ℤ) : evd ζ (nmul a b) = evd ζ a * evd ζ b := by
  have := evd_mul ζ a b
  rwa [h, neg_add_cancel, zero_dvd_iff, sub_eq_zero, eq_comm] at this
theorem q_dvd {d : ℕ} (θ : O) (bij : Function.Bijective (evd (d := d) θ)) (x : Fin d → ℤ) : (q:O) ∣ evd θ x ↔ ∀ i, (q:ℤ) ∣ x i := by
  have e : ∀ w : Fin d → ℤ, evd θ (fun i => q * w i) = q * evd θ w := fun w => by simp [evd, mul_sum, mul_assoc]
  constructor
  · rintro ⟨w, hw⟩ i
    obtain ⟨w, rfl⟩ := bij.2 w
    exact ⟨w i, congrFun (bij.1 (hw.trans (e w).symm)) i⟩
  · intro h; choose w hw using h
    exact ⟨evd θ w, by rw [← e, ← funext hw]⟩
theorem nmul_le {d : ℕ} [NeZero d] (A B : ℝ) (x y : Fin d → ℤ) (hx : ∀ i, |(x i : ℝ)| ≤ A) (hy : ∀ i, |(y i : ℝ)| ≤ B) (i) :
    |((nmul x y i : ℤ) : ℝ)| ≤ d * (A * B) := by
  simp only [nmul, Int.cast_sum, Int.cast_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => A * B) fun k _ => ?_).trans (by simp))
  rw [abs_mul]
  refine mul_le_mul (hx k) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hx k))
  unfold rot; split_ifs <;> simpa using hy _

theorem conc (hμ : IsDG a μ) (ha : 0 < a) (X ε : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) (hX : 0 ≤ X) (R R1 : ℝ) (hR : 0 < R)
    (ζ : ℂ) (hζ : ζ^(m+m) = -1) (y κ : ℂ) (hκ : R < ‖κ‖) :
    ∫ ρ, (if ‖y + evd ζ ρ * κ‖ ≤ R1 then (1:ℝ) else 0) ∂Pt μ (m+m) ≤ exp (X * (π * a) * R1^2 / R^2) * (((1 + ε)^2)^m / (1 + m * X)) := by
  have := pi_pos
  wlog h : ζ^m = Complex.I generalizing ζ y κ
  · have c : (ζ^m - Complex.I) * (ζ^m + Complex.I) = 0 := by rw [pow_add] at hζ; linear_combination hζ - Complex.I_mul_I
    have c := eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 c).resolve_left (sub_ne_zero.2 h))
    have n : ∀ b : Fin (m+m) → ℤ, ‖(starRingEnd ℂ) y + evd ((starRingEnd ℂ) ζ) b * (starRingEnd ℂ) κ‖ = ‖y + evd ζ b * κ‖ := fun b => by
      rw [← Complex.norm_conj (y + evd ζ b * κ)]; simp [evd]
    simpa only [n] using this ((starRingEnd ℂ) ζ) (by rw [← map_pow, hζ]; simp) ((starRingEnd ℂ) y) ((starRingEnd ℂ) κ) (by simpa using hκ) (by rw [← map_pow, c]; simp)
  have n1 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (m+m))).1 (by rw [← norm_pow, hζ]; simp)
  have mp : (Pt μ (m+m)).map (fun ρ i => (ρ (Fin.castAdd m i), ρ (Fin.natAdd m i))) = Qt μ m := by
    refine Measure.ext_of_singleton fun x => ?_
    have : (fun (ρ : Fin (m+m) → ℤ) i => (ρ (Fin.castAdd m i), ρ (Fin.natAdd m i))) ⁻¹' {x} = {Fin.addCases (fun i => (x i).1) fun i => (x i).2} := by
      ext ρ; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro rfl; ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp only [Fin.addCases_left, Fin.addCases_right]
      · rintro rfl; simp only [Fin.addCases_left, Fin.addCases_right]
    rw [Measure.map_apply Measurable.of_discrete (.of_discrete), this]
    simp only [Measure.pi_singleton, Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [← Measure.prod_prod, Set.singleton_prod_singleton]
  have k0 : 0 < ‖κ‖ := by linarith
  set θ := X * (π * a) / ‖κ‖^2 with hθ
  have θ0 : 0 ≤ θ := by positivity
  have l := laneC hμ ha X ε hε h1 (fun i : Fin m => ζ^(i:ℕ) * κ) θ y θ0 fun i => by
    simp only [norm_mul, norm_pow, n1, one_pow, one_mul, hθ]; apply le_of_eq; field_simp
  have v : θ * var a (fun i : Fin m => ‖ζ^(i:ℕ) * κ‖) = m * X := by
    simp only [var, norm_mul, norm_pow, n1, one_pow, one_mul, hθ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rw [v, ← mp, integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    div_pow, sq_sqrt (by positivity), one_pow] at l
  have z : ∀ ρ : Fin (m+m) → ℤ, zC (fun i : Fin m => ζ^(i:ℕ) * κ) (fun i => (ρ (Fin.castAdd m i), ρ (Fin.natAdd m i))) = evd ζ ρ * κ := fun ρ => by
    simp only [zC, gi, evd, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, ← sum_add_distrib, sum_mul, pow_add, h]
    exact sum_congr rfl fun _ _ => by ring
  simp only [z] at l
  refine (integral_mono_of_nonneg (.of_forall fun ω => by positivity)
    ((bdd _ _ fun ρ => e01 (θ * ‖y + evd ζ ρ * κ‖^2) (by positivity)).const_mul (exp (X * (π * a) * R1^2 / R^2))) (.of_forall fun ρ => ?_)).trans ?_
  · simp only [← exp_add]
    split_ifs with c
    · refine one_le_exp ?_
      have : θ * ‖y + evd ζ ρ * κ‖^2 ≤ X * (π * a) * R1^2 / R^2 := by rw [hθ, div_mul_eq_mul_div]; gcongr
      linarith
    · positivity
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (l.trans ?_) (exp_pos _).le
    rw [div_eq_mul_one_div (_ ^ m)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (e01 _ (by positivity)).2) (by positivity)

open Classical in
/-- The bound on cosets: if an ideal does not contain (θ-1)^n, or is proper and contains q, each of its cosets has Gaussian mass ≤ β. `CosetMass.cls` proves it at degree 64. -/
def Cls (μ : Measure ℤ) (d q n : ℕ) (θ : O) (β : ℝ) : Prop :=
  ∀ I : Ideal O, ((θ - 1)^n ∉ I ∨ ((q:O) ∈ I ∧ I ≠ ⊤)) → ∀ c, ∫ ρ, (if evd θ ρ - c ∈ I then (1:ℝ) else 0) ∂Pt μ d ≤ β

open Classical in
/-- one lane (ring_class_bound; ring_coeff_lift with ρ = γ): Y ρ any lift of Y₀ + ρH, H centred with a place above R -/
theorem laneLift (hμ : IsDG a μ) (ha : 0 < a) (X ε : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) (hX : 0 ≤ X)
    (θ : O) (hθ : θ^(m+m) = -1) (bij : Function.Bijective (evd (d := m+m) θ)) (θ1 : θ ≠ 1) (n : ℕ) (β R R1 T : ℝ)
    (hG : Cls μ (m+m) q n θ β) (hR : 0 < R) (hRq : R < q / 2) (hβ : exp (X * (π * a) * R1^2 / R^2) * (((1 + ε)^2)^m / (1 + m * X)) ≤ β)
    (hq : 8 * (m + m : ℕ) * (T * R1) < q) (h : Fin (m+m) → ZMod q) (hH : ¬ Pl R fun i => (h i).valMinAbs)
    (Y0 : Fin (m+m) → ℤ) (Y : (Fin (m+m) → ℤ) → Fin (m+m) → ℤ)
    (hY : ∀ ρ i, (Y ρ i : ZMod q) = ((Y0 + nmul ρ fun i => (h i).valMinAbs) i : ℤ)) :
    ∫ ρ, (if (∀ i, |(ρ i : ℝ)| ≤ T) ∧ Pl R1 (Y ρ) ∧ (θ - 1)^n ∣ evd θ (Y ρ) then (1:ℝ) else 0) ∂Pt μ (m+m) ≤ β := by
  have β0 : 0 ≤ β := le_trans (by positivity) hβ
  set H : Fin (m+m) → ℤ := fun i => (h i).valMinAbs with hh
  let E := fun ρ : Fin (m+m) → ℤ => (∀ i, |(ρ i : ℝ)| ≤ T) ∧ Pl R1 (Y ρ) ∧ (θ - 1)^n ∣ evd θ (Y ρ)
  let φ := Equiv.ofBijective _ bij
  have fi : ∀ ρ, φ.symm (evd θ ρ) = ρ := φ.symm_apply_apply
  by_cases ex : ∃ b, E b
  swap
  · push Not at ex; simp only [E] at ex; simp only [ex]; simpa using β0
  obtain ⟨b, hb⟩ := ex
  have mono : ∀ (p : (Fin (m+m) → ℤ) → Prop) [DecidablePred p], (∀ ρ, E ρ → p ρ) →
      ∫ ρ, (if E ρ then (1:ℝ) else 0) ∂Pt μ (m+m) ≤ ∫ ρ, (if p ρ then (1:ℝ) else 0) ∂Pt μ (m+m) := fun p _ hp =>
    integral_mono (bdd _ _ fun _ => by split_ifs <;> simp) (bdd _ _ fun _ => by split_ifs <;> simp) fun ρ => by
      by_cases c : E ρ
      · simp only [c, hp ρ c, le_refl]
      · simp only [c, ite_false]; positivity
  have sb : ∀ (A : ℝ) (x y : Fin (m+m) → ℤ), (∀ i, |(x i : ℝ)| ≤ A) → (∀ i, |(y i : ℝ)| ≤ A) → ∀ i, |((x - y) i : ℝ)| ≤ 2 * A := fun A x y hx hy i => by
    rw [Pi.sub_apply, Int.cast_sub]; linarith [abs_sub (x i : ℝ) (y i), hx i, hy i]
  rcases ring_lift_alg (q:O) ((θ - 1)^n) (evd θ H) (evd θ Y0) (pow_ne_zero _ (sub_ne_zero.2 θ1)) (evd θ '' {ρ | E ρ}) (fun x => evd θ (Y (φ.symm x)))
    (by rintro _ ⟨ρ, -, rfl⟩
        rw [fi, ← evd_mul' θ hθ, ← evd_add, ← evd_sub, q_dvd θ bij]
        exact fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hY ρ i).symm)
    (by rintro _ ⟨ρ, c, rfl⟩; rw [fi]; exact c.2.2)
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
        simp only [fi, ← evd_sub, ← evd_mul' θ hθ, q_dvd θ bij]
        intro c; congr 1; ext i
        have := sb _ _ _ (nmul_le _ _ _ _ (sb _ _ _ hx.1 hy.1) (sb _ _ _ (coef_le _ _ hz.2.1) (coef_le _ _ hw.2.1)))
          (nmul_le _ _ _ _ (sb _ _ _ hz.1 hw.1) (sb _ _ _ (coef_le _ _ hx.2.1) (coef_le _ _ hy.2.1))) i
        refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (c i) ?_)
        have : |(((nmul (x - y) (Y z - Y w) - nmul (z - w) (Y x - Y y)) i : ℤ) : ℝ)| < q := by linarith
        exact_mod_cast this) with ⟨I, hI, c⟩ | ⟨κ, c1, c2⟩
  · exact (mono _ fun ρ e => c _ ⟨ρ, e, rfl⟩ _ ⟨b, hb, rfl⟩).trans (hG I hI (evd θ b))
  · obtain ⟨κ, rfl⟩ := bij.2 κ
    rw [← evd_sub, q_dvd θ bij] at c1
    have : ¬ Pl R κ := fun p => hH (by
      rwa [show H = κ from funext fun i => cent q _ _
        (((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (c1 i)).trans (by simp [hh])) ((coef_le _ _ p i).trans_lt hRq)])
    obtain ⟨v, hv⟩ := not_forall.1 this
    refine (mono _ fun ρ e => ?_).trans ((conc hμ ha X ε hε h1 hX R R1 hR (root v) (root_pow v)
      (evd (root v) (Y b) - evd (root v) b * evd (root v) κ) _ (not_le.1 hv)).trans hβ)
    have := c2 _ ⟨ρ, e, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [fi, ← evd_sub, ← evd_mul' θ hθ] at this
    have := congrArg (evd (root v)) (bij.1 this)
    rw [evd_mul' _ (root_pow v), evd_sub, evd_sub] at this
    convert e.2.1 v using 2; linear_combination -this

theorem ite_le_of_cases {p : Prop} [Decidable p] {x y z : ℝ} (h : (p → x ≤ z) ∧ (¬ p → y ≤ z)) : (if p then x else y) ≤ z := by
  split_ifs with c; exacts [h.1 c, h.2 c]

theorem tailc (hμ : IsDG a μ) (ha : 0 < a) (h1 : eps a < 1) {d : ℕ} (T : ℝ) (hT : 0 ≤ T) :
    ∫ ρ, (if ∀ i, |(ρ i : ℝ)| ≤ T then (0:ℝ) else 1) ∂Pt μ d ≤ 2 * d * exp (-(π * a * T^2)) := by
  have := pi_pos
  let c : Fin d × Bool → Fin d → ℝ := fun p x => if x = p.1 then (if p.2 then 1 else -1) else 0
  have i : ∀ p, Integrable (fun ρ : Fin d → ℤ => if T < ∑ x, (ρ x : ℝ) * c p x then (1:ℝ) else 0) (Pt μ d) :=
    fun p => bdd _ _ fun _ => by split_ifs <;> simp
  refine (integral_mono_of_nonneg (.of_forall fun ω => by positivity)
    (integrable_finsetSum univ fun p _ => i p) (.of_forall fun ρ => ?_)).trans ?_
  · simp only []
    split_ifs with h
    · positivity
    · push Not at h
      obtain ⟨k, h⟩ := h
      obtain ⟨b, hb⟩ : ∃ b, T < ∑ x, (ρ x : ℝ) * c (k, b) x := by
        rcases lt_abs.1 h with h | h
        · exact ⟨true, by simpa [c] using h⟩
        · exact ⟨false, by simpa [c] using h⟩
      exact le_trans (le_of_eq (ite_eq_left hb).symm) (single_le_sum (f := fun p => if T < ∑ x, (ρ x : ℝ) * c p x then (1:ℝ) else 0)
        (fun _ _ => by positivity) (mem_univ (k, b)))
  · rw [integral_finsetSum _ fun p _ => i p]
    exact (sum_le_sum fun p _ => tailF hμ ha h1 (c p) (1 / (π * a)) T (by positivity) (by cases h : p.2 <;> simp [c, h]) hT).trans
      (le_of_eq (by simp [-mul_inv_rev, mul_comm]))

open Classical in
theorem laneT (hμ : IsDG a μ) (ha : 0 < a) (X ε : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) (hX : 0 ≤ X)
    (θ : O) (hθ : θ^(m+m) = -1) (bij : Function.Bijective (evd (d := m+m) θ)) (θ1 : θ ≠ 1) (n : ℕ) (β R R1 T : ℝ) (hT : 0 ≤ T)
    (hG : Cls μ (m+m) q n θ β) (hR : 0 < R) (hRq : R < q / 2) (hβ : exp (X * (π * a) * R1^2 / R^2) * (((1 + ε)^2)^m / (1 + m * X)) ≤ β)
    (hq : 8 * (m + m : ℕ) * (T * R1) < q) (c : ZMod q) (y : Fin (m+m) → ZMod q) (η : Fin t → Fin (m+m) → ZMod q) (k : Fin t)
    (hH : ¬ Pl R fun i => (c * η k i).valMinAbs) :
    ∫ ρ, (if ∃ Y : Fin (m+m) → ℤ, (∀ i, (Y i : ZMod q) = c * (y + ∑ l, nmul (fun i => (ρ l i : ZMod q)) (η l)) i) ∧
      Pl R1 Y ∧ (θ - 1)^n ∣ evd θ Y then (1:ℝ) else 0) ∂Put μ t (m+m) ≤ β + 2 * (m + m : ℕ) * exp (-(π * a * T^2)) := by
  rcases t with _ | t
  · exact k.elim0
  rw [← (measurePreserving_piFinSuccAbove (fun _ => Pt μ (m+m)) k).symm.integral_comp',
    integral_prod_symm _ (bdd _ _ fun _ => by split_ifs <;> simp)]
  refine (integral_mono_of_nonneg (.of_forall fun ω => integral_nonneg fun _ => by positivity)
    (integrable_const (β + 2 * (m + m : ℕ) * exp (-(π * a * T^2)))) (.of_forall fun ω => ?_)).trans (by simp)
  let Y0 : Fin (m+m) → ℤ := fun i => (c * (y + ∑ l, nmul (fun i => (ω l i : ZMod q)) (η (k.succAbove l))) i).valMinAbs
  let p := fun (ρ Y : Fin (m+m) → ℤ) => (∀ i, (Y i : ZMod q) = ((Y0 + nmul ρ fun i => (c * η k i).valMinAbs) i : ℤ)) ∧
      Pl R1 Y ∧ (θ - 1)^n ∣ evd θ Y
  let Y := fun ρ => if h : ∃ Y, p ρ Y then h.choose else Y0 + nmul ρ fun i => (c * η k i).valMinAbs
  refine le_trans ?_ (add_le_add (laneLift hμ ha X ε hε h1 hX θ hθ bij θ1 n β R R1 T hG hR hRq hβ hq (fun i => c * η k i) hH Y0 Y fun ρ i => by
    simp only [Y]; split_ifs with h
    exacts [h.choose_spec.1 i, rfl]) (tailc hμ ha (((eps_mono ha (by nlinarith)).trans hε).trans_lt h1) T hT))
  rw [← integral_add (bdd _ _ fun _ => by split_ifs <;> simp) (bdd _ _ fun _ => by split_ifs <;> simp)]
  refine integral_mono (bdd _ _ fun _ => by split_ifs <;> simp)
    ((bdd _ _ fun _ => by split_ifs <;> simp).add (bdd _ _ fun _ => by split_ifs <;> simp)) fun ρ => ?_
  simp only []
  refine ite_le_of_cases ⟨fun ⟨W, w1, w2⟩ => ?_, fun _ => by positivity⟩
  have h : ∃ Y, p ρ Y := ⟨W, fun i => by
    rw [w1, Fin.sum_univ_succAbove _ k]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Y0, Pi.add_apply, Int.cast_add, ZMod.coe_valMinAbs, mul_add]
    have : ((nmul ρ (fun i => (c * η k i).valMinAbs) i : ℤ) : ZMod q) = c * nmul (fun i => (ρ i : ZMod q)) (η k) i := by
      simp only [nmul, mul_sum, Int.cast_sum, Int.cast_mul]
      exact sum_congr rfl fun j _ => by unfold rot; split_ifs <;> simp <;> ring
    rw [this]; ring, w2⟩
  by_cases s : ∀ i, |(ρ i : ℝ)| ≤ T
  · rw [ite_eq_left ⟨s, by simp only [Y, h, dite_true]; exact h.choose_spec.2⟩, ite_eq_left s]; simp
  · rw [ite_eq_right s]; exact le_add_of_nonneg_left (by positivity)

theorem root_ne (θ : O) (hθ : θ^(m+m) = -1) (bij : Function.Bijective (evd (d := m+m) θ)) : θ ≠ 1 := by
  rintro rfl
  have : evd (d := m+m) (1:O) (Pi.single 0 2) = evd 1 (0 : Fin (m+m) → ℤ) := by
    simp only [evd, one_pow, mul_one, ← Int.cast_sum] at hθ ⊢; simp; linear_combination hθ
  simpa using congrFun (bij.1 this) 0

/-- **ring_class_bound**: the ring form of the class bound, given Cls at n = d - k0. -/
theorem ring_class_bound (hμ : IsDG a μ) (ha : 0 < a) (e : ℕ) (he : m + m = 2^e) (X ε : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) (hX : 0 ≤ X)
    (θ : O) (hθ : θ^(m+m) = -1) (bij : Function.Bijective (evd (d := m+m) θ)) (k0 : ℕ) (β R R1 T : ℝ) (hT : 0 ≤ T)
    (hG : Cls μ (m+m) q (m + m - k0) θ β) (hR : 0 < R) (hRq : R < q / 2)
    (hβ : exp (X * (π * a) * R1^2 / R^2) * (((1 + ε)^2)^m / (1 + m * X)) ≤ β) (hq : 8 * (m + m : ℕ) * (T * R1) < q)
    (κ : ℕ) (r r0 C : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hR1 : 0 ≤ R1) (hC : 0 ≤ C)
    (y : Fin u → Fin (m+m) → ZMod q) (η : Fin t → Fin (m+m) → ZMod q) (hη : ¬ ∀ l, Pl R (dbl η l)) :
    ∫ ρ, gR κ r C (stepR y η ρ) ∂Fl μ u t (m+m) ≤
      (β + 2 * (m + m : ℕ) * exp (-(π * a * T^2)))^u + max (far κ r0 (2 * R1)) (C * (1/2)^(k0 + 1)) := by
  classical
  obtain ⟨k, hk⟩ := not_forall.1 hη
  let f := fun (j : Fin u) (ρ : Fin t → Fin (m+m) → ℤ) => if ∃ Y : Fin (m+m) → ℤ,
    (∀ i, (Y i : ZMod q) = 2 * (y j + ∑ l, nmul (fun i => (ρ l i : ZMod q)) (η l)) i) ∧ Pl R1 Y ∧ (θ - 1)^(m + m - k0) ∣ evd θ Y then (1:ℝ) else 0
  have mp : (Fl μ u t (m+m)).map (fun ρ j l i => ρ (j, l, i)) = Measure.pi fun _ => Put μ t (m+m) := by
    refine Measure.ext_of_singleton fun x => ?_
    have : (fun (ρ : Ix u t (m+m) → ℤ) j l i => ρ (j, l, i)) ⁻¹' {x} = {fun p => x p.1 p.2.1 p.2.2} := by
      ext ρ; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> rintro rfl <;> rfl
    rw [Measure.map_apply Measurable.of_discrete (.of_discrete), this]
    simp only [Measure.pi_singleton, Fintype.prod_prod_type]
  have b : ∫ ρ : Fin u → Fin t → Fin (m+m) → ℤ, ∏ j, f j (ρ j) ∂(Measure.pi fun _ => Put μ t (m+m)) ≤ (β + 2 * (m + m : ℕ) * exp (-(π * a * T^2)))^u := by
    rw [integral_fintype_prod_eq_prod f]
    exact (prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => by simp only [f]; positivity) fun j _ =>
      laneT hμ ha X ε hε h1 hX θ hθ bij (root_ne θ hθ bij) _ β R R1 T hT hG hR hRq hβ hq 2 (y j) η k hk).trans (by simp)
  rw [← mp, integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable] at b
  have ib := bdd (Fl μ u t (m+m)) (fun ρ => ∏ j, f j fun l i => ρ (j, l, i)) fun ρ => by simp only [f]; rw [Finset.prod_boole]; split_ifs <;> simp
  refine (integral_mono (bdd _ _ fun _ => gI_mem _ _ _ hC _) (ib.add (integrable_const (max (far κ r0 (2 * R1)) (C * (1/2)^(k0 + 1))))) fun ρ => ?_).trans ?_
  · simp only [Pi.add_apply]
    have f0 : 0 ≤ ∏ j, f j fun l i => ρ (j, l, i) := prod_nonneg fun _ _ => by simp only [f]; positivity
    by_cases c1 : ∀ j, Pl R1 (dbl (stepR y η ρ) j)
    swap
    · obtain ⟨j, c⟩ := not_forall.1 c1
      exact le_add_of_nonneg_of_le f0 ((gI_far κ r r0 R1 C hr h0 hR1 _ j c).trans (le_max_left _ _))
    by_cases c2 : m + m - k0 ≤ ord (dbl (stepR y η ρ))
    · have dv : Dv (fun j => pl (dbl (stepR y η ρ) j)) (ord (dbl (stepR y η ρ))) := Nat.findGreatest_spec (P := Dv _) (Nat.zero_le _) fun _ => by simp
      rw [prod_eq_one fun j _ => ite_eq_left ⟨dbl (stepR y η ρ) j, fun i => ZMod.coe_valMinAbs _, c1 j,
        pi_link e θ (he ▸ hθ) _ (by omega) _ ((pow_dvd_pow _ c2).trans (dv j))⟩]
      exact le_add_of_le_of_nonneg (gI_mem _ _ _ hC _).2 (le_max_of_le_right (by positivity))
    · refine le_add_of_nonneg_of_le f0 (((min_le_right _ _).trans ?_).trans (le_max_right _ _))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hC
  · simp only [Pi.add_apply]
    rw [integral_add ib (integrable_const _)]
    exact add_le_add b (by simp)

open Classical in
/-- **ring_coeff_lift** (one lane): if a coefficient of [4Δ]_q exceeds Λ, then 2(y+γΔ) seldom has a lift of size ≤ R1 at every complex embedding. -/
theorem ring_coeff_lift (hμ : IsDG a μ) (ha : 0 < a) (e : ℕ) (he : m + m = 2^e) (X ε : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) (hX : 0 ≤ X)
    (θ : O) (hθ : θ^(m+m) = -1) (bij : Function.Bijective (evd (d := m+m) θ)) (β Λ R1 T : ℝ) (hT : 0 ≤ T)
    (hG : Cls μ (m+m) q (m + m) θ β) (hR : 0 < Λ) (hRq : Λ < q / 2)
    (hβ : exp (X * (π * a) * (2 * R1)^2 / Λ^2) * (((1 + ε)^2)^m / (1 + m * X)) ≤ β) (hq : 8 * (m + m : ℕ) * (T * (2 * R1)) < q)
    (y : Fin (m+m) → ZMod q) (Δ : Fin t → Fin (m+m) → ZMod q) (hΔ : ∃ l i, Λ < |((4 * Δ l i).valMinAbs : ℝ)|) :
    ∫ γ, (if ∃ Y : Fin (m+m) → ℤ, (∀ i, (Y i : ZMod q) = 2 * (y + ∑ l, nmul (fun i => (γ l i : ZMod q)) (Δ l)) i) ∧ Pl R1 Y
      then (1:ℝ) else 0) ∂Put μ t (m+m) ≤ β + 2 * (m + m : ℕ) * exp (-(π * a * T^2)) := by
  obtain ⟨l, i, h⟩ := hΔ
  refine le_trans (integral_mono (bdd _ _ fun _ => by split_ifs <;> simp) (bdd _ _ fun _ => by split_ifs <;> simp) fun γ => ?_)
    (laneT hμ ha X ε hε h1 hX θ hθ bij (root_ne θ hθ bij) _ β Λ (2 * R1) T hT hG hR hRq hβ hq 4 y Δ l fun c => h.not_ge (coef_le _ _ c i))
  simp only []
  refine ite_le_of_cases ⟨fun ⟨W, w1, w2⟩ => (ite_eq_left ⟨W + W, fun i => ?_, fun v => ?_, ?_⟩).ge, fun _ => by positivity⟩
  · rw [Pi.add_apply, Int.cast_add, w1]; ring
  · rw [evd_add]; linarith [norm_add_le (evd (root v) W) (evd (root v) W), w2 v]
  · rw [evd_add, ← two_mul (evd θ W)]; exact (pi_two e θ (he ▸ hθ) _ he.le).mul_right _

theorem nilp {Q : Type} [CommRing Q] [Finite Q] (x : Q) (hx : IsNilpotent x) (n : ℕ) (y : Q) (h : x^n * y ≠ 0) :
    2^(n+1) ≤ Nat.card (Ideal.span {y}).toAddSubgroup := by
  have two : ∀ A B : AddSubgroup Q, A < B → 2 * Nat.card A ≤ Nat.card B := fun A B l => by
    obtain ⟨c, hc⟩ := AddSubgroup.card_dvd_of_le l.le
    have p : 0 < Nat.card B := Nat.card_pos
    have : c ≠ 1 := fun e => l.ne (AddSubgroup.eq_of_le_of_card_ge l.le (by rw [hc, e, mul_one]))
    have : c ≠ 0 := fun e => by rw [hc, e] at p; simp at p
    rw [hc, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have lt : ∀ y : Q, y ≠ 0 → (Ideal.span {x * y}).toAddSubgroup < (Ideal.span {y}).toAddSubgroup := fun y hy => by
    refine lt_of_le_of_ne (fun z hz => Ideal.span_singleton_le_span_singleton.2 (dvd_mul_left _ _) hz) fun e => hy ?_
    have : y ∈ (Ideal.span {x * y}).toAddSubgroup := e ▸ Ideal.mem_span_singleton_self y
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 this
    have u := (Commute.isNilpotent_mul_right (Commute.all x w) hx).isUnit_one_sub
    exact (u.mul_right_eq_zero).1 (by linear_combination hw)
  induction n generalizing y with
  | zero =>
    have := two _ _ (lt y (by simpa using h))
    have p : 0 < Nat.card (Ideal.span {x * y}).toAddSubgroup := Nat.card_pos
    omega
  | succ n ih =>
    have := two _ _ (lt y (right_ne_zero_of_mul h))
    have := ih (x * y) (by rwa [← mul_assoc, ← pow_succ])
    omega

theorem normbd {Q : Type} [CommRing Q] [Finite Q] (θ : Q) (hθ : θ^(2^6) = -1) (n : ℕ) (h : (θ - 1)^n ≠ 0) :
    min 257 (2^(n+1)) ≤ Nat.card Q := by
  by_cases hx : IsNilpotent (θ - 1)
  · exact (min_le_right _ _).trans ((nilp _ hx n 1 (by simpa using h)).trans (AddSubgroup.card_le_card_addGroup _))
  rw [nilpotent_iff_mem_prime] at hx; push Not at hx
  obtain ⟨P, hP, hx⟩ := hx
  refine (min_le_left _ _).trans (le_trans ?_ (Nat.card_le_card_of_surjective _ (Ideal.Quotient.mk_surjective (I := P))))
  have : Finite (Q ⧸ P) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := P))
  let := Fintype.ofFinite (Q ⧸ P)
  classical
  let := Fintype.fieldOfDomain (Q ⧸ P)
  set z := Ideal.Quotient.mk P θ
  have z1 : z ≠ 1 := fun e => hx (Ideal.Quotient.eq.1 e)
  have zp : z^(2^6) = -1 := by simpa using congrArg (Ideal.Quotient.mk P) hθ
  have ne : z^(2^6) ≠ 1 := fun e => by
    have two : (-1 : Q ⧸ P) = 1 := zp.symm.trans e
    have : ∀ k, z^(2^k) = 1 → z = 1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => intro c; rw [pow_succ, pow_mul, pow_two, mul_self_eq_one_iff] at c; exact ih (c.elim id fun c => c.trans two)
    exact z1 (this 6 e)
  have o : orderOf z = 2^(6+1) := orderOf_eq_prime_pow ne (by rw [pow_succ, pow_mul, zp]; simp)
  have d := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one z (by intro e; rw [e] at zp; simp at zp))
  have pp := Fintype.isPrimePow_card_of_field (α := Q ⧸ P)
  rw [o] at d; obtain ⟨k, hk⟩ := d
  have p := Fintype.card_pos (α := Q ⧸ P)
  rw [Nat.card_eq_fintype_card]
  by_contra c
  exact GaussianCoinWalk.no_small_prime k (by omega) (by rwa [show 128 * k + 1 = Fintype.card (Q ⧸ P) by omega])

open Classical in
/-- d = 64, q odd: Cls follows from the bound that a class mod I has mass ≤ K/min(NI,N0). -/
theorem cls_of_coset_bound (θ : O) (hθ : θ^(2^6) = -1) (d n : ℕ) (hn : n ≤ 2^6) (hq : Odd q) (K : ℝ) (N0 : ℕ)
    (hcoset : ∀ (I : Ideal O) (c : O) (N : ℕ), N ≤ N0 → 0 < N → (Finite (O ⧸ I) → N ≤ Nat.card (O ⧸ I)) →
      ∫ ρ, (if evd θ ρ - c ∈ I then (1:ℝ) else 0) ∂Pt μ d ≤ K / N) (h0 : 0 < N0) :
    Cls μ d q n θ (K / (min N0 (min 257 (2^(n+1))) : ℕ)) := by
  intro I hI c
  have : (θ - 1)^n ∉ I := hI.elim id fun h p => h.2 (by
    obtain ⟨k, hk⟩ := hq
    have := I.sub_mem h.1 (I.mul_mem_right (k:O) (I.mem_of_dvd (pi_two 6 θ hθ n hn) p))
    rw [hk] at this; rw [Ideal.eq_top_iff_one]; simpa using this)
  refine hcoset I c _ (min_le_left _ _) (by positivity) fun _ => (min_le_right _ _).trans
    (normbd (Ideal.Quotient.mk I θ) (by simpa using congrArg (Ideal.Quotient.mk I) hθ) n fun e => this ?_)
  rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa using e
end RingWalk
#print axioms RingWalk.ring_tail_bound
#print axioms RingWalk.ring_class_bound
#print axioms RingWalk.ring_coeff_lift
#print axioms RingWalk.ring_const_good
#print axioms RingWalk.evd_mul
#print axioms RingWalk.cls_of_coset_bound
