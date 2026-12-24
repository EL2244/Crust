import Ml87.Pingo.Proof.Ladder.Convolve
import Ml87.Pingo.Proof.Ladder.Tools
-- A copy of `Common.Ladder.Proof.Deconvolve`, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # Taking a uniform value out of a log-concave or unimodal distribution -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal

theorem map_add_apply (p : PMF ℤ) (c x : ℤ) : p.map (c + ·) x = p (x - c) := by
  rw [PMF.map_apply, tsum_eq_single (x - c), if_pos (by ring)]
  exact fun y hy => if_neg fun h => hy (by omega)
theorem conv_interval_apply (lo : ℤ) (w : ℕ) (p : PMF ℤ) (x : ℤ) :
    conv (interval lo w) p x = ((w + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin (w + 1), p (x - lo - j.val) := by
  unfold interval
  rw [conv_eq, pmf_map, PMF.bind_map, PMF.bind_apply, tsum_fintype, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp_def, map_add_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, sub_sub]
theorem tsum_class (m : ℕ) [NeZero m] (f : ℤ → ℝ≥0∞) : ∑' x, f x = ∑ r : Fin m, ∑' k : ℤ, f (r.val + m * k) := by
  rw [← (Int.divModEquiv m).symm.tsum_eq f, ENNReal.tsum_prod', ENNReal.tsum_comm, tsum_fintype]
  refine sum_congr rfl fun r _ => tsum_congr fun k => ?_
  congr 1; simp only [Int.divModEquiv_symm_apply]; ring

variable (m : ℕ) (p : PMF ℤ)
/-- The masses at `a, a - m, ..` and at `a, a + m, ..`. -/
def down (a : ℤ) : ℝ≥0∞ := ∑' k : ℕ, p (a - m * k)
def up (a : ℤ) : ℝ≥0∞ := ∑' k : ℕ, p (a + m * k)
theorem down_step (a : ℤ) : down m p a = p a + down m p (a - m) := by
  unfold down
  rw [tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · simp
  · exact tsum_congr fun k => by congr 1; push_cast; ring
theorem classMass_add (x k : ℤ) : classMass m p (x + m * k) = classMass m p x := by
  unfold classMass
  rw [← (Equiv.addLeft k).tsum_eq fun j => p (x + m * j)]
  exact tsum_congr fun j => by congr 1; simp only [Equiv.coe_addLeft]; ring
theorem up_add_down (a : ℤ) : up m p (a + m) + down m p a = classMass m p a := by
  rw [← classMass_add m p a 1, mul_one, classMass,
    tsum_of_nat_of_neg_add_one (f := fun k : ℤ => p (a + m + m * k)) ENNReal.summable ENNReal.summable]
  congr 1
  exact tsum_congr fun k => by congr 1; ring
theorem classMass_le_one [NeZero m] (x : ℤ) : classMass m p x ≤ 1 := by
  rw [← p.tsum_coe]
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : ℤ => x + m * k)
    (fun k k' h => by simpa [NeZero.ne m] using h) p
theorem classMass_ne_top [NeZero m] (x : ℤ) : classMass m p x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (classMass_le_one m p x)
theorem down_ne_top [NeZero m] (x : ℤ) : down m p x ≠ ⊤ :=
  ne_top_of_le_ne_top (classMass_ne_top m p x) (up_add_down m p x ▸ le_add_self)
theorem below_eq (x : ℤ) : below m p x = (down m p x / classMass m p x).toReal := rfl

variable {m p}
section Steps
variable [NeZero m] (hc : ∀ x, classMass m p x ≠ 0)
include hc
theorem div_ne_top' (x : ℤ) : down m p x / classMass m p x ≠ ⊤ := ENNReal.div_ne_top (down_ne_top m p x) (hc x)
theorem below_mono_of {x : ℤ} (h : down m p (x - 1) * up m p (x + m) ≤ down m p x * up m p (x - 1 + m)) :
    below m p (x - 1) ≤ below m p x := by
  refine ENNReal.toReal_mono (div_ne_top' hc x) ?_
  change down m p _ / _ ≤ down m p _ / _
  rw [ENNReal.div_le_iff (hc _) (classMass_ne_top m p _), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (hc _)) (.inl (classMass_ne_top m p _)), ← up_add_down, ← up_add_down, mul_add, mul_add,
    mul_comm (down m p x) (down m p (x - 1))]
  gcongr
theorem LogConcave.below_mono (h : LogConcave p) (x : ℤ) : below m p (x - 1) ≤ below m p x := by
  refine below_mono_of hc ?_
  simp only [down, up, ← ENNReal.tsum_mul_right]
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun j => ?_
  have := h (x - 1 - m * i) (x - 1 + m + m * j) (by
    have : (0 : ℤ) ≤ m * i := by positivity
    have : (0 : ℤ) ≤ m * j := by positivity
    omega)
  convert this using 3 <;> ring
omit hc [NeZero m] in
theorem Unimodal.rise {a : ℤ} (h : Unimodal p a) {x y : ℤ} (hxy : x ≤ y) (hy : y ≤ a) : p x ≤ p y := by
  induction y, hxy using Int.leInduction with
  | base => exact le_rfl
  | succ y hy' ih => exact (ih (by omega)).trans (h.1 y (by omega))
omit hc [NeZero m] in
theorem Unimodal.fall {a : ℤ} (h : Unimodal p a) {x y : ℤ} (hx : a ≤ x) (hxy : x ≤ y) : p y ≤ p x := by
  induction y, hxy using Int.leInduction with
  | base => exact le_rfl
  | succ y hy' ih => exact (h.2 y (by omega)).trans ih
theorem Unimodal.below_mono {a : ℤ} (h : Unimodal p a) (hu : ∀ x, classMass m p x = 1 / m) (x : ℤ) :
    below m p (x - 1) ≤ below m p x := by
  refine ENNReal.toReal_mono (div_ne_top' hc x) ?_
  change down m p _ / _ ≤ down m p _ / _
  rw [hu, hu]
  refine ENNReal.div_le_div_right ?_ _
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have z : ∀ k : ℕ, (0 : ℤ) ≤ m * k := fun k => by positivity
  rcases le_or_gt x a with hx | hx
  · exact ENNReal.tsum_le_tsum fun k => h.rise (by omega) (by have := z k; omega)
  · have u : up m p (x + m) ≤ up m p (x - 1 + m) :=
      ENNReal.tsum_le_tsum fun k => h.fall (by have := z k; omega) (by omega)
    have e := ((up_add_down m p (x - 1)).trans (hu _)).trans ((up_add_down m p x).trans (hu _)).symm
    have t : up m p (x - 1 + m) ≠ ⊤ := ne_top_of_le_ne_top (classMass_ne_top m p _) (up_add_down m p (x - 1) ▸ le_self_add)
    exact (ENNReal.add_le_add_iff_left t).1 (e.le.trans (add_le_add_left u _))
theorem below_sub (x : ℤ) : below m p x - below m p (x - m) = (p x / classMass m p x).toReal := by
  have e : classMass m p (x - m) = classMass m p x := by simpa [sub_eq_add_neg] using classMass_add m p x (-1)
  rw [below_eq, below_eq, e, down_step, ENNReal.add_div, ENNReal.toReal_add (ENNReal.div_ne_top (p.apply_ne_top x) (hc x))
    (ENNReal.div_ne_top (down_ne_top m p _) (hc x)), add_sub_cancel_right]
theorem sum_steps (hm : ∀ x, below m p (x - 1) ≤ below m p x) (x : ℤ) :
    ∑ j : Fin m, ENNReal.ofReal (below m p (x - j.val) - below m p (x - j.val - 1)) = p x / classMass m p x := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => sub_nonneg.2 (hm _),
    Fin.sum_univ_eq_sum_range (fun j => below m p (x - j) - below m p (x - j - 1))]
  have := sum_range_sub' (fun j : ℕ => below m p (x - j)) m
  simp only [Nat.cast_add, Nat.cast_one, ← sub_sub, Nat.cast_zero, sub_zero] at this
  rw [this, below_sub hc, ENNReal.ofReal_toReal (ENNReal.div_ne_top (p.apply_ne_top x) (hc x))]
theorem tsum_div_class (x : ℤ) : ∑' k : ℤ, p (x + m * k) / classMass m p (x + m * k) = 1 := by
  simp only [classMass_add, div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (hc x) (classMass_ne_top m p x)
end Steps

section Split
variable {η : ℕ} (hc : ∀ x, classMass (2 * η + 1) p x ≠ 0)
  (hm : ∀ x, below (2 * η + 1) p (x - 1) ≤ below (2 * η + 1) p x)
include hc hm
theorem quotient_apply (y : ℤ) :
    quotient η p y = .ofReal (below (2 * η + 1) p (y - η) - below (2 * η + 1) p (y - η - 1)) := by
  have hs : HasSum (fun y : ℤ => ENNReal.ofReal (below (2 * η + 1) p (y - η) - below (2 * η + 1) p (y - η - 1))) 1 := by
    rw [ENNReal.summable.hasSum_iff]
    have e : ∑' x, ∑ j : Fin (2 * η + 1), ENNReal.ofReal (below (2 * η + 1) p (x - j.val) -
        below (2 * η + 1) p (x - j.val - 1)) = (2 * η + 1 : ℕ) := by
      simp only [sum_steps hc hm]
      rw [tsum_class (2 * η + 1)]
      simp only [tsum_div_class hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable] at e
    have s : ∀ j : Fin (2 * η + 1), ∑' x, ENNReal.ofReal (below (2 * η + 1) p (x - j.val) -
        below (2 * η + 1) p (x - j.val - 1)) =
        ∑' y : ℤ, ENNReal.ofReal (below (2 * η + 1) p (y - η) - below (2 * η + 1) p (y - η - 1)) := fun j => by
      rw [← (Equiv.addRight ((η : ℤ) - j.val)).tsum_eq fun y : ℤ =>
        ENNReal.ofReal (below (2 * η + 1) p (y - η) - below (2 * η + 1) p (y - η - 1))]
      exact tsum_congr fun x => by simp only [Equiv.coe_addRight, show x + ((η : ℤ) - j.val) - η = x - j.val by ring]
    simp only [s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
    exact (ENNReal.mul_right_inj (a := (2 * η + 1 : ℕ)) (by simp) (ENNReal.natCast_ne_top _)).1 (e.trans (mul_one _).symm)
  have e : quotient η p = ⟨_, hs⟩ := dif_pos hs
  rw [e]; rfl
theorem conv_quotient (x : ℤ) : conv (interval (-η) (2 * η)) (quotient η p) x =
    ((2 * η + 1 : ℕ) : ℝ≥0∞)⁻¹ * (p x / classMass (2 * η + 1) p x) := by
  rw [conv_interval_apply, ← sum_steps hc hm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [quotient_apply hc hm, show x - -(η : ℤ) - j.val - η = x - j.val by ring]
theorem split_eq (x : ℤ) : p x = (2 * η + 1 : ℕ) * classMass (2 * η + 1) p x * conv (interval (-η) (2 * η)) (quotient η p) x := by
  rw [conv_quotient hc hm, mul_mul_mul_comm, ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul,
    ENNReal.mul_div_cancel (hc x) (classMass_ne_top _ p x)]
theorem renyi_split {α : ℝ} (hα : 1 < α) : renyi α p (conv (interval (-η) (2 * η)) (quotient η p)) =
    (∑ r : Fin (2 * η + 1), ((2 * η + 1 : ℕ) * classMass (2 * η + 1) p r.val) ^ α) / (2 * η + 1 : ℕ) := by
  set p' := conv (interval (-η) (2 * η)) (quotient η p)
  have t : ∀ x, p x ^ α / p' x ^ (α - 1) = ((2 * η + 1 : ℕ) * classMass (2 * η + 1) p x) ^ α * p' x := fun x => by
    conv_lhs => rw [split_eq hc hm x, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_div_assoc]
    congr 1
    by_cases e : p' x = 0
    · rw [e, ENNReal.zero_rpow_of_pos (by linarith), ENNReal.zero_div]
    · rw [← ENNReal.rpow_sub _ _ e (PMF.apply_ne_top _ _), sub_sub_cancel, ENNReal.rpow_one]
  rw [renyi, tsum_class (2 * η + 1), div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  simp only [t, classMass_add, ENNReal.tsum_mul_left]
  congr 1
  simp only [p', conv_quotient hc hm, ENNReal.tsum_mul_left, tsum_div_class hc, mul_one]
end Split
theorem le_conv_interval (η : ℕ) (ν : PMF ℤ) : RatioLe (2 * η + 1 : ℕ) ν (conv (interval (-η) (2 * η)) ν) := fun y => by
  rw [conv_interval_apply, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j : Fin (2 * η + 1) => ν (y - -η - j.val))
    (fun _ _ => zero_le) (mem_univ ⟨η, by omega⟩))
  simp
theorem logConcave_gauss {a : ℝ} (ha : a ≠ 0) (u : ℝ) : LogConcave (gauss a u) := fun x y hxy => by
  rw [Gauss.gauss_ratio ha u x (x + 1), Gauss.gauss_ratio ha u y (y + 1), mul_right_comm, mul_comm (gauss a u (x + 1)) (_ * _)]
  refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _) _
  have : (x : ℝ) ≤ y := by exact_mod_cast hxy
  exact div_le_div_of_nonneg_right (by push_cast; nlinarith) (by positivity)
theorem classMass_gauss_ne_zero {a : ℝ} (ha : a ≠ 0) (u : ℝ) (m : ℕ) (x : ℤ) : classMass m (gauss a u) x ≠ 0 :=
  ((Gauss.gauss_pos ha u _).trans_le (ENNReal.le_tsum (f := fun k : ℤ => gauss a u (x + m * k)) 0)).ne'
theorem deconvolution : Deconvolution := by
  refine ⟨fun η p => ?_, fun a u ha => ⟨logConcave_gauss ha u, classMass_gauss_ne_zero ha u⟩⟩
  intro m p' hc h
  have hm : ∀ x, below m p (x - 1) ≤ below m p x := h.elim (fun h => h.below_mono hc) fun ⟨_, h, hu⟩ => h.below_mono hc hu
  refine ⟨split_eq hc hm, fun hu => PMF.ext fun x => ?_, le_conv_interval η _, fun α hα => renyi_split hc hm hα⟩
  rw [split_eq hc hm x, hu, one_div, ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]
end Common.Ladder
