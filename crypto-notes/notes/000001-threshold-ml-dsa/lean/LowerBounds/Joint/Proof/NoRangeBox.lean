import LowerBounds.Joint.Statement.NoRange

/-! # Balls and boxes modulo `q`

The number of points in a ball of the sum of cyclic distances, and the overlap of a box with a far translate. -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

variable {q n : ℕ} [NeZero q]

/-- The distance of a residue from zero. -/
def cyc (a : ZMod q) : ℕ := min a.val (-a).val

open Classical in
/-- The ball of radius `R`. -/
noncomputable def ball (q n : ℕ) [NeZero q] (R : ℝ) : Finset (Fin n → ZMod q) := univ.filter fun d => ∑ k, (cyc (d k) : ℝ) ≤ R

/-- The box of side `s`. -/
def boxSet (lo : Fin n → ZMod q) (s : ℕ) : Finset (Fin n → ZMod q) :=
  Fintype.piFinset fun k => univ.filter fun u => (u - lo k).val < s

theorem mem_boxSet {lo z : Fin n → ZMod q} {s : ℕ} : z ∈ boxSet lo s ↔ InBox lo s z := by
  simp [boxSet, InBox]

theorem sum_pow_cyc {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : ∑ a : ZMod q, ρ ^ cyc a ≤ 2 / (1 - ρ) := by
  have one : ∑ a : ZMod q, ρ ^ a.val ≤ 1 / (1 - ρ) := by
    rw [← sum_image (s := univ) (g := ZMod.val) (f := fun j => ρ ^ j) (ZMod.val_injective q).injOn]
    refine (sum_le_sum_of_subset_of_nonneg (t := range q) (fun j hj => ?_) fun _ _ _ => pow_nonneg h0 _).trans ?_
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hj; exact mem_range.2 a.val_lt
    · rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]; linarith [pow_nonneg h0 q]
  have two := (Equiv.sum_comp (Equiv.neg (ZMod q)) fun a => ρ ^ a.val).trans_le one
  refine (sum_le_sum (g := fun a => ρ ^ a.val + ρ ^ (-a).val) fun a _ => ?_).trans ?_
  · have := pow_nonneg h0 a.val; have := pow_nonneg h0 (-a).val
    unfold cyc; rcases min_choice a.val (-a).val with e | e <;> rw [e] <;> linarith
  · rw [sum_add_distrib, show 2 / (1 - ρ) = 1 / (1 - ρ) + 1 / (1 - ρ) by ring]
    exact add_le_add one two

theorem card_ball (hn : 0 < n) {R : ℝ} (hR : 0 < R) : ((ball q n R).card : ℝ) ≤ (2 * Real.exp 1 * (R + n) / n) ^ n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set ρ := R / (R + n) with hρ
  have r0 : 0 < ρ := by positivity
  have r1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
  have lg : -(n / R) ≤ Real.log ρ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 r0)
    rw [Real.log_inv, hρ, inv_div, show (R + n) / R - 1 = n / R by field_simp; ring] at this
    linarith
  have pt : ∀ d ∈ ball q n R, (1 : ℝ) ≤ Real.exp n * ∏ k, ρ ^ cyc (d k) := fun d hd => by
    have h := (mem_filter.1 hd).2
    rw [prod_pow_eq_pow_sum, ← Real.exp_log r0, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have s0 : (0 : ℝ) ≤ ∑ k, (cyc (d k) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have : (∑ k, (cyc (d k) : ℝ)) * (n / R) ≤ n := by
      rw [mul_div_assoc', div_le_iff₀ hR]; nlinarith
    push_cast; nlinarith
  calc ((ball q n R).card : ℝ) = ∑ _d ∈ ball q n R, 1 := by simp
    _ ≤ ∑ d : Fin n → ZMod q, Real.exp n * ∏ k, ρ ^ cyc (d k) :=
      (sum_le_sum pt).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    _ = Real.exp n * (∑ a : ZMod q, ρ ^ cyc a) ^ n := by
      rw [← mul_sum, ← Fintype.prod_sum fun (_ : Fin n) (a : ZMod q) => ρ ^ cyc a]; simp
    _ ≤ Real.exp n * (2 / (1 - ρ)) ^ n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (sum_pow_cyc r0.le r1) n) (Real.exp_pos _).le
    _ = _ := by
      rw [show Real.exp n = Real.exp 1 ^ n by rw [← Real.exp_nat_mul, mul_one], ← mul_pow]
      congr 1
      rw [hρ, show 1 - R / (R + n) = n / (R + n) by field_simp; ring]; field_simp

theorem card_arc {s : ℕ} (hs : 2 * s ≤ q) (lo d : ZMod q) :
    (univ.filter fun u : ZMod q => (u - lo).val < s ∧ (u + d - lo).val < s).card ≤ s - cyc d := by
  have dq := d.val_lt
  have key : ∀ u : ZMod q, (u - lo).val < s → (u + d - lo).val < s →
      (u - lo).val + d.val < s ∨ q ≤ (u - lo).val + d.val := fun u _ h => by
    rw [show u + d - lo = u - lo + d by ring, ZMod.val_add] at h
    by_contra c
    rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  have inj : ∀ T : Finset (ZMod q), Set.InjOn (fun u => (u - lo).val) T := fun T u _ u' _ e =>
    sub_left_injective (ZMod.val_injective q e)
  by_cases c : d.val < s
  · refine (card_le_card_of_injOn (t := range (s - d.val)) _ (fun u hu => ?_) (inj _)).trans ?_
    · have := (mem_filter.1 hu).2; have := key u this.1 this.2
      simp only [coe_range, Set.mem_Iio]; omega
    · rw [card_range]; unfold cyc; omega
  · refine (card_le_card_of_injOn (t := Ico (q - d.val) s) _ (fun u hu => ?_) (inj _)).trans ?_
    · have := (mem_filter.1 hu).2; have := key u this.1 this.2
      simp only [coe_Ico, Set.mem_Ico]; omega
    · rw [Nat.card_Ico]; unfold cyc; rw [ZMod.neg_val]; split_ifs <;> omega

theorem card_boxSet {s : ℕ} (hs : 2 * s ≤ q) (lo : Fin n → ZMod q) : ((boxSet lo s).card : ℝ) ≤ s ^ n := by
  rw [boxSet, Fintype.card_piFinset]
  have := prod_le_pow_card (s := univ) (fun k => (univ.filter fun u : ZMod q => (u - lo k).val < s).card) s fun k _ => by
    have := card_arc hs (lo k) 0
    simp only [add_zero, and_self] at this; omega
  rw [card_univ, Fintype.card_fin] at this
  exact_mod_cast this

theorem overlap_le {s : ℕ} (s0 : 0 < s) (hs : 2 * s ≤ q) (lo : Fin n → ZMod q) {R : ℝ} {d : Fin n → ZMod q}
    (hd : d ∉ ball q n R) : (((boxSet lo s).filter fun u => u + d ∈ boxSet lo s).card : ℝ) ≤ Real.exp (-R / s) * s ^ n := by
  have sp : (0 : ℝ) < s := by exact_mod_cast s0
  have e : ((boxSet lo s).filter fun u => u + d ∈ boxSet lo s) =
      Fintype.piFinset fun k => univ.filter fun u : ZMod q => (u - lo k).val < s ∧ (u + d k - lo k).val < s := by
    ext u; simp [boxSet, forall_and]
  rw [e, Fintype.card_piFinset, Nat.cast_prod]
  refine (prod_le_prod₀ (g := fun k => Real.exp (-(cyc (d k) : ℝ) / s) * s) (fun _ _ => Nat.cast_nonneg _)
    fun k _ => ?_).trans ?_
  · refine (Nat.cast_le.2 (card_arc hs (lo k) (d k))).trans ?_
    rcases le_total (cyc (d k)) s with c | c
    · have := Real.add_one_le_exp (-(cyc (d k) : ℝ) / s)
      rw [Nat.cast_sub c, show (s : ℝ) - cyc (d k) = (-(cyc (d k) : ℝ) / s + 1) * s by field_simp; ring]
      exact mul_le_mul_of_nonneg_right this sp.le
    · rw [Nat.sub_eq_zero_of_le c, Nat.cast_zero]; positivity
  · rw [prod_mul_distrib, ← Real.exp_sum, prod_const, card_univ, Fintype.card_fin, ← sum_div, sum_neg_distrib]
    have : R < ∑ k, (cyc (d k) : ℝ) := by simpa [ball] using hd
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) sp.le)) (by positivity)

end LowerBounds.Joint
