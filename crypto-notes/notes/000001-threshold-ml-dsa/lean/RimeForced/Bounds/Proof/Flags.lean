import Common.Tools.Given
import Common.Tools.Product
import RimeForced.Bounds.Statement.Reviews
/-! # Flags, subsets and attempts -/
noncomputable section
namespace RimeForced.Bounds
open Classical Finset Common Function
open scoped ENNReal

variable {T K : ℕ} {p : ℝ≥0∞} {β : Type}

@[simp] theorem mem_refusers {v : Flags T} {l : Fin T} : l ∈ refusers v ↔ v l = false := by simp [refusers]

/-- The flags with a given set of refusers. -/
def flagsOf : Finset (Fin T) ≃ Flags T where
  toFun R := fun l => decide (l ∉ R)
  invFun := refusers
  left_inv R := by ext l; simp
  right_inv v := by ext l; cases h : v l <;> simp [h]

@[simp] theorem refusers_flagsOf (R : Finset (Fin T)) : refusers (flagsOf R) = R := flagsOf.left_inv R

theorem refusers_eq_empty {v : Flags T} : refusers v = ∅ ↔ v = flagsOf ∅ :=
  ⟨fun h => h ▸ (flagsOf.right_inv v).symm, fun h => h ▸ refusers_flagsOf ∅⟩

/-- The mass of flags with `k` refusers. -/
def mass (T : ℕ) (p : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ := (1 - p) ^ k * p ^ (T - k)

theorem coin_apply (hp : p ≤ 1) (b : Bool) : coin p b = if b = false then 1 - p else p := by
  cases b <;> simp [coin, min_eq_left hp]

theorem flags_apply (hp : p ≤ 1) (v : Flags T) : flags T p v = mass T p #(refusers v) := by
  rw [flags, each_apply]
  simp only [coin_apply hp, prod_ite, prod_const]
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin T))) fun l => v l = false
  rw [card_univ, Fintype.card_fin] at this
  rw [mass, refusers, show T - #{l | v l = false} = #{l | ¬ v l = false} by omega]

theorem mean_flags (hp : p ≤ 1) (g : Flags T → ℝ≥0∞) : mean (flags T p) g = ∑ R, mass T p #R * g (flagsOf R) := by
  rw [mean, tsum_fintype, ← flagsOf.sum_comp]
  simp only [flags_apply hp, refusers_flagsOf]

theorem mass_ne_zero (h0 : 0 < p) (h1 : p < 1) (k : ℕ) : mass T p k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (tsub_pos_of_lt h1).ne') (pow_ne_zero _ h0.ne')

theorem flags_event_ne_zero (h0 : 0 < p) (h1 : p < 1) {E : Flags T → Prop} (v : Flags T) (h : E v) :
    (flags T p).toOuterMeasure {v | E v} ≠ 0 :=
  event_ne_zero_iff.2 ⟨v, h, by rw [PMF.mem_support_iff, flags_apply h1.le]; exact mass_ne_zero h0 h1 _⟩

theorem mean_each_prod {n : ℕ} (P : Fin n → PMF β) (g : Fin n → β → ℝ≥0∞) :
    mean (each n P) (fun v => ∏ i, g i (v i)) = ∏ i, mean (P i) (g i) := by
  simp only [mean, each_apply, ← prod_mul_distrib]
  exact Subgaussian.tsum_pi fun i b => P i b * g i b

theorem ind_forall {ι : Type} [Fintype ι] (E : ι → Prop) : ind (∀ i, E i) = ∏ i, ind (E i) := by
  by_cases h : ∀ i, E i
  · simp [ind_pos h, fun i => ind_pos (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [ind_neg h, prod_eq_zero (mem_univ i) (ind_neg hi)]

/-- All members outside `C` flag with the chance `p^(T - |C|)`. -/
theorem flags_outside (hp : p ≤ 1) (C : Finset (Fin T)) :
    (flags T p).toOuterMeasure {v | refusers v ⊆ C} = p ^ (T - #C) := by
  have e (v : Flags T) : ind (refusers v ⊆ C) = ∏ l, ind (v l = false → l ∈ C) := by
    rw [← ind_forall]; exact ind_congr (by simp [subset_iff])
  have one (l : Fin T) : mean (coin p) (fun b => ind (b = false → l ∈ C)) = if l ∈ C then 1 else p := by
    by_cases h : l ∈ C
    · simp [h]
    · simp [mean, tsum_fintype, h, ind, coin_apply hp]
  rw [← mean_ind]
  simp only [e]
  rw [flags, mean_each_prod _ fun l b => ind (b = false → l ∈ C)]
  simp only [one, prod_ite, prod_const, one_pow, one_mul]
  congr 1
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin T))) fun l => l ∈ C
  simp only [card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter] at this
  omega

theorem mean_attempt (hp : p ≤ 1) (lie : PMF (Flags T)) (F : Attempt T → ℝ≥0∞) : mean (attempt p lie) F =
    p ^ T * mean lie (fun w => F ⟨flagsOf ∅, w⟩) + mean (flags T p) fun v => ind (refusers v).Nonempty * F ⟨v, v⟩ := by
  have a : mean (flags T p) (fun v => ind (v = flagsOf ∅)) = p ^ T := by
    rw [mean_ind_eq, flags_apply hp]; simp [mass]
  rw [← a, ← mean_mul_const, ← mean_add, attempt, mean_bind']
  refine mean_congr _ fun v _ => ?_
  by_cases h : refusers v = ∅
  · rw [if_pos h, ind_neg (not_nonempty_iff_eq_empty.2 h), mean_map', refusers_eq_empty.1 h]; simp
  · rw [if_neg h, ind_pos (nonempty_iff_ne_empty.2 h), ind_neg (mt refusers_eq_empty.2 h)]; simp

theorem mem_attempt {lie : PMF (Flags T)} {a : Attempt T} (h : a ∈ (attempt p lie).support) :
    (a.Pass → a.sent ∈ lie.support) ∧ (¬ a.Pass → a.sent = a.truth) := by
  obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  by_cases e : refusers v = ∅
  · rw [if_pos e] at hv
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    exact ⟨fun _ => hw, fun n => (n e).elim⟩
  · rw [if_neg e] at hv
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hv
    exact ⟨fun n => (e n).elim, fun _ => rfl⟩

theorem mean_attempt_truth (lie : PMF (Flags T)) (g : Flags T → ℝ≥0∞) :
    mean (attempt p lie) (fun a => g a.truth) = mean (flags T p) g := by
  rw [attempt, mean_bind']
  refine mean_congr _ fun v _ => ?_
  split <;> simp

theorem mem_each {n : ℕ} {P : Fin n → PMF β} {v : Fin n → β} (h : v ∈ (each n P).support) (i : Fin n) :
    v i ∈ (P i).support := fun z => h (by rw [each_apply]; exact prod_eq_zero (mem_univ i) z)

theorem mean_each_truth (lie : PMF (Flags T)) (g : (Fin K → Flags T) → ℝ≥0∞) :
    mean (each K fun _ => attempt p lie) (fun s => g fun j => (s j).truth) = mean (each K fun _ => flags T p) g := by
  have e : (attempt p lie).map Attempt.truth = flags T p := ext_mean fun g => by rw [mean_map, mean_attempt_truth]
  rw [← e, ← Subgaussian.pi_eq_each, ← Subgaussian.pi_eq_each, Subgaussian.pi_map, mean_map]

/-! ## Uniform subsets -/

theorem subset_event (A : Finset (Fin T)) (k : ℕ) : (unif (Finset (Fin T))).toOuterMeasure {R | R ⊆ A ∧ #R = k} =
    (#A).choose k / Fintype.card (Finset (Fin T)) := by
  rw [← mean_ind, mean_unif, ← card_powersetCard]
  congr 1
  simp only [ind, ← mem_powersetCard]
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

theorem subset_apply {A : Finset (Fin T)} {k : ℕ} (h : k ≤ #A) (R : Finset (Fin T)) :
    subset A k R = if R ⊆ A ∧ #R = k then (((#A).choose k : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  have c : (((#A).choose k : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  have n : (Fintype.card (Finset (Fin T)) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [subset, given_apply (by rw [subset_event]; simp [ENNReal.div_eq_zero_iff, c]), subset_event, unif_apply]
  split
  · rw [ENNReal.inv_div (by simp) (Or.inl n), div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel n (by simp), one_mul]
  · simp

theorem mem_subset {A R : Finset (Fin T)} {k : ℕ} (h : k ≤ #A) (hR : R ∈ (subset A k).support) : R ⊆ A ∧ #R = k := by
  by_contra c
  exact hR (by rw [subset_apply h, if_neg c])

/-- A uniform subset of a uniform subset is uniform. -/
theorem subset_subset {f k : ℕ} (hk : k ≤ f) (hf : f ≤ T) :
    (subset (univ : Finset (Fin T)) f).bind (subset · k) = subset univ k := by
  ext R
  have cu : #(univ : Finset (Fin T)) = T := by simp
  have e (C : Finset (Fin T)) : subset univ f C * subset C k R = if C ∈ (univ.powersetCard f).filter (R ⊆ ·) ∧ #R = k then
      ((T.choose f : ℕ) : ℝ≥0∞)⁻¹ * ((f.choose k : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
    rw [subset_apply (by omega), cu]
    by_cases hC : #C = f
    · rw [subset_apply (by omega), hC]; simp [hC]
    · simp [hC]
  rw [PMF.bind_apply, tsum_fintype, subset_apply (by omega), cu]
  simp only [e]
  by_cases hR : #R = k
  · simp only [hR, and_true, subset_univ, if_true]
    rw [sum_ite_mem, univ_inter, sum_const, card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega), cu, hR,
      nsmul_eq_mul, ← ENNReal.mul_inv (by simp) (by simp), ← Nat.cast_mul, Nat.choose_mul hk, Nat.cast_mul,
      ENNReal.mul_inv (by simp) (by simp), mul_left_comm, ENNReal.mul_inv_cancel _ (by simp), mul_one]
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  · simp [hR]

/-- Given their number, the refusers are a uniform subset. -/
theorem mean_exchange (hp : p ≤ 1) (c : ℕ → ℝ≥0∞) (g : Flags T → ℝ≥0∞) :
    mean (flags T p) (fun v => c #(refusers v) * mean (subset univ #(refusers v)) fun R => g (flagsOf R)) =
      mean (flags T p) fun v => c #(refusers v) * g v := by
  have cu : #(univ : Finset (Fin T)) = T := by simp
  simp only [mean_flags hp, refusers_flagsOf]
  have sa (R' R : Finset (Fin T)) := subset_apply (card_le_card (subset_univ R')) R
  simp only [mean, tsum_fintype, mul_sum, sa, subset_univ, true_and, cu]
  rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  have e (R' : Finset (Fin T)) : mass T p #R' * (c #R' * ((if #R = #R' then ((T.choose #R' : ℕ) : ℝ≥0∞)⁻¹ else 0) *
      g (flagsOf R))) = if R' ∈ univ.powersetCard #R then ((T.choose #R : ℕ) : ℝ≥0∞)⁻¹ * (mass T p #R * (c #R * g (flagsOf R)))
        else 0 := by
    by_cases h : #R = #R'
    · rw [if_pos h, if_pos (by simp [h]), h]; ring
    · rw [if_neg h, if_neg (by simp [Ne.symm h])]; simp
  simp only [e]
  rw [sum_ite_mem, univ_inter, sum_const, card_powersetCard, cu, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel _ (by simp), one_mul]
  exact_mod_cast (Nat.choose_pos ((card_le_univ R).trans (by simp))).ne'

end RimeForced.Bounds
