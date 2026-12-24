import LowerBounds.Reject.Widths.Proof.Transfer
/-! # Equal widths are best: the proof

Each transfer raises the factor: the outer boxes' product falls, and the slab's volume does not. Finitely many
transfers, each setting one width to the geometric mean, reach equal widths. -/
noncomputable section
namespace LowerBounds.Reject.Widths
open MeasureTheory Set Function Finset
open scoped ENNReal

variable {T : ℕ}

theorem prod_split {M : Type*} [CommMonoid M] (f : Fin T → M) {i k : Fin T} (hik : i ≠ k) :
    ∏ j, f j = f i * f k * ∏ j ∈ (univ.erase i).erase k, f j := by
  rw [← mul_prod_erase univ f (mem_univ i), ← mul_prod_erase (univ.erase i) f (mem_erase.2 ⟨hik.symm, mem_univ k⟩),
    mul_assoc]

theorem prod_rest {M : Type*} [CommMonoid M] (f f' : Fin T → M) {i k : Fin T}
    (h : ∀ j, j ≠ i → j ≠ k → f' j = f j) : ∏ j ∈ (univ.erase i).erase k, f' j = ∏ j ∈ (univ.erase i).erase k, f j :=
  prod_congr rfl fun j hj => by
    simp only [mem_erase] at hj
    exact h j hj.2.1 hj.1

theorem sum_le_of_between {a b a' b' : ℝ} (ha' : 0 < a') (hp : a' * b' = a * b) (h1 : min a b ≤ a')
    (h2 : a' ≤ max a b) : a' + b' ≤ a + b := by
  have k : (a + b - a' - b') * a' = (a - a') * (a' - b) := by linear_combination -1 * hp
  have hn : 0 ≤ (a - a') * (a' - b) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
      exact mul_nonneg (by linarith) (by linarith)
  have := (mul_nonneg_iff_of_pos_right ha').1 (k ▸ hn)
  linarith

theorem realFactor_eq (β : ℝ) (x : Fin T → ℝ) (r : ℝ) :
    realFactor β x r = (∏ j, (2 * (x j + β))⁻¹) * (mass x (Ioo (-r) r)).toReal := by
  rw [realFactor, mass]
  congr 3; ext w; simp [cut, abs_lt]

theorem realFactor_transfer {β r : ℝ} (hβ : 0 ≤ β) {x x' : Fin T → ℝ} {i k : Fin T} (h : Transfer x x' i k) :
    realFactor β x r ≤ realFactor β x' r := by
  have hT : 2 ≤ T := by
    have := i.isLt; have := k.isLt; have : (i : ℕ) ≠ k := fun e => h.ne (Fin.ext e); omega
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 2 := ⟨T - 2, by omega⟩
  rw [realFactor_eq, realFactor_eq]
  have hm : (mass x (Ioo (-r) r)).toReal ≤ (mass x' (Ioo (-r) r)).toReal :=
    ENNReal.toReal_mono (mass_ne_top _ _) ((peaked_transfer n x x' i k h).1 r)
  have hpos : ∀ (y : Fin (n + 2) → ℝ), (∀ j, 0 < y j) → 0 < ∏ j, (2 * (y j + β)) := fun y hy =>
    prod_pos fun j _ => by linarith [hy j]
  have hsum := sum_le_of_between (h.pos' i) h.prod h.lo_i h.hi_i
  have hprod : ∏ j, (2 * (x' j + β)) ≤ ∏ j, (2 * (x j + β)) := by
    rw [prod_split _ h.ne, prod_split (fun j => 2 * (x j + β)) h.ne,
      prod_rest (fun j => 2 * (x j + β)) (fun j => 2 * (x' j + β)) fun j h1 h2 => by simp only [h.rest j h1 h2]]
    have hr : 0 ≤ ∏ j ∈ (univ.erase i).erase k, 2 * (x j + β) := prod_nonneg fun j _ => by linarith [h.pos j]
    refine mul_le_mul_of_nonneg_right ?_ hr
    nlinarith [h.prod, h.pos i, h.pos k, h.pos' i, h.pos' k]
  have hpre : ∏ j, (2 * (x j + β))⁻¹ ≤ ∏ j, (2 * (x' j + β))⁻¹ := by
    rw [prod_inv_distrib, prod_inv_distrib]
    exact inv_anti₀ (hpos x' h.pos') hprod
  exact mul_le_mul hpre hm ENNReal.toReal_nonneg (prod_nonneg fun j _ => inv_nonneg.2 (by linarith [h.pos' j]))

theorem realFactor_le_mean {β r : ℝ} (hβ : 0 ≤ β) {g : ℝ} (hg : 0 < g) :
    ∀ m (x : Fin T → ℝ), (∀ j, 0 < x j) → ∏ j, x j = g ^ T → #(univ.filter fun j => x j ≠ g) ≤ m →
      realFactor β x r ≤ realFactor β (fun _ : Fin T => g) r := by
  intro m
  induction m with
  | zero =>
    intro x _ _ hc
    have : x = fun _ => g := funext fun j => by
      by_contra hj
      have : j ∈ univ.filter fun j => x j ≠ g := by simp [hj]
      have := card_pos.2 ⟨j, this⟩
      omega
    rw [this]
  | succ m ih =>
    intro x hx hprod hc
    by_cases hall : ∀ j, x j = g
    · rw [show x = fun _ => g from funext hall]
    push Not at hall
    obtain ⟨j0, hj0⟩ := hall
    have split : ∀ j, x j * ∏ j' ∈ univ.erase j, x j' = g ^ T := fun j => by
      rw [mul_prod_erase univ x (mem_univ j), hprod]
    have hT : 1 ≤ T := by have := j0.isLt; omega
    have restle : ∀ j, (∀ j', g ≤ x j') → g ^ (T - 1) ≤ ∏ j' ∈ univ.erase j, x j' := fun j hge => by
      calc g ^ (T - 1) = ∏ _j' ∈ univ.erase j, g := by simp [card_erase_of_mem (mem_univ j)]
        _ ≤ ∏ j' ∈ univ.erase j, x j' := prod_le_prod₀ (fun _ _ => hg.le) fun j' _ => hge j'
    have restge : ∀ j, (∀ j', x j' ≤ g) → ∏ j' ∈ univ.erase j, x j' ≤ g ^ (T - 1) := fun j hle => by
      calc ∏ j' ∈ univ.erase j, x j' ≤ ∏ _j' ∈ univ.erase j, g := prod_le_prod₀ (fun j' _ => (hx j').le) fun j' _ => hle j'
        _ = g ^ (T - 1) := by simp [card_erase_of_mem (mem_univ j)]
    have gpow : g ^ T = g * g ^ (T - 1) := by rw [← pow_succ']; congr 1; omega
    obtain ⟨i, hi⟩ : ∃ i, x i < g := by
      by_contra hc'
      push Not at hc'
      have h1 : g < x j0 := lt_of_le_of_ne (hc' j0) (Ne.symm hj0)
      have := split j0
      have := restle j0 hc'
      nlinarith [pow_pos hg (T - 1)]
    obtain ⟨k, hk⟩ : ∃ k, g < x k := by
      by_contra hc'
      push Not at hc'
      have h1 : x j0 < g := lt_of_le_of_ne (hc' j0) hj0
      have := split j0
      have := restge j0 hc'
      nlinarith [pow_pos hg (T - 1), hx j0, prod_nonneg fun j' (_ : j' ∈ univ.erase j0) => (hx j').le]
    have hik : i ≠ k := fun e => by rw [e] at hi; linarith
    set x' := update (update x i g) k (x i * x k / g) with hx'
    have v_i : x' i = g := by simp [x', update_of_ne hik]
    have v_k : x' k = x i * x k / g := by simp [x']
    have v_o : ∀ j, j ≠ i → j ≠ k → x' j = x j := fun j h1 h2 => by simp [x', update_of_ne h1, update_of_ne h2]
    have hxi := hx i; have hxk := hx k
    have hmin : min (x i) (x k) = x i := min_eq_left (by linarith)
    have hmax : max (x i) (x k) = x k := max_eq_right (by linarith)
    have htr : Transfer x x' i k := by
      refine ⟨hik, hx, fun j => ?_, v_o, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases h1 : j = i
        · rw [h1, v_i]; exact hg
        by_cases h2 : j = k
        · rw [h2, v_k]; positivity
        · rw [v_o j h1 h2]; exact hx j
      · rw [v_i, v_k]; field_simp
      · rw [v_i, hmin]; exact hi.le
      · rw [v_i, hmax]; exact hk.le
      · rw [v_k, hmin, le_div_iff₀ hg]; nlinarith
      · rw [v_k, hmax, div_le_iff₀ hg]; nlinarith
    refine (realFactor_transfer hβ htr).trans (ih x' htr.pos' ?_ ?_)
    · rw [prod_split x' hik, prod_rest x x' v_o, htr.prod, ← prod_split x hik, hprod]
    · have hsub : (univ.filter fun j => x' j ≠ g) ⊆ (univ.filter fun j => x j ≠ g).erase i := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
        refine ⟨fun e => hj (e ▸ v_i), ?_⟩
        by_cases h2 : j = k
        · rw [h2]; exact ne_of_gt hk
        · by_cases h1 : j = i
          · exact absurd (h1 ▸ v_i) hj
          · rw [← v_o j h1 h2]; exact hj
      have hmem : i ∈ univ.filter fun j => x j ≠ g := by simp [ne_of_lt hi]
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at this
      omega

theorem equalWidthsBest_holds : EqualWidthsBest := by
  intro T β r x hβ hx
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    rw [show (fun _ : Fin 0 => geoMean x) = x from Subsingleton.elim _ _]
  have hp : 0 < ∏ j, x j := prod_pos fun j _ => hx j
  have hg : 0 < geoMean x := Real.rpow_pos_of_pos hp _
  have hgT : ∏ j, x j = geoMean x ^ T := by
    rw [geoMean, Real.rpow_inv_natCast_pow hp.le (by omega)]
  exact realFactor_le_mean hβ hg _ x hx hgT le_rfl

end LowerBounds.Reject.Widths
