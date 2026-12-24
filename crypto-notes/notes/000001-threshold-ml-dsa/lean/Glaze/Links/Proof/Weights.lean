import Glaze.Links.Proof.Count

/-! # Two weights for the count, and the bound on known columns -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Links

open Finset Glaze.Lasting
open scoped Classical

/-- The number of lists of `m` hits and of the misses that are left after `x` failures. -/
def lists (F x m : ℕ) : ℕ := if F < x then 0 else (F - x + m).choose m

theorem choose_step (l m : ℕ) : (l + m).choose m ≤ (l + (m + 1)).choose (m + 1) := by
  rw [← add_assoc, Nat.choose_succ_succ]; omega

theorem lists_mono {F x x' m m' : ℕ} (hx : x ≤ x') (hm : m' ≤ m) : lists F x' m' ≤ lists F x m := by
  unfold lists
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · refine (Nat.choose_le_choose m' (show F - x' + m' ≤ F - x + m' by omega)).trans ?_
    exact monotone_nat_of_le_succ (f := fun m => (F - x + m).choose m) (choose_step _) hm

theorem lists_pascal {F x : ℕ} (h : x ≤ F) (m : ℕ) : lists F x m + lists F (x + 1) (m + 1) ≤ lists F x (m + 1) := by
  unfold lists
  rw [if_neg (not_lt.2 h), if_neg (not_lt.2 h)]
  split_ifs with h1
  · exact choose_step _ _
  · rw [show F - (x + 1) + (m + 1) = F - x + m by omega, ← add_assoc, Nat.choose_succ_succ]

theorem lists_zero {F x : ℕ} (h : x ≤ F) : lists F x 0 = 1 := by simp [lists, h]

theorem lists_le (F x m : ℕ) : lists F x m ≤ (F + m).choose m := (lists_mono (Nat.zero_le x) le_rfl).trans_eq (by simp [lists])

theorem choose_le_pow (F m : ℕ) : (F + m).choose m ≤ (F + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := Nat.add_one_mul_choose_eq (F + m) m
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
    rw [← add_assoc, ← e, pow_succ]
    calc (F + m + 1) * (F + m).choose m ≤ ((F + 1) * (m + 1)) * (F + 1) ^ m := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by simp only [Nat.succ_eq_add_one]; ring

variable {Pair Digit : Type} [Fintype Pair] [Fintype Digit] {n : ℕ}

/-- The weight of one list of digits, for a family `u` of columns that must become known. -/
def need (F : ℕ) (u : Finset (Fin n)) (x : ℕ) (y : Finset (Fin n)) : ℝ := if u = ∅ then 1 else lists F x (u \ y).card

theorem need_nonneg (F : ℕ) (u : Finset (Fin n)) (x : ℕ) (y : Finset (Fin n)) : 0 ≤ need F u x y := by
  unfold need; split_ifs; exacts [zero_le_one, Nat.cast_nonneg _]

theorem need_le (F : ℕ) (u : Finset (Fin n)) (x : ℕ) (y : Finset (Fin n)) : need F u x y ≤ (F + u.card).choose u.card := by
  unfold need
  split_ifs with h
  · simp [h]
  · exact Nat.cast_le.2 ((lists_mono le_rfl (card_le_card sdiff_subset)).trans (lists_le F x _))

/-- The weight for a family of columns. -/
def needAll (F : ℕ) (U : Pair → Finset (Fin n)) (C : ℝ) (a : Pair → ℕ) (k : Pair → Finset (Fin n)) : ℝ :=
  C * ∏ p, need F (U p) (a p) (k p)

theorem needAll_update (F : ℕ) (U : Pair → Finset (Fin n)) (C : ℝ) (a : Pair → ℕ) (k : Pair → Finset (Fin n)) (p : Pair) (x : ℕ)
    (y : Finset (Fin n)) : needAll F U C (Function.update a p x) (Function.update k p y) =
      need F (U p) x y * (C * ∏ r ∈ univ.erase p, need F (U r) (a r) (k r)) := by
  rw [needAll, ← mul_prod_erase _ _ (mem_univ p), Function.update_self, Function.update_self, mul_left_comm]
  congr 2
  exact prod_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr), Function.update_of_ne (ne_of_mem_erase hr)]

theorem weight_need (F : ℕ) (U : Pair → Finset (Fin n)) {C : ℝ} (hC : 0 ≤ C) (M : ℝ) : Weight Digit F U M (needAll F U C) := by
  have rest : ∀ (a : Pair → ℕ) (k : Pair → Finset (Fin n)) p, 0 ≤ C * ∏ r ∈ univ.erase p, need F (U r) (a r) (k r) :=
    fun a k p => mul_nonneg hC (prod_nonneg fun _ _ => need_nonneg ..)
  refine ⟨fun a k => mul_nonneg hC (prod_nonneg fun _ _ => need_nonneg ..), fun a k p x x' y y' hx hy => ?_, fun a k p h => ?_,
    fun a k p x y c hx hc hy => .inl ?_⟩
  · rw [needAll_update, needAll_update]
    refine mul_le_mul_of_nonneg_right ?_ (rest a k p)
    unfold need
    split_ifs
    · exact le_rfl
    · exact Nat.cast_le.2 (lists_mono hx (card_le_card (sdiff_subset_sdiff (Subset.refl _) hy)))
  · rw [← Function.update_eq_self p k, needAll_update, need, if_neg h.ne_empty, lists, if_pos (Nat.lt_succ_self F), Nat.cast_zero,
      zero_mul]
  · rw [needAll_update, needAll_update, needAll_update, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (rest a k p)
    have e : (U p \ y).card = (U p \ insert c y).card + 1 := by
      rw [sdiff_insert, card_erase_add_one (mem_sdiff.2 ⟨hc, hy⟩)]
    simp only [need, if_neg (ne_empty_of_mem hc), e]
    exact_mod_cast lists_pascal hx _

/-- The count of vectors at which all columns of a family become known. -/
theorem under_family (F : ℕ) (U : Pair → Finset (Fin n)) (σ : List (Shown n) → Probe Pair Digit n) :
    Under U (needAll F U 1) fun Δ s => ind (∃ t, ∀ p, U p ≠ ∅ →
      (Book.play F σ Δ s t).fails p ≤ F ∧ U p ⊆ (Book.play F σ Δ s t).known p) :=
  Under.hit σ (weight_need F U zero_le_one 1) (fun s => ∀ p, U p ≠ ∅ → s.fails p ≤ F ∧ U p ⊆ s.known p) fun s D hD e => by
    have one : D.card ≤ 1 := card_le_one.2 fun Δ hΔ Δ' hΔ' => funext fun p => funext fun c => by
      by_cases hc : c ∈ U p
      · exact card_le_one.1 (mem_filter.1 ((e p (ne_empty_of_mem hc)).2 hc)).2.le _ (hD.1 Δ hΔ p c) _ (hD.1 Δ' hΔ' p c)
      · exact hD.2 Δ hΔ Δ' hΔ' p c hc
    refine (Nat.cast_le.2 one).trans (le_of_eq ?_)
    rw [needAll, one_mul, Nat.cast_one, prod_eq_one fun p _ => ?_]
    unfold need
    split_ifs with h
    · rfl
    · rw [sdiff_eq_empty_iff_subset.2 (e p h).2, card_empty, lists_zero (e p h).1, Nat.cast_one]

theorem univ_eq_cell [all : Fintype (Pair → Fin n → Digit)] : @univ _ all = cell fun _ _ => (univ : Finset Digit) := by
  ext; simp [mem_cell]

/-- From the start. -/
theorem Under.all [Nonempty Digit] [all : Fintype (Pair → Fin n → Digit)] {U : Pair → Finset (Fin n)}
    {W : (Pair → ℕ) → (Pair → Finset (Fin n)) → ℝ} {f : (Pair → Fin n → Digit) → Book Pair Digit n → ℝ} (h : Under U W f) :
    ∑ Δ ∈ @univ _ all, f Δ Book.start ≤ Fintype.card (Pair → Fin n → Digit) * (∏ p, (1 / Fintype.card Digit : ℝ) ^ (U p).card) *
      W (fun _ => 0) (Book.start : Book Pair Digit n).known := by
  have K0 : (Fintype.card Digit : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← card_univ, univ_eq_cell, card_cell, ← prod_mul_distrib]
  refine (h.cover (s := Book.start) fun _ _ => Subset.refl _).trans (le_of_eq ?_)
  congr 1
  refine prod_congr rfl fun p _ => ?_
  rw [vol, ← prod_mul_prod_compl (U p), prod_const, prod_const, card_univ, mul_right_comm, ← mul_pow, mul_one_div_cancel K0, one_pow,
    one_mul]
  simp [Book.start]

theorem card_agree {D : Finset (Pair → Fin n → Digit)} {p : Pair} {y : Finset (Fin n)}
    (h : ∀ Δ ∈ D, ∀ Δ' ∈ D, ∀ r c, r ≠ p ∨ c ∈ y → Δ r c = Δ' r c) : D.card ≤ Fintype.card Digit ^ (n - y.card) := by
  have e : n - y.card = Fintype.card {c // c ∉ y} := by simp [Fintype.card_subtype_compl]
  rw [e, ← Fintype.card_fun, ← card_univ]
  refine card_le_card_of_injOn (fun Δ c => Δ p c.1) (fun _ _ => mem_univ _) fun Δ hΔ Δ' hΔ' e => funext fun r => funext fun c => ?_
  by_cases h' : r ≠ p ∨ c ∈ y
  · exact h Δ hΔ Δ' hΔ' r c h'
  · obtain ⟨h1, h2⟩ := not_or.1 h'
    obtain rfl := not_not.1 h1
    exact congrFun e ⟨c, h2⟩

theorem weight_some [Nonempty Digit] (F g : ℕ) (p₀ : Pair) : Weight Digit F (fun p => if p = p₀ then (univ : Finset (Fin n)) else ∅) 1
    fun a k => lists F (a p₀) (g - (k p₀).card) * (Fintype.card Digit : ℝ) ^ (n - g) := by
  have pos : (0 : ℝ) ≤ (Fintype.card Digit : ℝ) ^ (n - g) := by positivity
  have eq : ∀ {p : Pair} {c : Fin n}, c ∈ (if p = p₀ then (univ : Finset (Fin n)) else ∅) → p = p₀ := fun h =>
    by_contra fun e => by simp [e] at h
  refine ⟨fun a k => by positivity, fun a k p x x' y y' hx hy => ?_, fun a k p ⟨c, hc⟩ => ?_, fun a k p x y c hx hc hy => ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ pos
    by_cases e : p₀ = p
    · subst e
      simp only [Function.update_self]
      exact Nat.cast_le.2 (lists_mono hx (Nat.sub_le_sub_left (card_le_card hy) g))
    · simp only [Function.update_of_ne e, le_refl]
  · obtain rfl := eq hc
    simp [lists]
  · obtain rfl := eq hc
    simp only [Function.update_self]
    by_cases hg : g ≤ y.card
    · refine .inr fun D hD => ?_
      rw [Nat.sub_eq_zero_of_le hg, lists_zero hx, Nat.cast_one, one_mul, mul_one, ← Nat.cast_pow, Nat.cast_le]
      refine (card_agree (p := p) (y := y) fun Δ hΔ Δ' hΔ' r d hd => hD Δ hΔ Δ' hΔ' r d ?_).trans
        (Nat.pow_le_pow_right Fintype.card_pos (by omega))
      by_cases e : r = p
      · exact .inr ⟨e, hd.resolve_left (not_not.2 e)⟩
      · exact .inl (by simp [e])
    · refine .inl ?_
      rw [← add_mul, card_insert_of_notMem hy, show g - y.card = g - (y.card + 1) + 1 by omega]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast lists_pascal hx _) pos

theorem lostKnownClaim : LostKnownClaim := by
  intro V f q n b F g σ
  have hC : (0 : ℝ) < Fintype.card (Digits V f q n b) := by exact_mod_cast Fintype.card_pos
  have each : ∀ p : Link V f q, ∑ Δ : Digits V f q n b, ind (∃ t, (Book.play F σ Δ Book.start t).fails p ≤ F ∧
      g ≤ ((Book.play F σ Δ Book.start t).known p).card) ≤
      Fintype.card (Digits V f q n b) * ((F + g).choose g / 2 ^ (g * b)) := fun p => by
    by_cases hg : g ≤ n
    swap
    · refine (sum_eq_zero fun Δ _ => ind_neg fun ⟨t, _, h⟩ => hg ?_).trans_le (by positivity)
      exact h.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))
    refine (Under.hit σ (weight_some F g p) (fun s => s.fails p ≤ F ∧ g ≤ (s.known p).card) fun s D hD e => ?_).all.trans ?_
    · rw [Nat.sub_eq_zero_of_le e.2, lists_zero e.1, Nat.cast_one, one_mul, ← Nat.cast_pow, Nat.cast_le]
      refine (card_agree (p := p) (y := s.known p) fun Δ hΔ Δ' hΔ' r d hd => ?_).trans
        (Nat.pow_le_pow_right Fintype.card_pos (by have := e.2; omega))
      by_cases e' : r = p
      · subst e'
        exact card_le_one.1 (mem_filter.1 (hd.resolve_left (not_not.2 rfl))).2.le _ (hD.1 Δ hΔ r d) _ (hD.1 Δ' hΔ' r d)
      · exact hD.2 Δ hΔ Δ' hΔ' r d (by simp [e'])
    · rw [mul_assoc, card_digit, prod_eq_single p (fun r _ e => by simp [e]) (fun e => absurd (mem_univ p) e), if_pos rfl, card_univ,
        Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      have e : (1 / 2 ^ b : ℝ) ^ n * (2 ^ b) ^ (n - g) = 1 / 2 ^ (g * b) := by
        conv_lhs => rw [← Nat.sub_add_cancel hg, pow_add, Nat.add_sub_cancel]
        rw [mul_comm g, pow_mul, one_div_pow, one_div_pow]
        field_simp
      rw [mul_left_comm, e, div_eq_mul_one_div ((F + g).choose g : ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((lists_mono le_rfl (Nat.sub_le _ _)).trans (lists_le F 0 g))) (by positivity)
  rw [chance_eq, div_le_iff₀ hC]
  calc _ ≤ ∑ Δ : Digits V f q n b, ∑ p : Link V f q, ind (∃ t, (Book.play F σ Δ Book.start t).fails p ≤ F ∧
          g ≤ ((Book.play F σ Δ Book.start t).known p).card) :=
        sum_le_sum fun Δ _ => ind_le (sum_nonneg fun _ _ => ind_nonneg _) fun ⟨t, p, h⟩ =>
          (ind_pos ⟨t, h⟩).ge.trans (single_le_sum (f := fun p : Link V f q => ind (∃ t, (Book.play F σ Δ Book.start t).fails p ≤ F ∧
            g ≤ ((Book.play F σ Δ Book.start t).known p).card)) (fun _ _ => ind_nonneg _) (mem_univ p))
    _ ≤ _ := by
        rw [sum_comm]
        refine (sum_le_sum fun p _ => each p).trans (le_of_eq ?_)
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        ring

end Glaze.Links

end
