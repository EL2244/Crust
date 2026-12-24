import LowerBounds.CoinStores.Witness.Linear

/-! # A store of pair products at 17 of 25, and a control -/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.CoinStores.Witness

open Finset LowerBounds.Entropy Moulin
open scoped Classical

section
variable (R : Type) [CommRing R] [Fintype R] (N : ℕ)

/-- Uniform secrets and one uniform mask for each ordered pair. The lower party of a pair adds the product. -/
def masked : PairStore R N (flat ((Fin N → R) × (Fin N → Fin N → R))) where
  K _ := R × (Fin N → R)
  store ω i := (ω.1 i, fun j => ω.2 i j - ω.2 j i + if i < j then ω.1 i * ω.1 j else 0)
  secret _ k := k.1
  share _ j k := k.2 j
  products ω _ i j hij := by
    rcases lt_or_gt_of_ne hij with h | h
    · simp only [if_pos h, if_neg h.not_gt]; ring
    · simp only [if_pos h, if_neg h.not_gt]; ring

/-- A move of the secret of `h` by `δ`, with the masks that hide it from all others. -/
def move (h : Fin N) (δ : R) (ω : (Fin N → R) × (Fin N → Fin N → R)) : (Fin N → R) × (Fin N → Fin N → R) :=
  (fun i => ω.1 i + if i = h then δ else 0, fun i j => ω.2 i j - if i < j ∧ j = h then ω.1 i * δ else 0)

theorem move_move (h : Fin N) (δ : R) (ω : (Fin N → R) × (Fin N → Fin N → R)) : move R N h (-δ) (move R N h δ ω) = ω := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · simp only [move]; split_ifs <;> ring
  · simp only [move]
    by_cases hj : i < j ∧ j = h
    · rw [if_pos hj, if_pos hj, if_neg (hj.2 ▸ hj.1.ne)]; ring
    · rw [if_neg hj, if_neg hj]; ring

theorem store_move (h : Fin N) (δ : R) (ω : (Fin N → R) × (Fin N → Fin N → R)) (i : Fin N) (hi : i ≠ h) :
    (masked R N).store (move R N h δ ω) i = (masked R N).store ω i := by
  refine Prod.ext (by simp [masked, move, hi]) (funext fun j => ?_)
  simp only [masked, move, hi, and_false, if_false]
  by_cases h2 : j = h
  · subst h2
    simp only [and_true, if_true]
    split_ifs <;> ring
  · simp only [h2, and_false, if_false, add_zero, sub_zero]

theorem masked_hides (t : ℕ) : (masked R N).Hides t := by
  intro h C hC _ a k
  let X := fun ω => ((masked R N).secret h ((masked R N).store ω h), fun i : C => (masked R N).store ω i)
  have same : ∀ b, mass (flat _) X (b, k) = mass (flat _) X (a, k) := fun b => by
    refine mass_equiv ⟨move R N h (a - b), move R N h (-(a - b)), move_move R N h _, fun ω => ?_⟩ (fun _ => rfl) X
      fun ω => ?_
    · simpa using move_move R N h (-(a - b)) ω
    · have e : (fun i : C => (masked R N).store (move R N h (a - b) ω) i) = fun i : C => (masked R N).store ω i :=
        funext fun i => store_move R N h _ ω i fun e => hC (e ▸ i.2)
      simp only [X, Equiv.coe_fn_mk, e, Prod.mk.injEq]
      refine and_congr_left fun _ => ?_
      show ω.1 h = b ↔ ω.1 h + (if h = h then a - b else 0) = a
      rw [if_pos rfl]
      exact ⟨fun e => by rw [e]; ring, fun e => by linear_combination e⟩
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_div_iff hR, mass_eq_wt (fun ω (i : C) => (masked R N).store ω i),
    wt_split_fintype fun ω => (masked R N).secret h ((masked R N).store ω h),
    sum_congr rfl (g := fun _ => mass (flat _) X (a, k)) fun b _ => by
      rw [← same b, mass_eq_wt]
      exact wt_congr fun ω _ => by simp only [X, Prod.mk.injEq, and_comm], sum_const, card_univ, nsmul_eq_mul, mul_comm]

end

/-- At 17 of 25, modulo `P`, a store of pair products hides each secret from 16 others. -/
theorem pair_store_real : ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (s : PairStore (ZMod P) 25 w),
    IsProb w ∧ s.Hides (17 - 1) :=
  ⟨_, _, _, masked _ 25, flat_prob _, masked_hides _ 25 _⟩

/-- Two parties, of which the first also holds the secret of the second. -/
def bare (R : Type) [CommRing R] [Fintype R] : PairStore R 2 (flat (Fin 2 → R)) where
  K _ := Fin 2 → R
  store ω i := if i = 0 then ω else fun _ => ω 1
  secret i k := k i
  share i _ k := if i = 0 then k 0 * k 1 else 0
  products ω _ i j hij := by fin_cases i <;> fin_cases j <;> simp_all [mul_comm]

/-- Control: hiding from `T - 2` others is not enough. At `N = T = 2`, modulo 7, each secret is uniform, and one value of a
store has a chance over `1/7^2`. -/
theorem weaker_hiding : (bare (ZMod 7)).Hides (2 - 2) ∧
    1 / (Fintype.card (ZMod 7) : ℝ) ^ 2 < mass (flat (Fin 2 → ZMod 7)) (fun ω => (bare (ZMod 7)).store ω 1) fun _ => 0 := by
  have count : ∀ {α : Type} (X : (Fin 2 → ZMod 7) → α) (a : α) (E : (Fin 2 → ZMod 7) → Prop) [DecidablePred E],
      (∀ ω, X ω = a ↔ E ω) → mass (flat (Fin 2 → ZMod 7)) X a = (univ.filter E).card / 49 := fun X a E _ h => by
    rw [mass, filter_congr fun ω _ => h ω]
    simp [flat, div_eq_mul_inv]
  refine ⟨fun h C _ hC a k => ?_, ?_⟩
  · obtain rfl := card_eq_zero.1 hC
    have e : ∀ ω : Fin 2 → ZMod 7, (fun i : (∅ : Finset (Fin 2)) => (bare (ZMod 7)).store ω i) = k := fun ω =>
      funext fun i => absurd i.2 (notMem_empty _)
    rw [count _ _ (fun ω => ω h = a) fun ω => by
        rw [Prod.mk.injEq, e, and_iff_left rfl]; fin_cases h <;> rfl,
      count _ _ (fun _ => True) fun ω => by simp [e],
      show (univ.filter fun ω : Fin 2 → ZMod 7 => ω h = a).card = 7 from by revert h a; decide +kernel]
    norm_num
  · refine lt_of_lt_of_eq ?_ (count _ _ (fun ω => ω 1 = 0) fun ω =>
      ⟨fun e => congrFun e 0, fun e => funext fun _ => e⟩).symm
    rw [show (univ.filter fun ω : Fin 2 → ZMod 7 => ω 1 = 0).card = 7 from by decide +kernel]
    norm_num

end LowerBounds.CoinStores.Witness

end
