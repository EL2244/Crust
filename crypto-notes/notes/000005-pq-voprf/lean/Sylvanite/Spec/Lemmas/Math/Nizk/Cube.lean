import Sylvanite.Spec.Nizk.TailA
import Sylvanite.Spec.Lemmas.Eqns.Spec.Nizk.TailA
/-!
Full folding of a table over the Boolean cube as an `eqv`-weighted sum, plus facts on `reserved` indices, injective
`slot` placement, linearity of `dot`, and the folded row table `tabW`.
-/
open Polynomial Finset
namespace Sylvanite.Nizk

section Fold
variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

@[simp] theorem foldAll_nil (μ : ℕ) (T : ℕ → V) : foldAll μ ([] : List K) T = T := by
  cases μ <;> rfl

@[simp] theorem foldAll_cons (μ : ℕ) (r : K) (rs : List K) (T : ℕ → V) :
    foldAll (μ + 1) (r :: rs) T = foldAll μ rs (fold (2 ^ μ) r T) := rfl

theorem foldAll_snoc {μ : ℕ} {rs : List K} (h : rs.length < μ) (r : K) (T : ℕ → V) :
    foldAll μ (rs ++ [r]) T = fold (2 ^ (μ - rs.length - 1)) r (foldAll μ rs T) := by
  induction rs generalizing μ T with
  | nil => obtain ⟨μ, rfl⟩ : ∃ n, μ = n + 1 := ⟨μ - 1, by simp at h; omega⟩; simp
  | cons s rs ih =>
    obtain ⟨μ, rfl⟩ : ∃ n, μ = n + 1 := ⟨μ - 1, by simp at h; omega⟩
    simp only [List.cons_append, foldAll_cons, List.length_cons] at h ⊢
    rw [ih (by omega), Nat.add_sub_add_right]

theorem foldAll_map (f : V →ₗ[K] V') (μ : ℕ) (rs : List K) (T : ℕ → V) (i : ℕ) :
    foldAll μ rs (fun j => f (T j)) i = f (foldAll μ rs T i) := by
  induction rs generalizing μ T with
  | nil => simp
  | cons s rs ih =>
    cases μ with
    | zero => rfl
    | succ μ =>
      simp only [foldAll_cons]
      rw [← ih]; congr 1; funext j; simp [fold]

theorem foldAll_add (μ : ℕ) (rs : List K) (T T' : ℕ → V) :
    foldAll μ rs (T + T') = foldAll μ rs T + foldAll μ rs T' := by
  induction rs generalizing μ T T' with
  | nil => simp
  | cons s rs ih =>
    cases μ with
    | zero => rfl
    | succ μ =>
      simp only [foldAll_cons]
      rw [← ih]; congr 1; funext j; simp only [fold, Pi.add_apply, smul_sub, smul_add]; abel

theorem foldAll_smul (μ : ℕ) (rs : List K) (c : K) (T : ℕ → V) :
    foldAll μ rs (c • T) = c • foldAll μ rs T := by
  funext i
  exact foldAll_map (c • LinearMap.id : V →ₗ[K] V) μ rs T i

theorem eqv_cons_low {μ i : ℕ} (hi : i < 2 ^ μ) (r : K) (rs : List K) :
    eqv (μ + 1) (r :: rs) i = (1 - r) * eqv μ rs i := by
  unfold eqv
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp [Nat.testBit_lt_two_pow hi]
  · refine prod_congr rfl fun j _ => ?_
    rw [show μ + 1 - 1 - (j + 1) = μ - 1 - j by omega]; simp

theorem eqv_cons_high {μ i : ℕ} (hi : i < 2 ^ μ) (r : K) (rs : List K) :
    eqv (μ + 1) (r :: rs) (2 ^ μ + i) = r * eqv μ rs i := by
  unfold eqv
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
  · refine prod_congr rfl fun j hj => ?_
    rw [show μ + 1 - 1 - (j + 1) = μ - 1 - j by omega,
      Nat.testBit_two_pow_add_gt (by have := mem_range.1 hj; omega)]; simp

/-- A partly folded table as a combination of the entries with the same low bits. -/
theorem foldAll_eq_sum_partial {j : ℕ} (s : ℕ) {rs : List K} (h : rs.length = j) (T : ℕ → V)
    (i : ℕ) : foldAll (j + s) rs T i = ∑ b ∈ range (2 ^ j), eqv j rs b • T (b * 2 ^ s + i) := by
  induction rs generalizing j T with
  | nil => subst h; simp [eqv]
  | cons r rs ih =>
    obtain rfl : j = rs.length + 1 := h.symm
    rw [show rs.length + 1 + s = (rs.length + s) + 1 by omega, foldAll_cons, ih rfl,
      pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    rw [eqv_cons_low (mem_range.1 hb), eqv_cons_high (mem_range.1 hb), fold,
      show (2 ^ rs.length + b) * 2 ^ s + i = b * 2 ^ s + i + 2 ^ (rs.length + s) by ring]
    module

theorem foldAll_eq_sum {μ : ℕ} {rs : List K} (h : rs.length = μ) (T : ℕ → V) :
    foldAll μ rs T 0 = ∑ i ∈ range (2 ^ μ), eqv μ rs i • T i := by
  simpa using foldAll_eq_sum_partial 0 h T 0

theorem eqv_ne_zero {μ : ℕ} {rs : List K} (hl : rs.length = μ) (h : ∀ r ∈ rs, r ≠ 0 ∧ r ≠ 1)
    (i : ℕ) : eqv μ rs i ≠ 0 := by
  refine prod_ne_zero_iff.2 fun j hj => ?_
  have hj' : j < rs.length := hl ▸ mem_range.1 hj
  have := h _ (List.getElem_mem hj')
  rw [List.getD_eq_getElem _ _ hj']
  split
  · exact this.1
  · exact sub_ne_zero.2 this.2.symm

end Fold

/-! ### Reserved points -/

theorem reserved_zero (μ : ℕ) : reserved μ 0 = some 0 := by simp [reserved]

theorem top_ne_zero {μ : ℕ} (h : 1 ≤ μ) : 2 ^ μ - 1 ≠ 0 := by
  have := Nat.one_lt_two_pow (n := μ) (by omega); omega

theorem reserved_top {μ : ℕ} (h : 1 ≤ μ) : reserved μ (2 ^ μ - 1) = some 1 := by
  simp [reserved, top_ne_zero h]

theorem reserved_cases {μ i c : ℕ} (h : reserved μ i = some c) :
    (i = 0 ∧ c = 0) ∨ (i = 2 ^ μ - 1 ∧ c = 1) ∨ ∃ j, 1 ≤ j ∧ j < μ ∧
      ((i = 2 ^ (μ - j) ∧ c = 2 * j) ∨ (i = 2 ^ μ - 1 - 2 ^ (μ - j) ∧ c = 2 * j + 1)) := by
  unfold reserved at h
  split_ifs at h with h0 h1
  · exact .inl ⟨h0, by simpa using h.symm⟩
  · exact .inr (.inl ⟨h1, by simpa using h.symm⟩)
  · obtain ⟨j, hj, h⟩ := List.exists_of_findSome?_eq_some h
    rw [List.mem_range'_1] at hj
    refine .inr (.inr ⟨j, hj.1, by omega, ?_⟩)
    split_ifs at h with h2 h3
    · exact .inl ⟨h2, by simpa using h.symm⟩
    · exact .inr ⟨h3, by simpa using h.symm⟩

theorem reserved_lt {μ i c : ℕ} (hμ : 1 ≤ μ) (h : reserved μ i = some c) : c < 2 * μ := by
  rcases reserved_cases h with h | h | ⟨j, _, _, h | h⟩ <;> omega

theorem reserved_isSome {μ j i : ℕ} (h1 : 1 ≤ j) (h2 : j < μ)
    (hi : i = 2 ^ (μ - j) ∨ i = 2 ^ μ - 1 - 2 ^ (μ - j)) : (reserved μ i).isSome := by
  unfold reserved
  split_ifs
  · rfl
  · rfl
  · rw [List.findSome?_isSome_iff]
    refine ⟨j, by rw [List.mem_range'_1]; omega, ?_⟩
    split_ifs with h h'
    · rfl
    · rfl
    · tauto

private theorem pow_facts {μ j : ℕ} (h1 : 1 ≤ j) (h2 : j < μ) :
    ∃ a b, 2 ^ (μ - j) = 2 * a ∧ 2 ^ μ = 2 * b ∧ 1 ≤ a ∧ 2 * a ≤ b := by
  refine ⟨2 ^ (μ - j - 1), 2 ^ (μ - 1), ?_, ?_, Nat.one_le_two_pow, ?_⟩
  · rw [← pow_succ']; congr 1; omega
  · rw [← pow_succ']; congr 1; omega
  · rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem reserved_unit {μ j : ℕ} (h1 : 1 ≤ j) (h2 : j < μ) :
    reserved μ (2 ^ (μ - j)) = some (2 * j) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (reserved_isSome h1 h2 (.inl rfl))
  obtain ⟨a, b, ha, hb, h3, h4⟩ := pow_facts h1 h2
  rcases reserved_cases hc with h | h | ⟨j', h5, h6, h | h⟩
  · omega
  · omega
  · have := Nat.pow_right_injective (le_refl 2) h.1
    rw [hc, h.2]; congr 2; omega
  · obtain ⟨a', b', ha', hb', _, _⟩ := pow_facts h5 h6
    omega

theorem reserved_compl {μ j : ℕ} (h1 : 1 ≤ j) (h2 : j < μ) :
    reserved μ (2 ^ μ - 1 - 2 ^ (μ - j)) = some (2 * j + 1) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (reserved_isSome h1 h2 (.inr rfl))
  obtain ⟨a, b, ha, hb, h3, h4⟩ := pow_facts h1 h2
  rcases reserved_cases hc with h | h | ⟨j', h5, h6, h | h⟩
  · omega
  · omega
  · obtain ⟨a', b', ha', hb', _, _⟩ := pow_facts h5 h6
    omega
  · obtain ⟨a', b', ha', hb', _, _⟩ := pow_facts h5 h6
    have := Nat.pow_right_injective (le_refl 2) (show 2 ^ (μ - j) = 2 ^ (μ - j') by omega)
    rw [hc, h.2]; congr 3; omega

theorem length_unreserved {μ : ℕ} (hμ : 1 ≤ μ) :
    2 ^ μ ≤ ((List.range (2 ^ μ)).filter fun i => (reserved μ i).isNone).length + 2 * μ := by
  have h1 := List.length_eq_length_filter_add (l := List.range (2 ^ μ))
    fun i => (reserved μ i).isNone
  have h2 : ((List.range (2 ^ μ)).filter fun i => !(reserved μ i).isNone).length ≤ 2 * μ := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine le_trans (card_le_card_of_injOn (t := range (2 * μ)) (fun i => (reserved μ i).getD 0)
      ?_ ?_) (by simp)
    · intro i hi
      obtain ⟨c, hc⟩ : ∃ c, reserved μ i = some c := Option.isSome_iff_exists.1 (by
        simp at hi; simp [hi.2])
      simpa [hc] using reserved_lt hμ hc
    · intro i hi i' hi' h
      obtain ⟨c, hc⟩ : ∃ c, reserved μ i = some c := Option.isSome_iff_exists.1 (by
        simp at hi; simp [hi.2])
      obtain ⟨c', hc'⟩ : ∃ c, reserved μ i' = some c := Option.isSome_iff_exists.1 (by
        simp at hi'; simp [hi'.2])
      simp only [hc, hc', Option.getD_some] at h
      subst h
      rcases reserved_cases hc with h | h | ⟨j, _, _, h | h⟩ <;>
        rcases reserved_cases hc' with h' | h' | ⟨j', _, _, h' | h'⟩ <;>
        first | omega | (obtain rfl : j = j' := by omega
                         rw [h.1, h'.1])
  simp only [List.length_range] at h1
  omega

section Slot
variable {μ m : ℕ} (hμ : 1 ≤ μ) (hm : m + 2 * μ ≤ 2 ^ μ)
include hμ hm

theorem slot_mem (r : Fin m) : slot μ r < 2 ^ μ ∧ reserved μ (slot μ r) = none := by
  have hl := length_unreserved hμ
  have hr : r.val < ((List.range (2 ^ μ)).filter fun i => (reserved μ i).isNone).length := by
    have := r.2; omega
  have := List.getElem_mem hr
  rw [← List.getD_eq_getElem _ 0 hr] at this
  simpa [slot] using this

theorem slot_lt (r : Fin m) : slot μ r < 2 ^ μ := (slot_mem hμ hm r).1
theorem slot_reserved (r : Fin m) : reserved μ (slot μ r) = none := (slot_mem hμ hm r).2

theorem slot_ne_zero (r : Fin m) : slot μ r ≠ 0 := fun h => by
  have := slot_reserved hμ hm r; rw [h, reserved_zero] at this; cases this

theorem slot_ne_top (r : Fin m) : slot μ r ≠ 2 ^ μ - 1 := fun h => by
  have := slot_reserved hμ hm r; rw [h, reserved_top hμ] at this; cases this

theorem slot_injective : Function.Injective fun r : Fin m => slot μ r := by
  intro r r' h
  have hl := length_unreserved hμ
  have hr := r.2
  have hr' := r'.2
  simp only [slot] at h
  rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)] at h
  exact Fin.ext ((List.nodup_range.filter _).getElem_inj_iff.1 h)

end Slot

namespace TailA
variable {F K : Type} [Field F] [Field K] [Algebra F K] {m k μ : ℕ}

theorem dot_add_left (a a' : Fin k → K) (p : K[X]) : dot (a + a') p = dot a p + dot a' p := by
  simp [dot, add_mul, sum_add_distrib]
theorem dot_add_right (a : Fin k → K) (p p' : K[X]) : dot a (p + p') = dot a p + dot a p' := by
  simp [dot, mul_add, sum_add_distrib]
theorem dot_sub_left (a a' : Fin k → K) (p : K[X]) : dot (a - a') p = dot a p - dot a' p := by
  simp [dot, sub_mul]
theorem dot_sub_right (a : Fin k → K) (p p' : K[X]) : dot a (p - p') = dot a p - dot a p' := by
  simp [dot, mul_sub]
theorem dot_smul_left (r : K) (a : Fin k → K) (p : K[X]) : dot (r • a) p = r * dot a p := by
  simp [dot, mul_sum, mul_assoc]
theorem dot_smul_right (r : K) (a : Fin k → K) (p : K[X]) : dot a (r • p) = r * dot a p := by
  simp [dot, mul_sum, mul_left_comm]
@[simp] theorem dot_zero_right (a : Fin k → K) : dot a (0 : K[X]) = 0 := by simp [dot]

theorem dot_unit {c : ℕ} (hc : c < k) (p : K[X]) :
    dot (fun c' : Fin k => if c'.val = c then (1 : K) else 0) p = p.coeff c := by
  rw [dot, sum_eq_single ⟨c, hc⟩]
  · simp
  · intro b _ hb; rw [if_neg fun h => hb (Fin.ext h), zero_mul]
  · simp

variable (hμ : 1 ≤ μ) (hm : m + 2 * μ ≤ 2 ^ μ)
include hμ hm

theorem tabA_slot (a : Fin m → Fin k → K) (r : Fin m) : tabA μ a (slot μ r) = a r := by
  simp only [tabA, slot_reserved hμ hm r]
  rw [sum_eq_single r]
  · simp
  · intro b _ hb; exact if_neg fun h => hb (slot_injective hμ hm h)
  · simp

/-- A sum over the cube of a function of the row table that vanishes on the zero row. -/
theorem sum_tabW {M : Type} [AddCommMonoid M] (φ : ℕ → K[X] →+ M) (P : Fin m → F[X])
    (u₀ u₁ : K[X]) :
    ∑ i ∈ range (2 ^ μ), φ i (tabW μ P u₀ u₁ i) =
      ∑ r : Fin m, φ (slot μ r) ((P r).map (algebraMap F K)) + φ 0 u₀ + φ (2 ^ μ - 1) u₁ := by
  have key : ∀ i, φ i (tabW μ P u₀ u₁ i) =
      ∑ r : Fin m, (if slot μ r = i then φ i ((P r).map (algebraMap F K)) else 0)
        + (if 0 = i then φ i u₀ else 0) + (if 2 ^ μ - 1 = i then φ i u₁ else 0) := by
    intro i
    unfold tabW
    by_cases h0 : i = 0
    · subst h0; simp [slot_ne_zero hμ hm, top_ne_zero hμ]
    by_cases h1 : i = 2 ^ μ - 1
    · subst h1; simp [slot_ne_top hμ hm, top_ne_zero hμ, (top_ne_zero hμ).symm]
    simp [h0, h1, Ne.symm h0, Ne.symm h1, map_sum, apply_ite (φ i)]
  have hp : 0 < 2 ^ μ := Nat.two_pow_pos μ
  simp only [key, sum_add_distrib, sum_ite_eq, mem_range]
  rw [sum_comm, if_pos hp, if_pos (by omega)]
  simp [slot_lt hμ hm]

/-- The fully folded row table. -/
theorem foldAll_tabW {rs : List K} (h : rs.length = μ) (P : Fin m → F[X]) (u₀ u₁ : K[X]) :
    foldAll μ rs (tabW μ P u₀ u₁) 0 =
      ∑ r : Fin m, eqv μ rs (slot μ r) • (P r).map (algebraMap F K) + eqv μ rs 0 • u₀
        + eqv μ rs (2 ^ μ - 1) • u₁ := by
  rw [foldAll_eq_sum h]
  exact sum_tabW hμ hm (fun i => DistribSMul.toAddMonoidHom K[X] (eqv μ rs i)) P u₀ u₁

end TailA
end Sylvanite.Nizk
