import LowerBounds.Common.Oracle
/-! # Averages over uniform choices

Proofs on uniform oracles are shorter with averages of real functions than with counts. This file gives the average
`avg`, the indicator `ind` and their rules: linearity, order, exchange of two averages, products over independent
coordinates (`avg_pi_prod`), and redrawing one value or several values of a uniform function (`avg_update`,
`avg_extend`). It ends with the fact that a value is new when its point is first queried (`fresh_union`). -/
noncomputable section
namespace LowerBounds.Oracle
open Classical Function Finset

/-- The average of `f` over a finite type. -/
def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α
/-- One if `p` holds, and zero if not. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

section Ind
variable {p r : Prop}
@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_pos (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_neg (h : ¬p) : ind p = 0 := by simp [ind, h]
theorem ind_nonneg : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_and : ind (p ∧ r) = ind p * ind r := by unfold ind; by_cases p <;> by_cases r <;> simp [*]
theorem ind_not : ind (¬p) = 1 - ind p := by unfold ind; by_cases p <;> simp [*]
theorem ind_mono (h : p → r) : ind p ≤ ind r := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg
theorem ind_congr (h : p ↔ r) : ind p = ind r := by rw [propext h]
theorem ind_exists_le {ι : Type} (s : Finset ι) (E : ι → Prop) : ind (∃ i ∈ s, E i) ≤ ∑ i ∈ s, ind (E i) := by
  by_cases h : ∃ i ∈ s, E i
  · obtain ⟨i, hi, hE⟩ := h
    rw [ind_pos ⟨i, hi, hE⟩, ← ind_pos hE]
    exact single_le_sum (f := fun i => ind (E i)) (fun _ _ => ind_nonneg) hi
  · rw [ind_neg h]; exact sum_nonneg fun _ _ => ind_nonneg
theorem ind_forall {ι : Type} [Fintype ι] (E : ι → Prop) : ind (∀ i, E i) = ∏ i, ind (E i) := by
  by_cases h : ∀ i, E i
  · rw [ind_pos h, prod_eq_one fun i _ => ind_pos (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [ind_neg h, prod_eq_zero (mem_univ i) (ind_neg hi)]
/-- Events that exclude one another add up to at most an event that each implies. -/
theorem sum_ind_le {ι : Type} (s : Finset ι) (E : ι → Prop) (hE : ∀ i ∈ s, E i → p)
    (hd : ∀ i ∈ s, ∀ j ∈ s, E i → E j → i = j) : ∑ i ∈ s, ind (E i) ≤ ind p := by
  by_cases h : ∃ i ∈ s, E i
  · obtain ⟨i, hi, hEi⟩ := h
    rw [sum_eq_single_of_mem i hi fun j hj hne => ind_neg fun hEj => hne (hd j hj i hi hEj hEi),
      ind_pos hEi, ind_pos (hE i hi hEi)]
  · rw [sum_eq_zero fun i hi => ind_neg fun hEi => h ⟨i, hi, hEi⟩]; exact ind_nonneg
end Ind

section Avg
variable {α β ι : Type} [Fintype α] [Fintype β] {f g : α → ℝ}
theorem pr_eq (E : α → Prop) : pr E = avg fun x => ind (E x) := by
  simp only [pr, avg, ind, sum_boole]
theorem avg_mono (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
theorem avg_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)
theorem avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, this]
theorem avg_add : avg (fun x => f x + g x) = avg f + avg g := by simp [avg, sum_add_distrib, add_div]
theorem avg_sub : avg (fun x => f x - g x) = avg f - avg g := by simp [avg, sum_sub_distrib, sub_div]
theorem avg_mul_left (c : ℝ) : avg (fun x => c * f x) = c * avg f := by simp [avg, ← mul_sum, mul_div_assoc]
theorem avg_mul_right (c : ℝ) : avg (fun x => f x * c) = avg f * c := by
  simp only [mul_comm _ c, avg_mul_left]
theorem avg_sum (s : Finset ι) (F : ι → α → ℝ) : avg (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, avg (F i) := by
  simp only [avg, ← sum_div]; rw [sum_comm]
theorem avg_prod (F : α × β → ℝ) : avg F = avg fun a => avg fun b => F (a, b) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, ← sum_div, Nat.cast_mul]
  rw [div_div, mul_comm]
theorem avg_comm (F : α → β → ℝ) : (avg fun a => avg fun b => F a b) = avg fun b => avg fun a => F a b := by
  simp only [avg, ← sum_div]; rw [sum_comm, div_div, div_div, mul_comm]
theorem avg_bij {Φ : α → α} (hΦ : Bijective Φ) (f : α → ℝ) : avg (fun x => f (Φ x)) = avg f := by
  unfold avg; rw [← Equiv.sum_comp (Equiv.ofBijective Φ hΦ) f]; rfl
theorem avg_le [Nonempty α] {c : ℝ} (h : ∀ x, f x ≤ c) : avg f ≤ c := (avg_mono h).trans (avg_const c).le
theorem le_avg [Nonempty α] {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ avg f := (avg_const c).ge.trans (avg_mono h)
theorem pr_nonneg (E : α → Prop) : 0 ≤ pr E := by rw [pr_eq]; exact avg_nonneg fun _ => ind_nonneg
theorem pr_mono {E F : α → Prop} (h : ∀ x, E x → F x) : pr E ≤ pr F := by
  rw [pr_eq, pr_eq]; exact avg_mono fun x => ind_mono (h x)
theorem pr_exists_le (s : Finset ι) (E : ι → α → Prop) : pr (fun x => ∃ i ∈ s, E i x) ≤ ∑ i ∈ s, pr (E i) := by
  simp only [pr_eq]; rw [← avg_sum]; exact avg_mono fun x => ind_exists_le s fun i => E i x

/-- Independent coordinates: the average of a product is the product of the averages. -/
theorem avg_pi_prod [Fintype ι] [DecidableEq ι] (F : ι → α → ℝ) :
    avg (fun t : ι → α => ∏ i, F i (t i)) = ∏ i, avg (F i) := by
  simp only [avg, prod_div_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  rw [Fintype.prod_sum]

/-- An average over pairs whose second part plays no role. -/
theorem avg_fst [Nonempty β] (f : α → ℝ) : avg (fun p : α × β => f p.1) = avg f := by
  rw [avg_prod]; simp only [avg_const]
end Avg

section Redraw
variable {X Y ι : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- Redrawing the value at one point leaves a uniform function uniform. -/
theorem avg_update (x : X) (f : (X → Y) → ℝ) : avg f = avg fun H => avg fun y => f (update H x y) := by
  let Ψ : (X → Y) × Y → (X → Y) × Y := fun p => (update p.1 x p.2, p.1 x)
  have hΨ : Involutive Ψ := by rintro ⟨H, y⟩; simp [Ψ]
  rw [← avg_prod fun p : (X → Y) × Y => f (update p.1 x p.2), ← avg_fst (β := Y) f]
  exact (avg_bij hΨ.bijective fun p => f p.1).symm

/-- Redrawing the values at several distinct points leaves a uniform function uniform. -/
theorem avg_extend [Fintype ι] [DecidableEq ι] {e : ι → X} (he : Injective e) (f : (X → Y) → ℝ) :
    avg f = avg fun H => avg fun T : ι → Y => f (extend e T H) := by
  let Ψ : (X → Y) × (ι → Y) → (X → Y) × (ι → Y) := fun p => (extend e p.2 p.1, p.1 ∘ e)
  have hΨ : Involutive Ψ := by
    rintro ⟨H, T⟩
    refine Prod.ext (funext fun x => ?_) (funext fun i => ?_)
    · by_cases h : ∃ i, e i = x
      · obtain ⟨i, rfl⟩ := h; simp [Ψ, he.extend_apply]
      · simp [Ψ, extend_apply' _ _ _ h]
    · simp [Ψ, he.extend_apply]
  rw [← avg_prod fun p : (X → Y) × (ι → Y) => f (extend e p.2 p.1), ← avg_fst (β := ι → Y) f]
  exact (avg_bij hΨ.bijective fun p => f p.1).symm

/-- **Fresh values.** Let a tree make at most `q` queries on each run, and let the value at each point meet `E` with
probability at most `β`. Then the value at some queried point meets `E` with probability at most `q β`. The run may
choose each point from all that it has seen, but a value is new when its point is first queried. -/
theorem fresh_union {L O : Type} (P : Tree L X Y O) (q : ℕ) (hq : ∀ H, (P.tr H).length ≤ q) (E : X → Y → Prop)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : ∀ x, pr (E x) ≤ β) :
    pr (fun H : X → Y => ∃ e ∈ P.tr H, E e.1 (H e.1)) ≤ q * β := by
  let pts : (X → Y) → List X := fun H => (P.tr H).map Prod.fst
  -- New k x H: the point of query number k is x, and no earlier query was at x.
  let New : ℕ → X → (X → Y) → Prop := fun k x H => (pts H)[k]? = some x ∧ x ∉ (pts H).take k
  have one : ∀ k x H y, New k x H → New k x (update H x y) := by
    intro k x H y hH
    have h1 := Tree.tr_take_congr H (update H x y) P k fun e he => by
      have : e.1 ≠ x := fun h => hH.2 (by
        rw [← h]; simp only [pts, ← List.map_take]; exact List.mem_map.2 ⟨e, he, rfl⟩)
      simp [update_of_ne this]
    have h2 : (pts (update H x y)).take (k + 1) = (pts H).take (k + 1) := by simp only [pts, ← List.map_take, h1]
    have h3 : ∀ l : List X, l[k]? = (l.take (k + 1))[k]? := fun l => by simp
    have h4 : ∀ l : List X, l.take k = (l.take (k + 1)).take k := fun l => by simp [List.take_take]
    exact ⟨by rw [h3, h2, ← h3]; exact hH.1, by rw [h4, h2, ← h4]; exact hH.2⟩
  have inv : ∀ k x H y, New k x (update H x y) ↔ New k x H := fun k x H y =>
    ⟨fun h => by simpa using one k x _ (H x) h, one k x H y⟩
  have step : ∀ k, pr (fun H => ∃ x ∈ (univ : Finset X), New k x H ∧ E x (H x)) ≤ β := by
    intro k
    refine (pr_exists_le _ _).trans ?_
    calc ∑ x, pr (fun H => New k x H ∧ E x (H x)) ≤ ∑ x, avg (fun H => ind (New k x H)) * β := by
          refine sum_le_sum fun x _ => ?_
          rw [pr_eq, avg_update x, ← avg_mul_right]
          refine avg_mono fun H => ?_
          simp only [ind_and, inv, update_self, avg_mul_left]
          exact mul_le_mul_of_nonneg_left ((pr_eq _).symm.trans_le (hβ x)) ind_nonneg
      _ = avg (fun H => ∑ x, ind (New k x H)) * β := by rw [← sum_mul, avg_sum]
      _ ≤ 1 * β := by
          refine mul_le_mul_of_nonneg_right (avg_le fun H => ?_) hβ0
          exact (sum_ind_le (p := True) _ _ (fun _ _ _ => trivial) fun x _ x' _ h h' =>
            Option.some_injective _ (h.1.symm.trans h'.1)).trans ind_le_one
      _ = β := one_mul β
  calc _ ≤ pr (fun H => ∃ k ∈ range q, ∃ x ∈ (univ : Finset X), New k x H ∧ E x (H x)) := by
        refine pr_mono ?_
        rintro H ⟨e, he, hE⟩
        have hin : e.1 ∈ pts H := List.mem_map.2 ⟨e, he, rfl⟩
        have hlt := List.idxOf_lt_length_iff.2 hin
        have hl : (pts H).length ≤ q := by simpa [pts] using hq H
        refine ⟨(pts H).idxOf e.1, mem_range.2 (by omega), e.1, mem_univ _, ⟨List.getElem?_idxOf hin, ?_⟩, hE⟩
        rw [List.mem_take_iff_idxOf_lt hin]; exact lt_irrefl _
    _ ≤ ∑ _k ∈ range q, β := (pr_exists_le _ _).trans (sum_le_sum fun k _ => step k)
    _ = q * β := by simp
end Redraw
end LowerBounds.Oracle
