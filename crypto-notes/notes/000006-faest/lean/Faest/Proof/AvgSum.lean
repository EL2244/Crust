/-! Finite sums of rationals over lists. -/
namespace Faest

attribute [simp] Rat.zero_add Rat.add_zero

/-- `Σ_{a ∈ l} f a` -/
def lsum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + lsum l f

/-- Indicator of a decidable or classical proposition. -/
noncomputable def ind (p : Prop) : Rat := open Classical in if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> grind
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> grind
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; split <;> split <;> grind
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  unfold ind; split <;> split <;> split <;> grind
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; split <;> split <;> split <;> grind
theorem ind_bool (b : Bool) : (if b then (1 : Rat) else 0) = ind (b = true) := by
  cases b <;> simp [ind]
theorem ind_ite (p : Prop) [Decidable p] : (if p then (1 : Rat) else 0) = ind p := by
  by_cases h : p <;> simp [ind, h]
theorem ind_le_of {p : Prop} {x : Rat} (h0 : 0 ≤ x) (h : p → 1 ≤ x) : ind p ≤ x := by
  unfold ind; split <;> grind

variable {α β : Type}

@[simp] theorem lsum_nil (f : α → Rat) : lsum [] f = 0 := rfl
@[simp] theorem lsum_cons (a : α) (l : List α) (f : α → Rat) : lsum (a :: l) f = f a + lsum l f := rfl

theorem lsum_append (l₁ l₂ : List α) (f : α → Rat) : lsum (l₁ ++ l₂) f = lsum l₁ f + lsum l₂ f := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem lsum_congr {l : List α} {f g : α → Rat} (h : ∀ a ∈ l, f a = g a) : lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem lsum_mono {l : List α} {f g : α → Rat} (h : ∀ a ∈ l, f a ≤ g a) : lsum l f ≤ lsum l g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp); have := ih fun b hb => h b (by simp [hb])
    simp only [lsum_cons]; grind

theorem lsum_add (l : List α) (f g : α → Rat) :
    lsum l (fun a => f a + g a) = lsum l f + lsum l g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul_left (l : List α) (c : Rat) (f : α → Rat) :
    lsum l (fun a => c * f a) = c * lsum l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul_right (l : List α) (c : Rat) (f : α → Rat) :
    lsum l (fun a => f a * c) = lsum l f * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_div (l : List α) (c : Rat) (f : α → Rat) :
    lsum l (fun a => f a / c) = lsum l f / c := by
  simp only [Rat.div_def]; exact lsum_mul_right l _ f

theorem lsum_const (l : List α) (c : Rat) : lsum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih, List.length_cons]; push_cast; grind

theorem lsum_zero (l : List α) : lsum l (fun _ => 0) = 0 := by simp [lsum_const]

theorem lsum_nonneg {l : List α} {f : α → Rat} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ lsum l f := by
  have := lsum_mono (f := fun _ => 0) h; rwa [lsum_zero] at this

theorem lsum_le_length_mul {l : List α} {f : α → Rat} {c : Rat} (h : ∀ a ∈ l, f a ≤ c) :
    lsum l f ≤ l.length * c := by
  have := lsum_mono (g := fun _ => c) h; rwa [lsum_const] at this

theorem le_lsum_of_mem {l : List α} {f : α → Rat} (h : ∀ a ∈ l, 0 ≤ f a) {a : α} (ha : a ∈ l) :
    f a ≤ lsum l f := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have h1 := h b (by simp)
    have h2 : ∀ a ∈ l, 0 ≤ f a := fun c hc => h c (by simp [hc])
    have h3 := lsum_nonneg h2
    rcases List.mem_cons.1 ha with rfl | ha
    · simp only [lsum_cons]; grind
    · have := ih h2 ha; simp only [lsum_cons]; grind

theorem lsum_map (l : List α) (g : α → β) (f : β → Rat) : lsum (l.map g) f = lsum l fun a => f (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem lsum_flatMap (l : List α) (g : α → List β) (f : β → Rat) :
    lsum (l.flatMap g) f = lsum l fun a => lsum (g a) f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lsum_append, ih]

theorem lsum_perm {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → Rat) : lsum l₁ f = lsum l₂ f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [lsum_cons]; grind
  | trans _ _ a b => rw [a, b]

theorem lsum_comm (l₁ : List α) (l₂ : List β) (f : α → β → Rat) :
    (lsum l₁ fun a => lsum l₂ fun b => f a b) = lsum l₂ fun b => lsum l₁ fun a => f a b := by
  induction l₁ with
  | nil => simp [lsum_zero]
  | cons a l ih => simp only [lsum_cons, ih, lsum_add]

theorem lsum_filter (l : List α) (p : α → Bool) (f : α → Rat) :
    lsum (l.filter p) f = lsum l fun a => if p a then f a else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem lsum_sublist {l₁ l₂ : List α} (h : l₁.Sublist l₂) {f : α → Rat} (hf : ∀ a ∈ l₂, 0 ≤ f a) :
    lsum l₁ f ≤ lsum l₂ f := by
  induction h with
  | slnil => simp
  | cons a _ ih =>
    have := hf a (by simp); have := ih fun b hb => hf b (by simp [hb]); simp only [lsum_cons]; grind
  | cons_cons a _ ih =>
    have := ih fun b hb => hf b (by simp [hb]); simp only [lsum_cons]; grind

/-- A duplicate-free list contained in another list has the smaller sum. -/
theorem lsum_le_of_subset {l₁ l₂ : List α} (hn : l₁.Nodup) (hs : ∀ a ∈ l₁, a ∈ l₂) {f : α → Rat}
    (hf : ∀ a ∈ l₂, 0 ≤ f a) : lsum l₁ f ≤ lsum l₂ f := by
  classical
  induction l₁ generalizing l₂ with
  | nil => exact lsum_nonneg hf
  | cons a l ih =>
    have ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rw [lsum_perm (List.perm_cons_erase (hs a (by simp)))]
    have := ih (l₂ := l₂.erase a) h2
      (fun b hb => (List.mem_erase_of_ne (by rintro rfl; exact h1 hb)).2 (hs b (by simp [hb])))
      (fun b hb => hf b (List.mem_of_mem_erase hb))
    simp only [lsum_cons]; grind

theorem lsum_ind_eq_countP (l : List α) (p : α → Bool) :
    lsum l (fun a => ind (p a = true)) = (l.countP p : Nat) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp only [lsum_cons, ih, ind_true h, List.countP_cons_of_pos h]; push_cast; grind
    · simp [ih, ind_false h, List.countP_cons_of_neg h]

/-- Union bound over a list. -/
theorem ind_exists_le (l : List α) (p : α → Prop) : ind (∃ a ∈ l, p a) ≤ lsum l fun a => ind (p a) := by
  apply ind_le_of (lsum_nonneg fun a _ => ind_nonneg _)
  rintro ⟨a, ha, hp⟩
  have := le_lsum_of_mem (f := fun a => ind (p a)) (fun a _ => ind_nonneg _) ha
  simpa [ind_true hp] using this

theorem lsum_ind_eq_of_nodup {l : List α} (hn : l.Nodup) (v : α) :
    lsum l (fun a => ind (a = v)) = ind (v ∈ l) := by
  induction l with
  | nil => simp [ind_false]
  | cons a l ih =>
    have ⟨h1, h2⟩ := List.nodup_cons.1 hn
    simp only [lsum_cons, ih h2]
    by_cases h : a = v
    · subst h; simp [ind_true, ind_false h1]
    · have : (v ∈ a :: l) ↔ v ∈ l := by simp; grind
      rw [ind_false h, ind_congr this]; simp

/-- If every `a ∈ l` (no duplicates) with `p a` lies in `s`, then `#p ≤ |s|`. -/
theorem lsum_ind_le_length {l s : List α} (hn : l.Nodup) {p : α → Prop} (h : ∀ a ∈ l, p a → a ∈ s) :
    lsum l (fun a => ind (p a)) ≤ s.length := by
  have h1 : lsum l (fun a => ind (p a)) ≤ lsum l fun a => lsum s fun v => ind (a = v) := by
    apply lsum_mono; intro a ha
    refine Rat.le_trans (ind_mono (q := ∃ v ∈ s, a = v) fun hp => ⟨a, h a ha hp, rfl⟩) (ind_exists_le _ _)
  rw [lsum_comm] at h1
  have h2 : (lsum s fun v => lsum l fun a => ind (a = v)) ≤ s.length * 1 :=
    lsum_le_length_mul fun v _ => by rw [lsum_ind_eq_of_nodup hn]; exact ind_le_one _
  grind

end Faest
