set_option linter.unusedSectionVars false

namespace MM
open Lean.Grind

/-- A type with a duplicate-free list of all its elements. -/
class FinT (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ a, a ∈ elems

/-- All elements of a finite type. -/
abbrev univ (α : Type) [FinT α] : List α := FinT.elems

/-- The number of elements. -/
def card (α : Type) [FinT α] : Nat := (univ α).length

open Classical in
/-- The number of elements that satisfy p. The probability of p under the uniform law is cnt p / card α. -/
noncomputable def cnt {α : Type} [FinT α] (p : α → Prop) : Nat :=
  (univ α).countP fun a => decide (p a)

/-- Under the uniform law on α the event p has chance at most a / b. -/
def PrLe {α : Type} [FinT α] (p : α → Prop) (a b : Nat) : Prop := cnt p * b ≤ a * card α

def nsum {α : Type} [FinT α] (g : α → Nat) : Nat := ((univ α).map g).sum

theorem nodup_map_of_injOn {α β : Type} {l : List α} (f : α → β) (hl : l.Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    intro h
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h
    have := hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self) e
    exact hl.1 (this ▸ hb)

theorem nodup_of_map {α β : Type} {l : List α} (f : α → β) (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun ha => h.1 (List.mem_map.2 ⟨a, ha, rfl⟩), ih h.2⟩

theorem injOn_of_nodup_map {α β : Type} {l : List α} (f : α → β) (h : (l.map f).Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro a ha b hb e
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', e.symm⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, ha', e⟩) h.1
    · exact ih h.2 a ha' b hb' e

theorem subset_of_nodup_of_length_le {α : Type} {l m : List α} (hl : l.Nodup) (hm : m.Nodup)
    (hs : l ⊆ m) (hlen : m.length ≤ l.length) : m ⊆ l := by
  classical
  intro a ha
  apply Classical.byContradiction
  intro hn
  have h1 : l ⊆ m.erase a := by
    intro b hb
    exact (hm.mem_erase_iff).2 ⟨fun e => hn (e ▸ hb), hs hb⟩
  have h2 := hl.length_le_of_subset h1
  rw [List.length_erase_of_mem ha] at h2
  have : 0 < m.length := List.length_pos_of_mem ha
  omega

section Count
variable {α β γ : Type} [FinT α] [FinT β]

theorem mem_univ (a : α) : a ∈ univ α := FinT.complete a
theorem nodup_univ : (univ α).Nodup := FinT.nodup

theorem card_pos [h : Nonempty α] : 0 < card α := by
  obtain ⟨a⟩ := h
  exact List.length_pos_of_mem (mem_univ a)

theorem cnt_eq_countP (p : α → Prop) [DecidablePred p] :
    cnt p = (univ α).countP fun a => decide (p a) := by
  unfold cnt
  congr 1
  funext a
  congr

open Classical in
theorem cnt_eq_length (p : α → Prop) : cnt p = ((univ α).filter fun a => decide (p a)).length := by
  unfold cnt; rw [List.countP_eq_length_filter]

theorem cnt_le_card (p : α → Prop) : cnt p ≤ card α := List.countP_le_length

theorem cnt_mono {p q : α → Prop} (h : ∀ a, p a → q a) : cnt p ≤ cnt q := by
  unfold cnt
  apply List.countP_mono_left
  intro a _ ha
  simp at ha ⊢
  exact h a ha

theorem cnt_congr {p q : α → Prop} (h : ∀ a, p a ↔ q a) : cnt p = cnt q :=
  Nat.le_antisymm (cnt_mono fun a => (h a).1) (cnt_mono fun a => (h a).2)

theorem cnt_add_not (p : α → Prop) : cnt p + cnt (fun a => ¬ p a) = card α := by
  unfold cnt card
  generalize univ α = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons]
    by_cases h : p a <;> simp [h] at ih ⊢ <;> omega

theorem cnt_true : cnt (fun _ : α => True) = card α := by
  unfold cnt card; simp

theorem cnt_false : cnt (fun _ : α => False) = 0 := by
  unfold cnt; simp

theorem cnt_eq_zero {p : α → Prop} (h : ∀ a, ¬ p a) : cnt p = 0 := by
  rw [cnt_congr (q := fun _ => False) fun a => ⟨h a, False.elim⟩, cnt_false]

theorem cnt_or_le (p q : α → Prop) : cnt (fun a => p a ∨ q a) ≤ cnt p + cnt q := by
  unfold cnt
  generalize univ α = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    by_cases h : p a <;> by_cases h' : q a <;> simp [h, h'] at ih ⊢ <;> omega

theorem cnt_split (p q : α → Prop) :
    cnt p = cnt (fun a => p a ∧ q a) + cnt (fun a => p a ∧ ¬ q a) := by
  unfold cnt
  generalize univ α = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    by_cases h : p a <;> by_cases h' : q a <;> simp [h, h'] at ih ⊢ <;> omega

theorem cnt_le_of_list {p : α → Prop} (l : List α) (h : ∀ a, p a → a ∈ l) : cnt p ≤ l.length := by
  rw [cnt_eq_length]
  apply List.Nodup.length_le_of_subset (nodup_univ.sublist List.filter_sublist)
  intro a ha
  simp at ha
  exact h a ha.2

theorem le_cnt_of_list {p : α → Prop} {l : List α} (hl : l.Nodup) (h : ∀ a ∈ l, p a) :
    l.length ≤ cnt p := by
  rw [cnt_eq_length]
  apply hl.length_le_of_subset
  intro a ha
  simp [mem_univ, h a ha]

theorem cnt_eq_of_list {p : α → Prop} {l : List α} (hl : l.Nodup) (h : ∀ a, p a ↔ a ∈ l) :
    cnt p = l.length :=
  Nat.le_antisymm (cnt_le_of_list l fun a => (h a).1) (le_cnt_of_list hl fun a => (h a).2)

theorem cnt_eq_one (a : α) : cnt (fun x => x = a) = 1 :=
  cnt_eq_of_list (l := [a]) (by simp) (by simp)

theorem exists_list (p : α → Prop) : ∃ l : List α, l.Nodup ∧ l.length = cnt p ∧ ∀ a, a ∈ l ↔ p a := by
  classical
  refine ⟨(univ α).filter fun a => decide (p a), nodup_univ.sublist List.filter_sublist, ?_, ?_⟩
  · rw [cnt_eq_countP, List.countP_eq_length_filter]
  · intro a; simp [mem_univ]

theorem cnt_le_of_inj {p : α → Prop} {q : β → Prop} (f : α → β) (hpq : ∀ a, p a → q (f a))
    (hf : ∀ a b, p a → p b → f a = f b → a = b) : cnt p ≤ cnt q := by
  obtain ⟨l, hl, hlen, hm⟩ := exists_list p
  rw [← hlen, ← List.length_map f]
  apply le_cnt_of_list
  · exact nodup_map_of_injOn f hl fun a ha b hb => hf a b ((hm a).1 ha) ((hm b).1 hb)
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact hpq a ((hm a).1 ha)

theorem card_le_of_inj (f : α → β) (hf : ∀ a b, f a = f b → a = b) : card α ≤ card β := by
  rw [← cnt_true, ← cnt_true]
  exact cnt_le_of_inj f (fun _ _ => trivial) fun a b _ _ => hf a b

theorem card_eq_of_inv (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b) :
    card α = card β :=
  Nat.le_antisymm (card_le_of_inj f fun a b e => by rw [← hgf a, e, hgf])
    (card_le_of_inj g fun a b e => by rw [← hfg a, e, hfg])

theorem cnt_comp_inj (p : α → Prop) (σ : α → α) (hσ : ∀ a b, σ a = σ b → a = b) :
    cnt (fun a => p (σ a)) = cnt p := by
  have h1 : cnt (fun a => p (σ a)) ≤ cnt p :=
    cnt_le_of_inj σ (fun _ h => h) fun a b _ _ => hσ a b
  have h2 : cnt (fun a => ¬ p (σ a)) ≤ cnt (fun a => ¬ p a) :=
    cnt_le_of_inj σ (fun _ h => h) fun a b _ _ => hσ a b
  have h3 := cnt_add_not (fun a => p (σ a))
  have h4 := cnt_add_not p
  omega

theorem surj_of_injective (f : α → β) (hf : ∀ a b, f a = f b → a = b) (hc : card β ≤ card α) (b : β) :
    ∃ a, f a = b := by
  have h := subset_of_nodup_of_length_le (l := (univ α).map f) (m := univ β)
    (nodup_map_of_injOn f nodup_univ fun a _ b _ => hf a b) nodup_univ (fun b _ => mem_univ b)
    (by rw [List.length_map]; exact hc) (mem_univ b)
  obtain ⟨a, _, e⟩ := List.mem_map.1 h
  exact ⟨a, e⟩

theorem list_sum_le {l : List γ} {g : γ → Nat} {d : Nat} (h : ∀ a ∈ l, g a ≤ d) :
    (l.map g).sum ≤ d * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
    omega

theorem list_sum_mono {l : List γ} {g g' : γ → Nat} (h : ∀ a ∈ l, g a ≤ g' a) :
    (l.map g).sum ≤ (l.map g').sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem list_sum_const (l : List γ) (d : Nat) : (l.map fun _ => d).sum = d * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, ih]; omega

theorem list_sum_add (l : List γ) (g g' : γ → Nat) :
    (l.map fun a => g a + g' a).sum = (l.map g).sum + (l.map g').sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem list_sum_mul (l : List γ) (g : γ → Nat) (c : Nat) :
    (l.map fun a => g a * c).sum = (l.map g).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem nsum_le {g : α → Nat} {d : Nat} (h : ∀ a, g a ≤ d) : nsum g ≤ d * card α :=
  list_sum_le fun a _ => h a

theorem nsum_mono {g g' : α → Nat} (h : ∀ a, g a ≤ g' a) : nsum g ≤ nsum g' :=
  list_sum_mono fun a _ => h a

theorem nsum_const (d : Nat) : nsum (fun _ : α => d) = d * card α := list_sum_const _ d

theorem nsum_congr {g g' : α → Nat} (h : ∀ a, g a = g' a) : nsum g = nsum g' := by
  rw [funext h]

theorem nsum_add (g g' : α → Nat) : nsum (fun a => g a + g' a) = nsum g + nsum g' :=
  list_sum_add _ g g'

theorem nsum_mul (g : α → Nat) (c : Nat) : nsum (fun a => g a * c) = nsum g * c :=
  list_sum_mul _ g c

open Classical in
theorem cnt_eq_nsum (p : α → Prop) : cnt p = nsum fun a => if p a then 1 else 0 := by
  unfold cnt nsum
  generalize univ α = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : p a <;> simp [h] <;> omega

theorem list_sum_comm {δ : Type} (l : List γ) (m : List δ) (g : γ → δ → Nat) :
    (l.map fun a => (m.map fun b => g a b).sum).sum = (m.map fun b => (l.map fun a => g a b).sum).sum := by
  induction l with
  | nil => simp [list_sum_const]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, list_sum_add]

theorem nsum_comm (g : α → β → Nat) :
    nsum (fun a => nsum fun b => g a b) = nsum (fun b => nsum fun a => g a b) :=
  list_sum_comm _ _ g

theorem nsum_cnt_comm (r : α → β → Prop) :
    nsum (fun a => cnt fun b => r a b) = nsum (fun b => cnt fun a => r a b) := by
  simp only [cnt_eq_nsum]
  exact nsum_comm _

theorem averaging {Ω Δ : Type} [FinT Ω] [FinT Δ] (bad : Ω → Prop) (act : Δ → Ω → Ω)
    (hinj : ∀ δ a b, act δ a = act δ b → a = b) (d : Nat)
    (h : ∀ ω, cnt (fun δ => bad (act δ ω)) ≤ d) : PrLe bad d (card Δ) := by
  unfold PrLe
  have h1 : nsum (fun δ : Δ => cnt fun ω => bad (act δ ω)) = cnt bad * card Δ := by
    rw [nsum_congr fun δ => cnt_comp_inj bad (act δ) (hinj δ), nsum_const]
  rw [← h1, nsum_cnt_comm]
  exact nsum_le h

theorem averaging_on {Ω Δ : Type} [FinT Ω] [FinT Δ] (bad A : Ω → Prop) (act : Δ → Ω → Ω)
    (hinj : ∀ δ a b, act δ a = act δ b → a = b) (hA : ∀ δ ω, A (act δ ω) ↔ A ω) (d : Nat)
    (h : ∀ ω, A ω → cnt (fun δ => bad (act δ ω)) ≤ d) :
    cnt (fun ω => A ω ∧ bad ω) * card Δ ≤ d * cnt A := by
  classical
  have h1 : nsum (fun δ : Δ => cnt fun ω => A (act δ ω) ∧ bad (act δ ω))
      = cnt (fun ω => A ω ∧ bad ω) * card Δ := by
    rw [nsum_congr fun δ => cnt_comp_inj (fun ω => A ω ∧ bad ω) (act δ) (hinj δ), nsum_const]
  rw [← h1, nsum_cnt_comm, cnt_eq_nsum A, Nat.mul_comm, ← nsum_mul]
  apply nsum_mono
  intro ω
  by_cases hω : A ω
  · simp only [hω, if_true, Nat.one_mul]
    exact Nat.le_trans (cnt_mono fun δ hδ => hδ.2) (h ω hω)
  · rw [cnt_eq_zero fun δ hδ => hω ((hA δ ω).1 hδ.1)]
    exact Nat.zero_le _

theorem PrLe.mono {p q : α → Prop} {a b : Nat} (h : PrLe q a b) (hpq : ∀ x, p x → q x) : PrLe p a b :=
  Nat.le_trans (Nat.mul_le_mul_right _ (cnt_mono hpq)) h

theorem PrLe.or {p q : α → Prop} {a a' b : Nat} (h : PrLe p a b) (h' : PrLe q a' b) :
    PrLe (fun x => p x ∨ q x) (a + a') b := by
  unfold PrLe at *
  have := Nat.mul_le_mul_right b (cnt_or_le p q)
  rw [Nat.add_mul] at this ⊢
  omega

theorem PrLe.weaken {p : α → Prop} {a b a' b' : Nat} (h : PrLe p a b) (hb : 0 < b)
    (hab : a * b' ≤ a' * b) : PrLe p a' b' := by
  unfold PrLe at *
  apply Nat.le_of_mul_le_mul_right (c := b) _ hb
  calc cnt p * b' * b = cnt p * b * b' := by rw [Nat.mul_right_comm]
    _ ≤ a * card α * b' := Nat.mul_le_mul_right _ h
    _ = a * b' * card α := by rw [Nat.mul_right_comm]
    _ ≤ a' * b * card α := Nat.mul_le_mul_right _ hab
    _ = a' * card α * b := by rw [Nat.mul_right_comm]

end Count

instance (n : Nat) : FinT (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
theorem card_fin (n : Nat) : card (Fin n) = n := List.length_finRange

instance : FinT Unit := ⟨[()], by simp, by simp⟩
instance : FinT Bool := ⟨[false, true], by simp, by intro b; cases b <;> simp⟩

/-- All pairs. -/
def pairs {α β : Type} (l : List α) (m : List β) : List (α × β) := l.flatMap fun a => m.map fun b => (a, b)

theorem mem_pairs {α β : Type} {l : List α} {m : List β} {x : α × β} :
    x ∈ pairs l m ↔ x.1 ∈ l ∧ x.2 ∈ m := by
  obtain ⟨a, b⟩ := x
  simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', hb, rfl, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩

theorem pairs_cons {α β : Type} (a : α) (l : List α) (m : List β) :
    pairs (a :: l) m = m.map (fun b => (a, b)) ++ pairs l m := by
  simp [pairs]

theorem length_pairs {α β : Type} (l : List α) (m : List β) : (pairs l m).length = l.length * m.length := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih => rw [pairs_cons, List.length_append, ih, List.length_map, List.length_cons, Nat.succ_mul]; omega

theorem nodup_pairs {α β : Type} {l : List α} {m : List β} (hl : l.Nodup) (hm : m.Nodup) :
    (pairs l m).Nodup := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [pairs_cons, List.nodup_append]
    refine ⟨nodup_map_of_injOn _ hm fun x _ y _ e => (Prod.mk.inj e).2, ih hl.2, ?_⟩
    intro x hx y hy e
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    subst e
    exact hl.1 (mem_pairs.1 hy).1

instance {α β : Type} [FinT α] [FinT β] : FinT (α × β) :=
  ⟨pairs (univ α) (univ β), nodup_pairs nodup_univ nodup_univ,
    fun _ => mem_pairs.2 ⟨mem_univ _, mem_univ _⟩⟩

theorem card_prod (α β : Type) [FinT α] [FinT β] : card (α × β) = card α * card β :=
  length_pairs _ _

theorem nsum_prod {α β : Type} [FinT α] [FinT β] (g : α × β → Nat) :
    nsum g = nsum fun a => nsum fun b => g (a, b) := by
  show ((pairs (univ α) (univ β)).map g).sum = ((univ α).map fun a => nsum fun b => g (a, b)).sum
  generalize univ α = l
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    rw [pairs_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map]
    rfl

theorem cnt_prod {α β : Type} [FinT α] [FinT β] (p : α × β → Prop) :
    cnt p = nsum fun a => cnt fun b => p (a, b) := by
  simp only [cnt_eq_nsum]
  exact nsum_prod _

theorem cnt_prod_le {α β : Type} [FinT α] [FinT β] (p : α × β → Prop) (d : Nat)
    (h : ∀ a, cnt (fun b => p (a, b)) ≤ d) : PrLe p d (card β) := by
  unfold PrLe
  rw [cnt_prod, card_prod, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (nsum_le h)

instance {α β : Type} [FinT α] [FinT β] : FinT (α ⊕ β) where
  elems := (univ α).map Sum.inl ++ (univ β).map Sum.inr
  nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_map_of_injOn _ nodup_univ fun _ _ _ _ e => Sum.inl.inj e,
      nodup_map_of_injOn _ nodup_univ fun _ _ _ _ e => Sum.inr.inj e, ?_⟩
    intro x hx y hy e
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
    cases e
  complete := by
    intro x
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map.2 ⟨a, mem_univ a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.2 ⟨b, mem_univ b, rfl⟩)

open Classical in
/-- Change a function at one place. -/
noncomputable def upd {ι α : Type} (g : ι → α) (i : ι) (a : α) : ι → α := fun j => if j = i then a else g j

theorem upd_same {ι α : Type} (g : ι → α) (i : ι) (a : α) : upd g i a i = a := by simp [upd]
theorem upd_ne {ι α : Type} (g : ι → α) {i j : ι} (a : α) (h : j ≠ i) : upd g i a j = g j := by simp [upd, h]

/-- All functions that take the value d outside l. -/
noncomputable def funsOn {ι α : Type} (vals : List α) (d : α) : List ι → List (ι → α)
  | [] => [fun _ => d]
  | i :: l => (pairs vals (funsOn vals d l)).map fun x => upd x.2 i x.1

theorem funsOn_outside {ι α : Type} {vals : List α} {d : α} {l : List ι} {g : ι → α}
    (h : g ∈ funsOn vals d l) : ∀ j, j ∉ l → g j = d := by
  induction l generalizing g with
  | nil => intro j _; simp [funsOn] at h; rw [h]
  | cons i l ih =>
    intro j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have hne : j ≠ i := fun e => hj (e ▸ List.mem_cons_self)
    rw [upd_ne _ _ hne]
    exact ih (mem_pairs.1 hx).2 j fun h => hj (List.mem_cons_of_mem _ h)

theorem mem_funsOn {ι α : Type} {vals : List α} (hv : ∀ a, a ∈ vals) {d : α} {l : List ι} {g : ι → α}
    (h : ∀ j, j ∉ l → g j = d) : g ∈ funsOn vals d l := by
  induction l generalizing g with
  | nil => simp only [funsOn, List.mem_singleton]; funext j; exact h j (by simp)
  | cons i l ih =>
    refine List.mem_map.2 ⟨(g i, upd g i d), mem_pairs.2 ⟨hv _, ih ?_⟩, ?_⟩
    · intro j hj
      show upd g i d j = d
      by_cases e : j = i
      · subst e; exact upd_same _ _ _
      · rw [upd_ne _ _ e]; exact h j fun h' => by rcases List.mem_cons.1 h' with h' | h' <;> contradiction
    · funext j
      show upd (upd g i d) i (g i) j = g j
      by_cases e : j = i
      · subst e; exact upd_same _ _ _
      · rw [upd_ne _ _ e, upd_ne _ _ e]

theorem nodup_funsOn {ι α : Type} {vals : List α} (hv : vals.Nodup) (d : α) {l : List ι} (hl : l.Nodup) :
    (funsOn vals d l).Nodup := by
  induction l with
  | nil => simp [funsOn]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    apply nodup_map_of_injOn _ (nodup_pairs hv (ih hl.2))
    intro x hx y hy e
    have h1 : x.1 = y.1 := by
      have := congrFun e i
      rwa [upd_same, upd_same] at this
    have h2 : x.2 = y.2 := by
      funext j
      by_cases ej : j = i
      · subst ej
        rw [funsOn_outside (mem_pairs.1 hx).2 j hl.1, funsOn_outside (mem_pairs.1 hy).2 j hl.1]
      · have := congrFun e j
        rwa [upd_ne _ _ ej, upd_ne _ _ ej] at this
    exact Prod.ext h1 h2

theorem length_funsOn {ι α : Type} (vals : List α) (d : α) (l : List ι) :
    (funsOn vals d l).length = vals.length ^ l.length := by
  induction l with
  | nil => simp [funsOn]
  | cons i l ih => simp only [funsOn, List.length_map, length_pairs, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm]

noncomputable instance {ι α : Type} [FinT ι] [FinT α] [h : Nonempty α] : FinT (ι → α) where
  elems := funsOn (univ α) (Classical.choice h) (univ ι)
  nodup := nodup_funsOn nodup_univ _ nodup_univ
  complete := fun _ => mem_funsOn mem_univ fun j hj => absurd (mem_univ j) hj

theorem card_fun (ι α : Type) [FinT ι] [FinT α] [Nonempty α] : card (ι → α) = card α ^ card ι :=
  length_funsOn _ _ _

theorem cnt_forall_le {ι α : Type} [FinT ι] [FinT α] [Nonempty α] (p : ι → α → Prop) (d : Nat)
    (h : ∀ i, cnt (p i) ≤ d) : cnt (fun g : ι → α => ∀ i, p i (g i)) ≤ d ^ card ι := by
  classical
  have key : ∀ (l : List ι), l.Nodup → ∀ dflt : α, ∀ L : List (ι → α), L.Nodup →
      (∀ g ∈ L, (∀ i ∈ l, p i (g i)) ∧ ∀ j, j ∉ l → g j = dflt) → L.length ≤ d ^ l.length := by
    intro l hl dflt
    induction l with
    | nil =>
      intro L hL hg
      have : L ⊆ [fun _ => dflt] := by
        intro g hgL
        simp only [List.mem_singleton]
        funext j; exact (hg g hgL).2 j (by simp)
      simpa using hL.length_le_of_subset this
    | cons i l ih =>
      intro L hL hg
      rw [List.nodup_cons] at hl
      obtain ⟨A, hA, hAl, hAm⟩ := exists_list (p i)
      obtain ⟨B, hB, hBl, hBm⟩ := exists_list
        (fun g : ι → α => (∀ j ∈ l, p j (g j)) ∧ ∀ j, j ∉ l → g j = dflt)
      have h1 : (L.map fun g => (g i, upd g i dflt)).Nodup := by
        apply nodup_map_of_injOn _ hL
        intro a _ b _ e
        have e1 := (Prod.mk.inj e).1
        have e2 := (Prod.mk.inj e).2
        funext j
        by_cases ej : j = i
        · subst ej; exact e1
        · have := congrFun e2 j
          rwa [upd_ne _ _ ej, upd_ne _ _ ej] at this
      have h2 : (L.map fun g => (g i, upd g i dflt)) ⊆ pairs A B := by
        intro x hx
        obtain ⟨g, hgL, rfl⟩ := List.mem_map.1 hx
        refine mem_pairs.2 ⟨(hAm _).2 ((hg g hgL).1 i List.mem_cons_self), (hBm _).2 ⟨?_, ?_⟩⟩
        · intro j hj
          have : j ≠ i := fun e => hl.1 (e ▸ hj)
          show p j (upd g i dflt j)
          rw [upd_ne _ _ this]
          exact (hg g hgL).1 j (List.mem_cons_of_mem _ hj)
        · intro j hj
          show upd g i dflt j = dflt
          by_cases ej : j = i
          · subst ej; exact upd_same _ _ _
          · rw [upd_ne _ _ ej]
            exact (hg g hgL).2 j fun h' => by rcases List.mem_cons.1 h' with h' | h' <;> contradiction
      have h3 := h1.length_le_of_subset h2
      rw [List.length_map, length_pairs] at h3
      have h4 := ih hl.2 B hB fun g hg => (hBm g).1 hg
      have h5 : A.length ≤ d := hAl ▸ h i
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      exact Nat.le_trans h3 (Nat.mul_le_mul h5 h4)
  obtain ⟨L, hL, hlen, hm⟩ := exists_list (fun g : ι → α => ∀ i, p i (g i))
  rw [← hlen]
  exact key (univ ι) nodup_univ (Classical.choice inferInstance) L hL
    fun g hg => ⟨fun i _ => (hm g).1 hg i, fun j hj => absurd (mem_univ j) hj⟩

section Sums
variable {R : Type} [CommRing R] {ι κ : Type}

instance : Nonempty R := ⟨0⟩

/-- Sum of f over a list. -/
def lsum : List ι → (ι → R) → R
  | [], _ => 0
  | a :: l, f => f a + lsum l f

/-- Product of f over a list. -/
def lprod : List ι → (ι → R) → R
  | [], _ => 1
  | a :: l, f => f a * lprod l f

@[simp] theorem lsum_nil (f : ι → R) : lsum [] f = 0 := rfl
@[simp] theorem lsum_cons (a : ι) (l : List ι) (f : ι → R) : lsum (a :: l) f = f a + lsum l f := rfl
@[simp] theorem lprod_nil (f : ι → R) : lprod [] f = 1 := rfl
@[simp] theorem lprod_cons (a : ι) (l : List ι) (f : ι → R) : lprod (a :: l) f = f a * lprod l f := rfl

theorem lsum_congr {l : List ι} {f g : ι → R} (h : ∀ a ∈ l, f a = g a) : lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, lsum_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem lprod_congr {l : List ι} {f g : ι → R} (h : ∀ a ∈ l, f a = g a) : lprod l f = lprod l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lprod_cons, lprod_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem lsum_append (l m : List ι) (f : ι → R) : lsum (l ++ m) f = lsum l f + lsum m f := by
  induction l with
  | nil => simp only [List.nil_append, lsum_nil]; grind
  | cons a l ih => simp only [List.cons_append, lsum_cons, ih]; grind

theorem lprod_append (l m : List ι) (f : ι → R) : lprod (l ++ m) f = lprod l f * lprod m f := by
  induction l with
  | nil => simp only [List.nil_append, lprod_nil]; grind
  | cons a l ih => simp only [List.cons_append, lprod_cons, ih]; grind

theorem lsum_zero (l : List ι) : lsum l (fun _ => (0 : R)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, ih]; grind

theorem lsum_eq_zero {l : List ι} {f : ι → R} (h : ∀ a ∈ l, f a = 0) : lsum l f = 0 := by
  rw [lsum_congr h, lsum_zero]

theorem lsum_add (l : List ι) (f g : ι → R) : lsum l (fun a => f a + g a) = lsum l f + lsum l g := by
  induction l with
  | nil => simp only [lsum_nil]; grind
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_sub (l : List ι) (f g : ι → R) : lsum l (fun a => f a - g a) = lsum l f - lsum l g := by
  induction l with
  | nil => simp only [lsum_nil]; grind
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_neg (l : List ι) (f : ι → R) : lsum l (fun a => - f a) = - lsum l f := by
  induction l with
  | nil => simp only [lsum_nil]; grind
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul_left (l : List ι) (c : R) (f : ι → R) : lsum l (fun a => c * f a) = c * lsum l f := by
  induction l with
  | nil => simp only [lsum_nil]; grind
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul_right (l : List ι) (f : ι → R) (c : R) : lsum l (fun a => f a * c) = lsum l f * c := by
  induction l with
  | nil => simp only [lsum_nil]; grind
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_map (l : List κ) (g : κ → ι) (f : ι → R) : lsum (l.map g) f = lsum l fun a => f (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, lsum_cons, ih]

theorem lprod_map (l : List κ) (g : κ → ι) (f : ι → R) : lprod (l.map g) f = lprod l fun a => f (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, lprod_cons, ih]

theorem lsum_comm (l : List ι) (m : List κ) (f : ι → κ → R) :
    lsum l (fun a => lsum m fun b => f a b) = lsum m fun b => lsum l fun a => f a b := by
  induction l with
  | nil => simp only [lsum_nil, lsum_zero]
  | cons a l ih => simp only [lsum_cons, ih, lsum_add]

theorem lsum_perm {l m : List ι} (h : l.Perm m) (f : ι → R) : lsum l f = lsum m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [lsum_cons, ih]
  | swap a b l => simp only [lsum_cons]; grind
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem lprod_perm {l m : List ι} (h : l.Perm m) (f : ι → R) : lprod l f = lprod m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [lprod_cons, ih]
  | swap a b l => simp only [lprod_cons]; grind
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem lsum_flatMap (l : List κ) (g : κ → List ι) (f : ι → R) :
    lsum (l.flatMap g) f = lsum l fun a => lsum (g a) f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, lsum_append, lsum_cons, ih]

theorem lsum_filter_add (l : List ι) (p : ι → Bool) (f : ι → R) :
    lsum l f = lsum (l.filter p) f + lsum (l.filter fun a => !p a) f := by
  induction l with
  | nil => simp only [List.filter_nil, lsum_nil]; grind
  | cons a l ih =>
    cases h : p a <;> simp only [List.filter_cons, h, lsum_cons, ih, Bool.not_false, Bool.not_true,
      if_true, Bool.false_eq_true, if_false] <;> grind

theorem lsum_filter (l : List ι) (p : ι → Bool) (f : ι → R) :
    lsum (l.filter p) f = lsum l fun a => if p a then f a else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp only [List.filter_cons, h, lsum_cons, ih, if_true, Bool.false_eq_true, if_false] <;> grind

theorem lsum_single {l : List ι} (hl : l.Nodup) {a : ι} (ha : a ∈ l) {f : ι → R}
    (h : ∀ b ∈ l, b ≠ a → f b = 0) : lsum l f = f a := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [List.nodup_cons] at hl
    rw [lsum_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [lsum_eq_zero fun b hb => h b (List.mem_cons_of_mem _ hb) fun e => hl.1 (e ▸ hb)]; grind
    · rw [h c List.mem_cons_self fun e => hl.1 (e ▸ ha'),
        ih hl.2 ha' fun b hb => h b (List.mem_cons_of_mem _ hb)]; grind

theorem lsum_subset {l m : List ι} (hl : l.Nodup) (hm : m.Nodup) (hs : m ⊆ l) {f : ι → R}
    (h : ∀ a ∈ l, a ∉ m → f a = 0) : lsum l f = lsum m f := by
  classical
  rw [lsum_filter_add l (fun a => decide (a ∈ m)), lsum_eq_zero (l := l.filter fun a => !decide (a ∈ m))]
  · have : (l.filter fun a => decide (a ∈ m)).Perm m := by
      rw [List.perm_ext_iff_of_nodup (hl.sublist List.filter_sublist) hm]
      intro a; simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
    rw [lsum_perm this]; grind
  · intro a ha
    simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at ha
    exact h a ha.1 ha.2

theorem lsum_range_succ (n : Nat) (f : Nat → R) :
    lsum (List.range (n + 1)) f = lsum (List.range n) f + f n := by
  rw [List.range_succ, lsum_append, lsum_cons, lsum_nil]; grind

theorem lsum_range_succ' (n : Nat) (f : Nat → R) :
    lsum (List.range (n + 1)) f = f 0 + lsum (List.range n) fun k => f (k + 1) := by
  rw [List.range_succ_eq_map, lsum_cons, lsum_map]

theorem lprod_eq_zero {l : List ι} {f : ι → R} {a : ι} (ha : a ∈ l) (h : f a = 0) : lprod l f = 0 := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [lprod_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [h]; grind
    · rw [ih ha']; grind

theorem lprod_eq_one {l : List ι} {f : ι → R} (h : ∀ a ∈ l, f a = 1) : lprod l f = 1 := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [lprod_cons, h c List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]; grind

theorem lprod_mul (l : List ι) (f g : ι → R) : lprod l (fun a => f a * g a) = lprod l f * lprod l g := by
  induction l with
  | nil => simp only [lprod_nil]; grind
  | cons a l ih => simp only [lprod_cons, ih]; grind

theorem lprod_const (l : List ι) (c : R) : lprod l (fun _ => c) = c ^ l.length := by
  induction l with
  | nil => simp only [lprod_nil, List.length_nil]; grind
  | cons a l ih => simp only [lprod_cons, ih, List.length_cons]; grind

end Sums

theorem lprod_ne_zero {F ι : Type} [Field F] {l : List ι} {f : ι → F} (h : ∀ a ∈ l, f a ≠ 0) :
    lprod l f ≠ 0 := by
  induction l with
  | nil => simp only [lprod_nil]; grind
  | cons c l ih =>
    have h1 := h c List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [lprod_cons]
    intro e
    rcases Field.of_mul_eq_zero e with e | e <;> contradiction

theorem translate_inj {R I : Type} [CommRing R] (δ a b : I → R)
    (h : (fun i => a i + δ i) = fun i => b i + δ i) : a = b := by
  funext i
  have := congrFun h i
  grind

section Poly
variable {R : Type} [CommRing R]

/-- Value of the polynomial with the listed coefficients, constant term first. -/
def peval : List R → R → R
  | [], _ => 0
  | c :: cs, x => c + x * peval cs x

@[simp] theorem peval_nil (x : R) : peval [] x = 0 := rfl
@[simp] theorem peval_cons (c : R) (cs : List R) (x : R) : peval (c :: cs) x = c + x * peval cs x := rfl

theorem peval_append (p r : List R) (x : R) : peval (p ++ r) x = peval p x + x ^ p.length * peval r x := by
  induction p with
  | nil => simp only [List.nil_append, peval_nil, List.length_nil]; grind
  | cons c p ih => simp only [List.cons_append, peval_cons, ih, List.length_cons]; grind

theorem peval_eq_zero_of_all {cs : List R} (h : ∀ c ∈ cs, c = 0) (x : R) : peval cs x = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [peval_cons, h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]; grind

theorem peval_map_range (n : Nat) (c : Nat → R) (x : R) :
    peval ((List.range n).map c) x = lsum (List.range n) fun k => c k * x ^ k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lsum_range_succ, List.range_succ, List.map_append, peval_append, ih]
    simp only [List.map_cons, List.map_nil, peval_cons, peval_nil, List.length_map, List.length_range]
    grind

theorem peval_eq_lsum (cs : List R) (x : R) :
    peval cs x = lsum (List.range cs.length) fun k => cs.getD k 0 * x ^ k := by
  rw [← peval_map_range]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp [List.getD, h1]

def padd : List R → List R → List R
  | [], r => r
  | p, [] => p
  | a :: p, b :: r => (a + b) :: padd p r

theorem peval_padd (p r : List R) (x : R) : peval (padd p r) x = peval p x + peval r x := by
  induction p generalizing r with
  | nil => simp only [padd, peval_nil]; grind
  | cons a p ih =>
    cases r with
    | nil => simp only [padd, peval_nil]; grind
    | cons b r => simp only [padd, peval_cons, ih]; grind

theorem length_padd (p r : List R) : (padd p r).length = max p.length r.length := by
  induction p generalizing r with
  | nil => simp [padd]
  | cons a p ih =>
    cases r with
    | nil => simp [padd]
    | cons b r => simp only [padd, List.length_cons, ih]; omega

theorem peval_smul (c : R) (p : List R) (x : R) : peval (p.map (c * ·)) x = c * peval p x := by
  induction p with
  | nil => simp only [List.map_nil, peval_nil]; grind
  | cons a p ih => simp only [List.map_cons, peval_cons, ih]; grind

def pdiv : List R → R → List R
  | [], _ => []
  | [_], _ => []
  | _ :: c :: cs, a => peval (c :: cs) a :: pdiv (c :: cs) a

theorem length_pdiv (cs : List R) (a : R) : (pdiv cs a).length = cs.length - 1 := by
  induction cs with
  | nil => rfl
  | cons b cs ih =>
    cases cs with
    | nil => rfl
    | cons c cs => simp only [pdiv, List.length_cons] at ih ⊢; omega

theorem peval_pdiv (cs : List R) (a x : R) : peval cs x = (x - a) * peval (pdiv cs a) x + peval cs a := by
  induction cs with
  | nil => simp only [pdiv, peval_nil]; grind
  | cons b cs ih =>
    cases cs with
    | nil => simp only [pdiv, peval_cons, peval_nil]; grind
    | cons c cs =>
      simp only [pdiv]
      rw [peval_cons b, peval_cons b, peval_cons (peval (c :: cs) a)]
      generalize peval (c :: cs) x = u at ih ⊢
      generalize peval (c :: cs) a = v at ih ⊢
      generalize peval (pdiv (c :: cs) a) x = w at ih ⊢
      grind

theorem all_zero_of_pdiv {cs : List R} {a : R} (h : ∀ c ∈ pdiv cs a, c = 0) (ha : peval cs a = 0) :
    ∀ c ∈ cs, c = 0 := by
  induction cs with
  | nil => simp
  | cons b cs ih =>
    cases cs with
    | nil =>
      intro c hc
      simp only [List.mem_singleton] at hc
      simp only [peval_cons, peval_nil] at ha
      grind
    | cons c cs =>
      simp only [pdiv] at h
      have h1 := h _ List.mem_cons_self
      have h2 := ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) h1
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · rw [peval_cons, h1] at ha; grind
      · exact h2 d hd

/-- g is a polynomial function with at most n coefficients, that is, of degree below n. -/
def IsPoly (n : Nat) (g : R → R) : Prop := ∃ cs : List R, cs.length ≤ n ∧ ∀ x, g x = peval cs x

namespace IsPoly

theorem of_list (cs : List R) : IsPoly cs.length (peval cs) := ⟨cs, Nat.le_refl _, fun _ => rfl⟩

theorem mono {n m : Nat} {g : R → R} (h : IsPoly n g) (hn : n ≤ m) : IsPoly m g := by
  obtain ⟨cs, h1, h2⟩ := h
  exact ⟨cs, Nat.le_trans h1 hn, h2⟩

theorem congr {n : Nat} {g g' : R → R} (h : IsPoly n g) (e : ∀ x, g' x = g x) : IsPoly n g' := by
  obtain ⟨cs, h1, h2⟩ := h
  exact ⟨cs, h1, fun x => (e x).trans (h2 x)⟩

theorem zero (n : Nat) : IsPoly n (fun _ : R => 0) := ⟨[], Nat.zero_le _, fun _ => rfl⟩

theorem const (n : Nat) (c : R) : IsPoly (n + 1) (fun _ : R => c) :=
  ⟨[c], by simp, fun x => by simp only [peval_cons, peval_nil]; grind⟩

theorem id : IsPoly 2 (fun x : R => x) :=
  ⟨[0, 1], by simp, fun x => by simp only [peval_cons, peval_nil]; grind⟩

theorem add {n : Nat} {g g' : R → R} (h : IsPoly n g) (h' : IsPoly n g') : IsPoly n fun x => g x + g' x := by
  obtain ⟨cs, h1, h2⟩ := h
  obtain ⟨ds, h3, h4⟩ := h'
  exact ⟨padd cs ds, by rw [length_padd]; omega, fun x => by rw [peval_padd, ← h2, ← h4]⟩

theorem smul {n : Nat} {g : R → R} (c : R) (h : IsPoly n g) : IsPoly n fun x => c * g x := by
  obtain ⟨cs, h1, h2⟩ := h
  exact ⟨cs.map (c * ·), by simpa using h1, fun x => by rw [peval_smul, ← h2]⟩

theorem mul_const {n : Nat} {g : R → R} (h : IsPoly n g) (c : R) : IsPoly n fun x => g x * c :=
  (h.smul c).congr fun x => by grind

theorem neg {n : Nat} {g : R → R} (h : IsPoly n g) : IsPoly n fun x => - g x :=
  (h.smul (-1)).congr fun x => by grind

theorem sub {n : Nat} {g g' : R → R} (h : IsPoly n g) (h' : IsPoly n g') : IsPoly n fun x => g x - g' x :=
  (h.add h'.neg).congr fun x => by grind

theorem X_mul {n : Nat} {g : R → R} (h : IsPoly n g) : IsPoly (n + 1) fun x => x * g x := by
  obtain ⟨cs, h1, h2⟩ := h
  exact ⟨0 :: cs, by simpa using h1, fun x => by rw [peval_cons, ← h2]; grind⟩

theorem eq_zero {g : R → R} (h : IsPoly 0 g) (x : R) : g x = 0 := by
  obtain ⟨cs, h1, h2⟩ := h
  cases cs with
  | nil => exact h2 x
  | cons c cs => simp at h1

theorem lsum {ι : Type} {n : Nat} {l : List ι} {g : ι → R → R} (h : ∀ i ∈ l, IsPoly n (g i)) :
    IsPoly n fun x => lsum l fun i => g i x := by
  induction l with
  | nil => exact zero n
  | cons a l ih => exact (h a List.mem_cons_self).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem mul {n m : Nat} {g g' : R → R} (h : IsPoly (n + 1) g) (h' : IsPoly (m + 1) g') :
    IsPoly (n + m + 1) fun x => g x * g' x := by
  obtain ⟨cs, h1, h2⟩ := h
  induction cs generalizing n g with
  | nil => exact (zero _).congr fun x => by rw [h2, peval_nil]; grind
  | cons c cs ih =>
    cases n with
    | zero =>
      have : cs = [] := by cases cs with
        | nil => rfl
        | cons _ _ => simp at h1
      subst this
      refine ((h'.smul c).mono (by omega)).congr fun x => ?_
      rw [h2, peval_cons, peval_nil]; grind
    | succ n =>
      have h3 := (ih (n := n) (g := peval cs) (by simpa using h1) fun _ => rfl).X_mul
      refine (((h'.smul c).mono (by omega)).add (h3.mono (by omega))).congr fun x => ?_
      rw [h2, peval_cons]; grind

theorem pow (n : Nat) : IsPoly (n + 1) fun x : R => x ^ n := by
  induction n with
  | zero => exact (const 0 1).congr fun x => by grind
  | succ n ih => exact ih.X_mul.congr fun x => by grind

theorem linear (a b : R) : IsPoly 2 fun x : R => (x - a) * b :=
  (id.sub (const 1 a)).mul_const b

theorem lprod_linear {ι : Type} {l : List ι} {g : ι → R → R} (h : ∀ i ∈ l, IsPoly 2 (g i)) :
    IsPoly (l.length + 1) fun x => lprod l fun i => g i x := by
  induction l with
  | nil => exact const 0 1
  | cons a l ih =>
    have := (h a List.mem_cons_self).mul (n := 1) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
    exact this.mono (by simp only [List.length_cons]; omega)

theorem of_coeffs (n : Nat) (c : Nat → R) : IsPoly n fun x => MM.lsum (List.range n) fun k => c k * x ^ k :=
  ⟨(List.range n).map c, by simp, fun x => (peval_map_range n c x).symm⟩

theorem exists_coeffs {n : Nat} {g : R → R} (h : IsPoly n g) :
    ∃ c : Nat → R, ∀ x, g x = MM.lsum (List.range n) fun k => c k * x ^ k := by
  obtain ⟨cs, h1, h2⟩ := h
  refine ⟨fun k => cs.getD k 0, fun x => ?_⟩
  rw [h2, peval_eq_lsum]
  symm
  apply lsum_subset List.nodup_range List.nodup_range
  · intro k hk; simp only [List.mem_range] at hk ⊢; omega
  · intro k _ hk
    simp only [List.mem_range, Nat.not_lt] at hk
    simp only [List.getD, List.getElem?_eq_none hk, Option.getD_none]; grind

end IsPoly
end Poly

section Roots
variable {F : Type} [Field F]

theorem coeff_zero_of_roots {xs : List F} (hx : xs.Nodup) {cs : List F} (hl : cs.length ≤ xs.length)
    (hr : ∀ x ∈ xs, peval cs x = 0) : ∀ c ∈ cs, c = 0 := by
  induction xs generalizing cs with
  | nil =>
    cases cs with
    | nil => simp
    | cons _ _ => simp at hl
  | cons a xs ih =>
    rw [List.nodup_cons] at hx
    have ha := hr a List.mem_cons_self
    apply all_zero_of_pdiv _ ha
    apply ih hx.2 (by rw [length_pdiv]; simp only [List.length_cons] at hl; omega)
    intro x hxs
    have h1 := hr x (List.mem_cons_of_mem _ hxs)
    rw [peval_pdiv cs a x, ha] at h1
    have h2 : x ≠ a := fun e => hx.1 (e ▸ hxs)
    grind

theorem IsPoly.eq_zero_of_roots {n : Nat} {g : F → F} (h : IsPoly n g) {xs : List F} (hx : xs.Nodup)
    (hl : n ≤ xs.length) (hr : ∀ x ∈ xs, g x = 0) (x : F) : g x = 0 := by
  obtain ⟨cs, h1, h2⟩ := h
  rw [h2]
  exact peval_eq_zero_of_all (coeff_zero_of_roots hx (by omega) fun y hy => by rw [← h2]; exact hr y hy) x

theorem IsPoly.eq_of_agree {n : Nat} {g g' : F → F} (h : IsPoly n g) (h' : IsPoly n g') {xs : List F}
    (hx : xs.Nodup) (hl : n ≤ xs.length) (hr : ∀ x ∈ xs, g x = g' x) (x : F) : g x = g' x := by
  have := (h.sub h').eq_zero_of_roots hx hl (fun y hy => by rw [hr y hy]; grind) x
  grind

theorem coeffs_eq_of_agree {n : Nat} {c d : Nat → F} {xs : List F} (hx : xs.Nodup) (hl : n ≤ xs.length)
    (hr : ∀ x ∈ xs, lsum (List.range n) (fun k => c k * x ^ k) = lsum (List.range n) fun k => d k * x ^ k) :
    ∀ k, k < n → c k = d k := by
  intro k hk
  have h := coeff_zero_of_roots hx (cs := (List.range n).map fun k => c k - d k) (by simpa using hl)
    (fun x hxs => by
      rw [peval_map_range, lsum_congr (g := fun k => c k * x ^ k - d k * x ^ k) fun k _ => by grind,
        lsum_sub, hr x hxs]; grind)
    (c k - d k) (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
  grind

variable [FinT F]

theorem cnt_roots_le {cs : List F} {d : Nat} (hl : cs.length ≤ d + 1) (hc : ∃ c ∈ cs, c ≠ 0) :
    cnt (fun x => peval cs x = 0) ≤ d := by
  obtain ⟨xs, hx, hlen, hm⟩ := exists_list fun x => peval cs x = 0
  apply Classical.byContradiction
  intro hn
  obtain ⟨c, hc1, hc2⟩ := hc
  exact hc2 (coeff_zero_of_roots hx (by omega) (fun x hxs => (hm x).1 hxs) c hc1)

theorem IsPoly.cnt_roots_le {d : Nat} {g : F → F} (h : IsPoly (d + 1) g) (hg : ∃ x, g x ≠ 0) :
    cnt (fun x => g x = 0) ≤ d := by
  obtain ⟨xs, hx, hlen, hm⟩ := exists_list fun x => g x = 0
  apply Classical.byContradiction
  intro hn
  obtain ⟨x, hx0⟩ := hg
  exact hx0 (h.eq_zero_of_roots hx (by omega) (fun x hxs => (hm x).1 hxs) x)

theorem cnt_comb_le (n : Nat) (b : F) (e : Nat → F) (he : ∃ k, k < n ∧ e k ≠ 0) :
    cnt (fun γ : F => b + lsum (List.range n) (fun k => γ ^ (k + 1) * e k) = 0) ≤ n := by
  have h := cnt_roots_le (cs := b :: (List.range n).map e) (d := n) (by simp) (by
    obtain ⟨k, hk, hne⟩ := he
    exact ⟨e k, List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩), hne⟩)
  refine Nat.le_trans (cnt_mono fun γ hγ => ?_) h
  rw [peval_cons, peval_map_range, ← lsum_mul_left, ← hγ]
  congr 1
  exact lsum_congr fun k _ => by grind

theorem cnt_shift (p : F → Prop) (a : F) : cnt (fun δ => p (a + δ)) = cnt p :=
  cnt_comp_inj p (fun δ => a + δ) fun x y h => by grind

end Roots

section Lagrange
variable {F : Type} [Field F] {ι : Type}

/-- The parties of S are distinct and have distinct points. -/
def Distinct (pt : ι → F) (S : List ι) : Prop := (S.map pt).Nodup

theorem Distinct.nodup {pt : ι → F} {S : List ι} (h : Distinct pt S) : S.Nodup := nodup_of_map pt h

theorem Distinct.inj {pt : ι → F} {S : List ι} (h : Distinct pt S) :
    ∀ i ∈ S, ∀ j ∈ S, pt i = pt j → i = j := injOn_of_nodup_map pt h

theorem Distinct.of_inj {pt : ι → F} {S : List ι} (hS : S.Nodup) (h : ∀ i ∈ S, ∀ j ∈ S, pt i = pt j → i = j) :
    Distinct pt S := nodup_map_of_injOn pt hS h

theorem Distinct.subset {pt : ι → F} {S T : List ι} (h : Distinct pt S) (hT : T.Nodup) (hs : T ⊆ S) :
    Distinct pt T := Distinct.of_inj hT fun i hi j hj => h.inj i (hs hi) j (hs hj)

theorem Distinct.filter {pt : ι → F} {S : List ι} (h : Distinct pt S) (p : ι → Bool) :
    Distinct pt (S.filter p) :=
  h.subset (h.nodup.sublist List.filter_sublist) List.filter_sublist.subset

theorem Distinct.take {pt : ι → F} {S : List ι} (h : Distinct pt S) (n : Nat) : Distinct pt (S.take n) :=
  h.subset (h.nodup.sublist (List.take_sublist n S)) (List.take_sublist n S).subset

theorem IsPoly.eq_zero_of_pts {n : Nat} {g : F → F} (h : IsPoly n g) {pt : ι → F} {S : List ι}
    (hS : Distinct pt S) (hl : n ≤ S.length) (hr : ∀ i ∈ S, g (pt i) = 0) (x : F) : g x = 0 :=
  h.eq_zero_of_roots hS (by simpa using hl) (fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact hr i hi) x

theorem IsPoly.eq_of_pts {n : Nat} {g g' : F → F} (h : IsPoly n g) (h' : IsPoly n g') {pt : ι → F}
    {S : List ι} (hS : Distinct pt S) (hl : n ≤ S.length) (hr : ∀ i ∈ S, g (pt i) = g' (pt i)) (x : F) :
    g x = g' x :=
  h.eq_of_agree h' hS (by simpa using hl) (fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact hr i hi) x

variable [DecidableEq ι]

/-- The Lagrange weight at x of party i in S (for i in S). -/
def lag (pt : ι → F) (S : List ι) (i : ι) (x : F) : F :=
  lprod (S.filter (· ≠ i)) fun j => (x - pt j) * (pt i - pt j)⁻¹

/-- The polynomial of degree below |S| through the values v on S. -/
def interp (pt : ι → F) (S : List ι) (v : ι → F) (x : F) : F := lsum S fun i => lag pt S i x * v i

theorem length_filter_ne {S : List ι} (hS : S.Nodup) {i : ι} (hi : i ∈ S) :
    (S.filter (· ≠ i)).length + 1 = S.length := by
  have h1 : S.filter (· ≠ i) = S.erase i := by
    rw [hS.erase_eq_filter]; congr 1; funext j; simp [bne]; by_cases h : j = i <;> simp [h]
  rw [h1, List.length_erase_of_mem hi]
  have : 0 < S.length := List.length_pos_of_mem hi
  omega

theorem lag_isPoly {pt : ι → F} {S : List ι} (hS : S.Nodup) {i : ι} (hi : i ∈ S) :
    IsPoly S.length (lag pt S i) := by
  have := IsPoly.lprod_linear (l := S.filter (· ≠ i)) (g := fun j x => (x - pt j) * (pt i - pt j)⁻¹)
    fun j _ => IsPoly.linear _ _
  rw [length_filter_ne hS hi] at this
  exact this

theorem lag_self {pt : ι → F} {S : List ι} (hS : Distinct pt S) {i : ι} (hi : i ∈ S) :
    lag pt S i (pt i) = 1 := by
  apply lprod_eq_one
  intro j hj
  simp only [List.mem_filter, decide_eq_true_eq] at hj
  have : pt i - pt j ≠ 0 := fun e => hj.2 (hS.inj j hj.1 i hi (by grind))
  exact Field.mul_inv_cancel this

theorem lag_other {pt : ι → F} {S : List ι} {i j : ι} (hj : j ∈ S) (hne : j ≠ i) :
    lag pt S i (pt j) = 0 :=
  lprod_eq_zero (a := j) (by simp [hj, hne]) (by grind)

theorem interp_isPoly {pt : ι → F} {S : List ι} (hS : S.Nodup) (v : ι → F) :
    IsPoly S.length (interp pt S v) :=
  IsPoly.lsum (g := fun i x => lag pt S i x * v i) fun _ hi => (lag_isPoly hS hi).mul_const _

theorem interp_pt {pt : ι → F} {S : List ι} (hS : Distinct pt S) (v : ι → F) {j : ι} (hj : j ∈ S) :
    interp pt S v (pt j) = v j := by
  unfold interp
  rw [lsum_single hS.nodup hj, lag_self hS hj]
  · grind
  · intro i _ hne
    rw [lag_other hj (Ne.symm hne)]; grind

theorem interp_congr {pt : ι → F} {S : List ι} {v w : ι → F} (h : ∀ i ∈ S, v i = w i) (x : F) :
    interp pt S v x = interp pt S w x := lsum_congr fun i hi => by rw [h i hi]

theorem interp_add (pt : ι → F) (S : List ι) (v w : ι → F) (x : F) :
    interp pt S (fun i => v i + w i) x = interp pt S v x + interp pt S w x := by
  unfold interp; rw [← lsum_add]; exact lsum_congr fun i _ => by grind

theorem interp_sub (pt : ι → F) (S : List ι) (v w : ι → F) (x : F) :
    interp pt S (fun i => v i - w i) x = interp pt S v x - interp pt S w x := by
  unfold interp; rw [← lsum_sub]; exact lsum_congr fun i _ => by grind

theorem interp_smul (pt : ι → F) (S : List ι) (c : F) (v : ι → F) (x : F) :
    interp pt S (fun i => c * v i) x = c * interp pt S v x := by
  unfold interp; rw [← lsum_mul_left]; exact lsum_congr fun i _ => by grind

theorem interp_lsum {κ : Type} (pt : ι → F) (S : List ι) (l : List κ) (v : κ → ι → F) (x : F) :
    interp pt S (fun i => lsum l fun k => v k i) x = lsum l fun k => interp pt S (v k) x := by
  unfold interp
  rw [← lsum_comm]
  exact lsum_congr fun i _ => (lsum_mul_left l _ _).symm

theorem interp_poly {pt : ι → F} {S : List ι} (hS : Distinct pt S) {n : Nat} {g : F → F}
    (hg : IsPoly n g) (hn : n ≤ S.length) (x : F) : interp pt S (fun i => g (pt i)) x = g x :=
  (interp_isPoly hS.nodup _).eq_of_pts (hg.mono hn) hS (Nat.le_refl _) (fun _ hi => interp_pt hS _ hi) x

theorem interp_const {pt : ι → F} {S : List ι} (hS : Distinct pt S) (h : 0 < S.length) (c x : F) :
    interp pt S (fun _ => c) x = c := interp_poly hS (IsPoly.const 0 c) h x

omit [DecidableEq ι] in
theorem IsPoly.eq_of_zero_pts {d : Nat} {g g' : F → F} (h : IsPoly (d + 1) g) (h' : IsPoly (d + 1) g')
    {pt : ι → F} {C : List ι} (hC : Distinct pt C) (hz : ∀ c ∈ C, pt c ≠ 0) (hl : d ≤ C.length)
    (h0 : g 0 = g' 0) (hr : ∀ c ∈ C, g (pt c) = g' (pt c)) (x : F) : g x = g' x := by
  apply h.eq_of_agree h' (xs := 0 :: C.map pt)
  · rw [List.nodup_cons]
    refine ⟨fun h => ?_, hC⟩
    obtain ⟨c, hc, e⟩ := List.mem_map.1 h
    exact hz c hc e
  · simpa using hl
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h0
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy; exact hr c hc

end Lagrange

section Fit
variable {F : Type} [Field F] {ι : Type}

/-- The polynomial of degree at most |C| that is 1 at 0 and vanishes on C. -/
def ell (pt : ι → F) (C : List ι) (x : F) : F := lprod C fun c => (x - pt c) * (- pt c)⁻¹

theorem ell_isPoly (pt : ι → F) (C : List ι) : IsPoly (C.length + 1) (ell pt C) :=
  IsPoly.lprod_linear (g := fun c x => (x - pt c) * (- pt c)⁻¹) fun _ _ => IsPoly.linear _ _

theorem ell_zero {pt : ι → F} {C : List ι} (hz : ∀ c ∈ C, pt c ≠ 0) : ell pt C 0 = 1 :=
  lprod_eq_one fun c hc => by have := hz c hc; grind

theorem ell_pt (pt : ι → F) {C : List ι} {c : ι} (hc : c ∈ C) : ell pt C (pt c) = 0 :=
  lprod_eq_zero hc (by grind)

/-- The listed shares lie on one polynomial of degree at most d. -/
def Cons (pt : ι → F) (d : Nat) (S : List ι) (sh : ι → F) : Prop :=
  ∃ g, IsPoly (d + 1) g ∧ ∀ i ∈ S, sh i = g (pt i)

/-- specs/moulin-majority.md, section 2: Fit. The listed shares of a value lie on one polynomial of the stated degree, and
the value is that polynomial at 0. -/
def Fit (pt : ι → F) (d : Nat) (S : List ι) (sh : ι → F) (v : F) : Prop :=
  ∃ g, IsPoly (d + 1) g ∧ (∀ i ∈ S, sh i = g (pt i)) ∧ g 0 = v

theorem Fit.cons {pt : ι → F} {d : Nat} {S : List ι} {sh : ι → F} {v : F} (h : Fit pt d S sh v) :
    Cons pt d S sh := let ⟨g, h1, h2, _⟩ := h; ⟨g, h1, h2⟩

theorem Cons.fit {pt : ι → F} {d : Nat} {S : List ι} {sh : ι → F} (h : Cons pt d S sh) :
    ∃ v, Fit pt d S sh v := let ⟨g, h1, h2⟩ := h; ⟨g 0, g, h1, h2, rfl⟩

theorem Fit.subset {pt : ι → F} {d : Nat} {S T : List ι} {sh : ι → F} {v : F} (h : Fit pt d S sh v)
    (hs : T ⊆ S) : Fit pt d T sh v := let ⟨g, h1, h2, h3⟩ := h; ⟨g, h1, fun i hi => h2 i (hs hi), h3⟩

theorem Cons.subset {pt : ι → F} {d : Nat} {S T : List ι} {sh : ι → F} (h : Cons pt d S sh)
    (hs : T ⊆ S) : Cons pt d T sh := let ⟨g, h1, h2⟩ := h; ⟨g, h1, fun i hi => h2 i (hs hi)⟩

theorem Fit.congr {pt : ι → F} {d : Nat} {S : List ι} {sh sh' : ι → F} {v : F} (h : Fit pt d S sh v)
    (e : ∀ i ∈ S, sh' i = sh i) : Fit pt d S sh' v :=
  let ⟨g, h1, h2, h3⟩ := h; ⟨g, h1, fun i hi => (e i hi).trans (h2 i hi), h3⟩

theorem Cons.congr {pt : ι → F} {d : Nat} {S : List ι} {sh sh' : ι → F} (h : Cons pt d S sh)
    (e : ∀ i ∈ S, sh' i = sh i) : Cons pt d S sh' :=
  let ⟨g, h1, h2⟩ := h; ⟨g, h1, fun i hi => (e i hi).trans (h2 i hi)⟩

theorem Fit.mono {pt : ι → F} {d d' : Nat} {S : List ι} {sh : ι → F} {v : F} (h : Fit pt d S sh v)
    (hd : d ≤ d') : Fit pt d' S sh v := let ⟨g, h1, h2, h3⟩ := h; ⟨g, h1.mono (by omega), h2, h3⟩

theorem Fit.const (pt : ι → F) (d : Nat) (S : List ι) (c : F) : Fit pt d S (fun _ => c) c :=
  ⟨fun _ => c, IsPoly.const d c, fun _ _ => rfl, rfl⟩

theorem Fit.add {pt : ι → F} {d : Nat} {S : List ι} {sh sh' : ι → F} {v v' : F} (h : Fit pt d S sh v)
    (h' : Fit pt d S sh' v') : Fit pt d S (fun i => sh i + sh' i) (v + v') :=
  let ⟨g, h1, h2, h3⟩ := h; let ⟨g', h4, h5, h6⟩ := h'
  ⟨fun x => g x + g' x, h1.add h4, fun i hi => by simp only [h2 i hi, h5 i hi], by rw [← h3, ← h6]⟩

theorem Fit.sub {pt : ι → F} {d : Nat} {S : List ι} {sh sh' : ι → F} {v v' : F} (h : Fit pt d S sh v)
    (h' : Fit pt d S sh' v') : Fit pt d S (fun i => sh i - sh' i) (v - v') :=
  let ⟨g, h1, h2, h3⟩ := h; let ⟨g', h4, h5, h6⟩ := h'
  ⟨fun x => g x - g' x, h1.sub h4, fun i hi => by simp only [h2 i hi, h5 i hi], by rw [← h3, ← h6]⟩

theorem Fit.smul {pt : ι → F} {d : Nat} {S : List ι} {sh : ι → F} {v : F} (c : F) (h : Fit pt d S sh v) :
    Fit pt d S (fun i => c * sh i) (c * v) :=
  let ⟨g, h1, h2, h3⟩ := h
  ⟨fun x => c * g x, h1.smul c, fun i hi => by simp only [h2 i hi], by rw [← h3]⟩

theorem Fit.mul {pt : ι → F} {d d' : Nat} {S : List ι} {sh sh' : ι → F} {v v' : F} (h : Fit pt d S sh v)
    (h' : Fit pt d' S sh' v') : Fit pt (d + d') S (fun i => sh i * sh' i) (v * v') :=
  let ⟨g, h1, h2, h3⟩ := h; let ⟨g', h4, h5, h6⟩ := h'
  ⟨fun x => g x * g' x, h1.mul h4, fun i hi => by simp only [h2 i hi, h5 i hi], by rw [← h3, ← h6]⟩

theorem Fit.lsum {κ : Type} {pt : ι → F} {d : Nat} {S : List ι} {l : List κ} {sh : κ → ι → F} {v : κ → F}
    (h : ∀ k ∈ l, Fit pt d S (sh k) (v k)) : Fit pt d S (fun i => lsum l fun k => sh k i) (lsum l v) := by
  induction l with
  | nil => exact Fit.const pt d S 0
  | cons a l ih => exact (h a List.mem_cons_self).add (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem Fit.unique {pt : ι → F} {d : Nat} {S : List ι} {sh : ι → F} {v v' : F} (hS : Distinct pt S)
    (hl : d + 1 ≤ S.length) (h : Fit pt d S sh v) (h' : Fit pt d S sh v') : v = v' := by
  obtain ⟨g, h1, h2, h3⟩ := h
  obtain ⟨g', h4, h5, h6⟩ := h'
  rw [← h3, ← h6]
  exact h1.eq_of_pts h4 hS hl (fun i hi => by rw [← h2 i hi, ← h5 i hi]) 0

theorem Fit.eq_interp [DecidableEq ι] {pt : ι → F} {d : Nat} {S : List ι} {sh : ι → F} {v : F}
    (hS : Distinct pt S) (hl : d + 1 ≤ S.length) (h : Fit pt d S sh v) : v = interp pt S sh 0 := by
  obtain ⟨g, h1, h2, h3⟩ := h
  rw [interp_congr h2, interp_poly hS h1 hl, h3]

def syn [DecidableEq ι] (pt : ι → F) (H0 : List ι) (sh : ι → F) (j : ι) : F := sh j - interp pt H0 sh (pt j)

theorem cons_iff_syn [DecidableEq ι] {pt : ι → F} {d : Nat} {H H0 : List ι} (hH0 : Distinct pt H0)
    (hl : H0.length = d + 1) (hs : H0 ⊆ H) (sh : ι → F) :
    Cons pt d H sh ↔ ∀ j ∈ H, syn pt H0 sh j = 0 := by
  constructor
  · rintro ⟨g, h1, h2⟩ j hj
    unfold syn
    rw [interp_congr (fun i hi => h2 i (hs hi)), interp_poly hH0 h1 (by omega), h2 j hj]; grind
  · intro h
    refine ⟨interp pt H0 sh, hl ▸ interp_isPoly hH0.nodup sh, fun j hj => ?_⟩
    have := h j hj
    unfold syn at this; grind

theorem vandermonde_surj {pt : ι → F} {H : List ι} (hH : Distinct pt H) (t : Nat → F) :
    ∃ u : ι → F, ∀ h, h < H.length → lsum H (fun i => pt i ^ h * u i) = t h := by
  classical
  induction H generalizing t with
  | nil => exact ⟨fun _ => 0, fun h hh => absurd hh (by simp)⟩
  | cons a H ih =>
    have hH' : Distinct pt H := hH.subset (List.nodup_cons.1 hH.nodup).2 (List.subset_cons_self a H)
    have ha : a ∉ H := (List.nodup_cons.1 hH.nodup).1
    obtain ⟨u, hu⟩ := ih hH' fun h => t (h + 1) - pt a * t h
    have hne : ∀ i ∈ H, pt i - pt a ≠ 0 := fun i hi e =>
      ha (hH.inj i (List.mem_cons_of_mem _ hi) a List.mem_cons_self (by grind) ▸ hi)
    let w : ι → F := fun i => u i * (pt i - pt a)⁻¹
    refine ⟨fun i => if i = a then t 0 - lsum H w else w i, ?_⟩
    have e : ∀ h : Nat, lsum (a :: H) (fun i => pt i ^ h * if i = a then t 0 - lsum H w else w i)
        = pt a ^ h * (t 0 - lsum H w) + lsum H fun i => pt i ^ h * w i := by
      intro h
      rw [lsum_cons, if_pos rfl]
      congr 1
      exact lsum_congr fun i hi => by rw [if_neg fun e : i = a => ha (e ▸ hi)]
    intro h hh
    rw [e]
    induction h with
    | zero => rw [lsum_congr (g := w) fun i _ => by grind]; grind
    | succ h ihh =>
      have h1 := ihh (by omega)
      have h2 := hu h (by simp only [List.length_cons] at hh; omega)
      have h3 : lsum H (fun i => pt i ^ (h + 1) * w i)
          = pt a * lsum H (fun i => pt i ^ h * w i) + lsum H fun i => pt i ^ h * u i := by
        rw [← lsum_mul_left, ← lsum_add]
        apply lsum_congr
        intro i hi
        have := hne i hi
        simp only [w]
        grind
      rw [h3, h2]
      grind

end Fit

/-- φ respects sum, product and one. -/
structure IsHom {R E : Type} [CommRing R] [CommRing E] (φ : R → E) : Prop where
  add : ∀ a b, φ (a + b) = φ a + φ b
  mul : ∀ a b, φ (a * b) = φ a * φ b
  one : φ 1 = 1

namespace IsHom
section
variable {R E : Type} [CommRing R] [CommRing E] {φ : R → E} (h : IsHom φ)
include h

theorem zero : φ 0 = 0 := by
  have := h.add 0 0
  have e : (0 : R) + 0 = 0 := by grind
  rw [e] at this; grind

theorem neg (a : R) : φ (-a) = - φ a := by
  have := h.add (-a) a
  have e : -a + a = 0 := by grind
  rw [e, h.zero] at this; grind

theorem sub (a b : R) : φ (a - b) = φ a - φ b := by
  have e : a - b = a + -b := by grind
  rw [e, h.add, h.neg]; grind

theorem pow (a : R) (n : Nat) : φ (a ^ n) = φ a ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, h.one]
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, h.mul, ih]

theorem lsum {ι : Type} (l : List ι) (f : ι → R) : φ (lsum l f) = MM.lsum l fun i => φ (f i) := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => rw [lsum_cons, lsum_cons, h.add, ih]

theorem lprod {ι : Type} (l : List ι) (f : ι → R) : φ (lprod l f) = MM.lprod l fun i => φ (f i) := by
  induction l with
  | nil => exact h.one
  | cons a l ih => rw [lprod_cons, lprod_cons, h.mul, ih]

theorem peval (cs : List R) (x : R) : φ (peval cs x) = MM.peval (cs.map φ) (φ x) := by
  induction cs with
  | nil => exact h.zero
  | cons c cs ih => rw [List.map_cons, peval_cons, peval_cons, h.add, h.mul, ih]

theorem isPoly {n : Nat} {g : R → R} (hg : IsPoly n g) : ∃ G : E → E, IsPoly n G ∧ ∀ x, G (φ x) = φ (g x) := by
  obtain ⟨cs, h1, h2⟩ := hg
  exact ⟨MM.peval (cs.map φ), ⟨_, by simpa using h1, fun _ => rfl⟩, fun x => by rw [h2, h.peval]⟩
end

theorem id {R : Type} [CommRing R] : IsHom (fun x : R => x) := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem comp {R E G : Type} [CommRing R] [CommRing E] [CommRing G] {φ : R → E} {ψ : E → G}
    (h : IsHom φ) (h' : IsHom ψ) : IsHom fun x => ψ (φ x) :=
  ⟨fun a b => by rw [h.add, h'.add], fun a b => by rw [h.mul, h'.mul], by rw [h.one, h'.one]⟩

section
variable {F E : Type} [Field F] [Field E] {φ : F → E} (h : IsHom φ)
include h

theorem ne_zero {a : F} (ha : a ≠ 0) : φ a ≠ 0 := by
  intro e
  have h1 := h.mul a a⁻¹
  rw [Field.mul_inv_cancel ha, h.one, e] at h1
  grind

theorem inj {a b : F} (e : φ a = φ b) : a = b := by
  apply Classical.byContradiction
  intro hne
  have : a - b ≠ 0 := by grind
  have h1 := h.ne_zero this
  rw [h.sub, e] at h1
  grind

theorem inv (a : F) : φ a⁻¹ = (φ a)⁻¹ := by
  by_cases ha : a = 0
  · rw [ha, Field.inv_zero, h.zero, Field.inv_zero]
  · have h1 := h.mul a a⁻¹
    rw [Field.mul_inv_cancel ha, h.one] at h1
    have h2 := h.ne_zero ha
    grind

theorem distinct {ι : Type} {pt : ι → F} {S : List ι} (hS : Distinct pt S) : Distinct (fun i => φ (pt i)) S :=
  Distinct.of_inj hS.nodup fun i hi j hj e => hS.inj i hi j hj (h.inj e)

theorem lag {ι : Type} [DecidableEq ι] (pt : ι → F) (S : List ι) (i : ι) (x : F) :
    φ (lag pt S i x) = MM.lag (fun i => φ (pt i)) S i (φ x) := by
  unfold MM.lag
  rw [h.lprod]
  exact lprod_congr fun j _ => by rw [h.mul, h.inv, h.sub, h.sub]

theorem interp {ι : Type} [DecidableEq ι] (pt : ι → F) (S : List ι) (v : ι → F) (x : F) :
    φ (interp pt S v x) = MM.interp (fun i => φ (pt i)) S (fun i => φ (v i)) (φ x) := by
  unfold MM.interp
  rw [h.lsum]
  exact lsum_congr fun j _ => by rw [h.mul, h.lag]

theorem syn {ι : Type} [DecidableEq ι] (pt : ι → F) (H0 : List ι) (sh : ι → F) (j : ι) :
    φ (syn pt H0 sh j) = MM.syn (fun i => φ (pt i)) H0 (fun i => φ (sh i)) j := by
  unfold MM.syn
  rw [h.sub, h.interp]

theorem ell {ι : Type} (pt : ι → F) (C : List ι) (x : F) :
    φ (ell pt C x) = MM.ell (fun i => φ (pt i)) C (φ x) := by
  unfold MM.ell
  rw [h.lprod]
  exact lprod_congr fun j _ => by rw [h.mul, h.inv, h.sub, h.neg]

theorem fit {ι : Type} {pt : ι → F} {d : Nat} {S : List ι} {sh : ι → F} {v : F} (hf : Fit pt d S sh v) :
    Fit (fun i => φ (pt i)) d S (fun i => φ (sh i)) (φ v) := by
  obtain ⟨g, h1, h2, h3⟩ := hf
  obtain ⟨G, h4, h5⟩ := h.isPoly h1
  exact ⟨G, h4, fun i hi => by simp only [h5, h2 i hi], by rw [← h.zero, h5, h3]⟩
end
end IsHom

/-- E is F[Z] with 1, Z, ..., Z^(d-1) as a basis: an element is shared as 8 or 16 values of the base field
(specs/moulin-majority.md, section 1), and an element of an extension of degree d is its d coefficients, constant term
first (specs/moulin-majority-bytes.md, section 1). -/
structure Ext (F E : Type) [Field F] [Field E] where
  dim : Nat
  emb : F → E
  hom : IsHom emb
  Z : E
  coord : E → Nat → F
  span : ∀ e, lsum (List.range dim) (fun k => emb (coord e k) * Z ^ k) = e
  indep : ∀ c : Nat → F, lsum (List.range dim) (fun k => emb (c k) * Z ^ k) = 0 → ∀ k, k < dim → c k = 0

namespace Ext
variable {F E : Type} [Field F] [Field E] (X : Ext F E)

/-- The element with the given coefficients. -/
def ofCoords (c : Nat → F) : E := lsum (List.range X.dim) fun k => X.emb (c k) * X.Z ^ k

theorem ofCoords_coord (e : E) : X.ofCoords (X.coord e) = e := X.span e

theorem ofCoords_congr {c c' : Nat → F} (h : ∀ k, k < X.dim → c k = c' k) : X.ofCoords c = X.ofCoords c' :=
  lsum_congr fun k hk => by rw [h k (List.mem_range.1 hk)]

theorem ofCoords_add (c c' : Nat → F) : X.ofCoords (fun k => c k + c' k) = X.ofCoords c + X.ofCoords c' := by
  unfold ofCoords; rw [← lsum_add]; exact lsum_congr fun k _ => by rw [X.hom.add]; grind

theorem ofCoords_sub (c c' : Nat → F) : X.ofCoords (fun k => c k - c' k) = X.ofCoords c - X.ofCoords c' := by
  unfold ofCoords; rw [← lsum_sub]; exact lsum_congr fun k _ => by rw [X.hom.sub]; grind

theorem ofCoords_smul (a : F) (c : Nat → F) : X.ofCoords (fun k => a * c k) = X.emb a * X.ofCoords c := by
  unfold ofCoords; rw [← lsum_mul_left]; exact lsum_congr fun k _ => by rw [X.hom.mul]; grind

theorem ofCoords_zero : X.ofCoords (fun _ => 0) = 0 :=
  lsum_eq_zero fun k _ => by rw [X.hom.zero]; grind

theorem ofCoords_lsum {κ : Type} (l : List κ) (c : κ → Nat → F) :
    X.ofCoords (fun k => lsum l fun a => c a k) = lsum l fun a => X.ofCoords (c a) := by
  induction l with
  | nil => exact X.ofCoords_zero
  | cons a l ih => simp only [lsum_cons]; rw [X.ofCoords_add, ih]

theorem ofCoords_inj {c c' : Nat → F} (h : X.ofCoords c = X.ofCoords c') : ∀ k, k < X.dim → c k = c' k := by
  intro k hk
  have := X.indep (fun k => c k - c' k) (by
    have := X.ofCoords_sub c c'
    unfold ofCoords at this h
    rw [this, h]; grind) k hk
  grind

theorem coord_ofCoords (c : Nat → F) : ∀ k, k < X.dim → X.coord (X.ofCoords c) k = c k :=
  X.ofCoords_inj (X.ofCoords_coord _)

theorem coord_add (a b : E) (k : Nat) (hk : k < X.dim) : X.coord (a + b) k = X.coord a k + X.coord b k := by
  have := X.coord_ofCoords (fun k => X.coord a k + X.coord b k) k hk
  rwa [X.ofCoords_add, X.ofCoords_coord, X.ofCoords_coord] at this

theorem coord_sub (a b : E) (k : Nat) (hk : k < X.dim) : X.coord (a - b) k = X.coord a k - X.coord b k := by
  have := X.coord_ofCoords (fun k => X.coord a k - X.coord b k) k hk
  rwa [X.ofCoords_sub, X.ofCoords_coord, X.ofCoords_coord] at this

theorem coord_smul (a : F) (b : E) (k : Nat) (hk : k < X.dim) : X.coord (X.emb a * b) k = a * X.coord b k := by
  have := X.coord_ofCoords (fun k => a * X.coord b k) k hk
  rwa [X.ofCoords_smul, X.ofCoords_coord] at this

theorem coord_zero (k : Nat) (hk : k < X.dim) : X.coord 0 k = 0 := by
  have := X.coord_ofCoords (fun _ => 0) k hk
  rwa [X.ofCoords_zero] at this

theorem coord_isPoly {n : Nat} {G : E → E} (hG : IsPoly n G) (k : Nat) (hk : k < X.dim) :
    IsPoly n fun x => X.coord (G (X.emb x)) k := by
  obtain ⟨cs, h1, h2⟩ := hG
  refine ⟨cs.map fun c => X.coord c k, by simpa using h1, fun x => ?_⟩
  show X.coord (G (X.emb x)) k = _
  rw [h2]
  clear h1 h2
  induction cs with
  | nil => exact X.coord_zero k hk
  | cons c cs ih => rw [List.map_cons, peval_cons, peval_cons, X.coord_add _ _ k hk, X.coord_smul _ _ k hk, ih]

theorem fit_iff {ι : Type} (pt : ι → F) (d : Nat) (S : List ι) (sh : ι → E) (v : E) :
    Fit (fun i => X.emb (pt i)) d S sh v ↔ ∀ k, k < X.dim → Fit pt d S (fun i => X.coord (sh i) k) (X.coord v k) := by
  constructor
  · rintro ⟨G, h1, h2, h3⟩ k hk
    refine ⟨_, X.coord_isPoly h1 k hk, fun i hi => by simp only [h2 i hi], ?_⟩
    simp only [X.hom.zero, h3]
  · intro h
    have := Fit.lsum (l := List.range X.dim)
      (sh := fun k i => X.Z ^ k * X.emb (X.coord (sh i) k)) (v := fun k => X.Z ^ k * X.emb (X.coord v k))
      fun k hk => (X.hom.fit (h k (List.mem_range.1 hk))).smul _
    have e : ∀ e : E, lsum (List.range X.dim) (fun k => X.Z ^ k * X.emb (X.coord e k)) = e := fun e => by
      rw [lsum_congr (g := fun k => X.emb (X.coord e k) * X.Z ^ k) fun k _ => by grind]; exact X.span e
    simp only [e] at this
    exact this

theorem fit_ofCoords {ι : Type} {pt : ι → F} {d : Nat} {S : List ι} {sh : Nat → ι → F} {v : Nat → F}
    (h : ∀ k, k < X.dim → Fit pt d S (sh k) (v k)) :
    Fit (fun i => X.emb (pt i)) d S (fun i => X.ofCoords fun k => sh k i) (X.ofCoords v) := by
  rw [X.fit_iff]
  intro k hk
  rw [X.coord_ofCoords v k hk]
  exact (h k hk).congr fun i _ => X.coord_ofCoords (fun k => sh k i) k hk

theorem interp_ofCoords {ι : Type} [DecidableEq ι] (pt : ι → F) (S : List ι) (sh : Nat → ι → F) (x : F) :
    interp (fun i => X.emb (pt i)) S (fun i => X.ofCoords fun k => sh k i) (X.emb x)
      = X.ofCoords fun k => interp pt S (sh k) x := by
  unfold interp
  rw [X.ofCoords_lsum]
  exact lsum_congr fun i _ => by rw [X.ofCoords_smul, X.hom.lag]

theorem card_eq [FinT F] [FinT E] : card E = card F ^ X.dim := by
  rw [← card_fin X.dim, ← card_fun]
  apply card_eq_of_inv (fun e (k : Fin X.dim) => X.coord e k)
    (fun c => X.ofCoords fun k => if h : k < X.dim then c ⟨k, h⟩ else 0)
  · intro e
    rw [X.ofCoords_congr (c' := X.coord e) fun k hk => by simp [hk], X.ofCoords_coord]
  · intro c
    funext k
    rw [X.coord_ofCoords _ _ k.2]; simp

/-- A field is an extension of itself of degree one. -/
def refl (F : Type) [Field F] : Ext F F where
  dim := 1
  emb := fun x => x
  hom := IsHom.id
  Z := 1
  coord := fun e _ => e
  span := fun e => by simp only [List.range_succ, List.range_zero, List.nil_append, lsum_cons, lsum_nil]; grind
  indep := fun c h k hk => by
    simp only [List.range_succ, List.range_zero, List.nil_append, lsum_cons, lsum_nil] at h
    have : k = 0 := by omega
    subst this; grind

end Ext

theorem pow_card_sub_one {F : Type} [Field F] [FinT F] {a : F} (ha : a ≠ 0) : a ^ (card F - 1) = 1 := by
  classical
  let l := (univ F).filter (· ≠ 0)
  have hl : l.Nodup := nodup_univ.sublist List.filter_sublist
  have hm : ∀ x, x ∈ l ↔ x ≠ 0 := fun x => by simp [l, mem_univ]
  have hlen : l.length + 1 = card F := length_filter_ne nodup_univ (mem_univ 0)
  have hp : (l.map (a * ·)).Perm l := by
    rw [List.perm_ext_iff_of_nodup (nodup_map_of_injOn _ hl fun x _ y _ e => by grind) hl]
    intro x
    rw [List.mem_map, hm]
    constructor
    · rintro ⟨y, hy, rfl⟩; have := (hm y).1 hy; grind
    · intro hx; exact ⟨a⁻¹ * x, (hm _).2 (by grind), by grind⟩
  have h1 := lprod_perm hp (fun x => x)
  rw [lprod_map, lprod_mul, lprod_const] at h1
  have h2 : lprod l (fun x => x) ≠ 0 := lprod_ne_zero fun x hx => (hm x).1 hx
  have : card F - 1 = l.length := by omega
  rw [this]
  generalize a ^ l.length = u at h1
  grind

end MM
