set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false

namespace FinSum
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

theorem cnt_true : cnt (fun _ : α => True) = card α := by
  unfold cnt card; simp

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

theorem nsum_le {g : α → Nat} {d : Nat} (h : ∀ a, g a ≤ d) : nsum g ≤ d * card α :=
  list_sum_le fun a _ => h a

open Classical in
theorem cnt_eq_nsum (p : α → Prop) : cnt p = nsum fun a => if p a then 1 else 0 := by
  unfold cnt nsum
  generalize univ α = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : p a <;> simp [h] <;> omega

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

theorem lsum_mul_left (l : List ι) (c : R) (f : ι → R) : lsum l (fun a => c * f a) = c * lsum l f := by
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

theorem lsum_range_succ (n : Nat) (f : Nat → R) :
    lsum (List.range (n + 1)) f = lsum (List.range n) f + f n := by
  rw [List.range_succ, lsum_append, lsum_cons, lsum_nil]; grind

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

end Sums

section Poly
variable {R : Type} [CommRing R]

/-- Value of the polynomial with the listed coefficients, constant term first. -/
def peval : List R → R → R
  | [], _ => 0
  | c :: cs, x => c + x * peval cs x

@[simp] theorem peval_nil (x : R) : peval [] x = 0 := rfl
@[simp] theorem peval_cons (c : R) (cs : List R) (x : R) : peval (c :: cs) x = c + x * peval cs x := rfl

theorem peval_eq_zero_of_all {cs : List R} (h : ∀ c ∈ cs, c = 0) (x : R) : peval cs x = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [peval_cons, h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]; grind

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

theorem linear (a b : R) : IsPoly 2 fun x : R => (x - a) * b :=
  (id.sub (const 1 a)).mul_const b

theorem lprod_linear {ι : Type} {l : List ι} {g : ι → R → R} (h : ∀ i ∈ l, IsPoly 2 (g i)) :
    IsPoly (l.length + 1) fun x => lprod l fun i => g i x := by
  induction l with
  | nil => exact const 0 1
  | cons a l ih =>
    have := (h a List.mem_cons_self).mul (n := 1) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
    exact this.mono (by simp only [List.length_cons]; omega)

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

end Roots

section Lagrange
variable {F : Type} [Field F] {ι : Type}

/-- The elements of S are distinct and have distinct points. -/
def Distinct (pt : ι → F) (S : List ι) : Prop := (S.map pt).Nodup

theorem Distinct.nodup {pt : ι → F} {S : List ι} (h : Distinct pt S) : S.Nodup := nodup_of_map pt h

theorem Distinct.inj {pt : ι → F} {S : List ι} (h : Distinct pt S) :
    ∀ i ∈ S, ∀ j ∈ S, pt i = pt j → i = j := injOn_of_nodup_map pt h

theorem Distinct.of_inj {pt : ι → F} {S : List ι} (hS : S.Nodup) (h : ∀ i ∈ S, ∀ j ∈ S, pt i = pt j → i = j) :
    Distinct pt S := nodup_map_of_injOn pt hS h

theorem IsPoly.eq_of_pts {n : Nat} {g g' : F → F} (h : IsPoly n g) (h' : IsPoly n g') {pt : ι → F}
    {S : List ι} (hS : Distinct pt S) (hl : n ≤ S.length) (hr : ∀ i ∈ S, g (pt i) = g' (pt i)) (x : F) :
    g x = g' x :=
  h.eq_of_agree h' hS (by simpa using hl) (fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact hr i hi) x

variable [DecidableEq ι]

/-- The Lagrange weight at x of i in S (for i in S). -/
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

theorem interp_poly {pt : ι → F} {S : List ι} (hS : Distinct pt S) {n : Nat} {g : F → F}
    (hg : IsPoly n g) (hn : n ≤ S.length) (x : F) : interp pt S (fun i => g (pt i)) x = g x :=
  (interp_isPoly hS.nodup _).eq_of_pts (hg.mono hn) hS (Nat.le_refl _) (fun _ hi => interp_pt hS _ hi) x

end Lagrange

end FinSum
