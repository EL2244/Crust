section
set_option linter.unusedSectionVars false

namespace Arith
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
/-- The number of elements that satisfy p. The probability of p under the uniform distribution is cnt p / card α. -/
noncomputable def cnt {α : Type} [FinT α] (p : α → Prop) : Nat :=
  (univ α).countP fun a => decide (p a)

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

section Count
variable {α β : Type} [FinT α] [FinT β]

theorem mem_univ (a : α) : a ∈ univ α := FinT.complete a
theorem nodup_univ : (univ α).Nodup := FinT.nodup

theorem cnt_eq_countP (p : α → Prop) [DecidablePred p] :
    cnt p = (univ α).countP fun a => decide (p a) := by
  unfold cnt
  congr 1
  funext a
  congr

open Classical in
theorem cnt_eq_length (p : α → Prop) : cnt p = ((univ α).filter fun a => decide (p a)).length := by
  unfold cnt; rw [List.countP_eq_length_filter]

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

end Count

instance (n : Nat) : FinT (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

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

section Sums
variable {R : Type} [CommRing R] {ι : Type}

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

theorem pow (n : Nat) : IsPoly (n + 1) fun x : R => x ^ n := by
  induction n with
  | zero => exact (const 0 1).congr fun x => by grind
  | succ n ih => exact ih.X_mul.congr fun x => by grind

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

/-- The parties of S are distinct and have distinct points. -/
def Distinct (pt : ι → F) (S : List ι) : Prop := (S.map pt).Nodup

theorem Distinct.nodup {pt : ι → F} {S : List ι} (h : Distinct pt S) : S.Nodup := nodup_of_map pt h

theorem Distinct.inj {pt : ι → F} {S : List ι} (h : Distinct pt S) :
    ∀ i ∈ S, ∀ j ∈ S, pt i = pt j → i = j := injOn_of_nodup_map pt h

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

theorem interp_poly {pt : ι → F} {S : List ι} (hS : Distinct pt S) {n : Nat} {g : F → F}
    (hg : IsPoly n g) (hn : n ≤ S.length) (x : F) : interp pt S (fun i => g (pt i)) x = g x :=
  (interp_isPoly hS.nodup _).eq_of_pts (hg.mono hn) hS (Nat.le_refl _) (fun _ hi => interp_pt hS _ hi) x

end Lagrange

end Arith
end

section
set_option linter.unusedSectionVars false
namespace Arith
open Lean.Grind

/-- What the field structure needs of an odd prime p. -/
class PrimeMod (p : Nat) : Prop where
  three_le : 3 ≤ p
  fermat : ∀ x : Nat, x % p ≠ 0 → x ^ (p - 1) % p = 1

namespace Fp
variable {p : Nat} [NeZero p]

theorem val_ofNat' (n : Nat) : (Fin.ofNat p n).val = n % p := rfl

theorem val_pow (a : Fin p) (n : Nat) : (a ^ n).val = a.val ^ n % p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Lean.Grind.Fin.pow_succ, Fin.val_mul, ih, Nat.pow_succ, Nat.mod_mul_mod]

/-- a⁻¹ = a^(p-2). -/
def inv (a : Fin p) : Fin p := a ^ (p - 2)

theorem inv_eq_pow (a : Fin p) : inv a = a ^ (p - 2) := rfl

variable [h : PrimeMod p]

theorem val_one' : (1 : Fin p).val = 1 := by
  have := h.three_le
  show 1 % p = 1
  exact Nat.mod_eq_of_lt (by omega)

theorem val_ne_zero {a : Fin p} (ha : a ≠ 0) : a.val % p ≠ 0 := by
  rw [Nat.mod_eq_of_lt a.isLt]
  intro e; apply ha; apply Fin.ext; rw [e]; rfl

theorem pow_card_sub_one {a : Fin p} (ha : a ≠ 0) : a ^ (p - 1) = 1 := by
  apply Fin.ext; rw [val_pow, h.fermat _ (val_ne_zero ha), val_one']

theorem mul_inv {a : Fin p} (ha : a ≠ 0) : a * inv a = 1 := by
  have := h.three_le
  rw [inv_eq_pow, ← pow_card_sub_one ha, show p - 1 = (p - 2) + 1 by omega,
    Lean.Grind.Fin.pow_succ, Lean.Grind.Fin.mul_comm]

theorem inv_zero' : inv (0 : Fin p) = 0 := by
  have := h.three_le
  rw [inv_eq_pow, show p - 2 = (p - 3) + 1 by omega, Lean.Grind.Fin.pow_succ]
  exact Semiring.mul_zero _

theorem zero_ne_one' : (0 : Fin p) ≠ 1 := by
  intro e
  have := congrArg Fin.val e
  rw [val_one'] at this
  exact absurd this (by show ¬ (0 % p = 1); simp)

theorem inv_inv' (a : Fin p) : inv (inv a) = a := by
  by_cases ha : a = 0
  · rw [ha, inv_zero', inv_zero']
  · have h1 := mul_inv ha
    have hb : inv a ≠ 0 := by
      intro e; rw [e, Semiring.mul_zero] at h1; exact zero_ne_one' h1
    have h2 := mul_inv hb
    generalize inv (inv a) = c at *
    generalize inv a = b at *
    calc c = (a * b) * c := by rw [h1, Semiring.one_mul]
      _ = a * (b * c) := Semiring.mul_assoc _ _ _
      _ = a := by rw [h2, Semiring.mul_one]

theorem inv_one' : inv (1 : Fin p) = 1 := by
  have := mul_inv (a := (1 : Fin p)) (fun e => zero_ne_one' e.symm)
  rwa [Semiring.one_mul] at this

/-- Integer powers. -/
def zpow (a : Fin p) : Int → Fin p
  | .ofNat n => a ^ n
  | .negSucc n => inv (a ^ (n + 1))

end Fp

/-- Integers modulo p. -/
def ZP (p : Nat) : Type := Fin p

namespace ZP
variable {p : Nat} [NeZero p]

instance instCommRing : CommRing (ZP p) := inferInstanceAs (CommRing (Fin p))
instance : DecidableEq (ZP p) := inferInstanceAs (DecidableEq (Fin p))
instance : IsCharP (ZP p) p := inferInstanceAs (IsCharP (Fin p) p)

variable [h : PrimeMod p]

/-- a⁻¹ = a^(p-2). -/
def inv (a : ZP p) : ZP p := Fp.inv a

instance instField : Field (ZP p) where
  toCommRing := instCommRing
  inv := inv
  div a b := a * inv b
  zpow := ⟨Fp.zpow⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := Fp.zero_ne_one'
  inv_zero := Fp.inv_zero'
  mul_inv_cancel := Fp.mul_inv
  zpow_zero _ := rfl
  zpow_succ a n := by
    show Fp.zpow a (Int.ofNat (n + 1)) = Fp.zpow a (Int.ofNat n) * (show Fin p from a)
    exact Lean.Grind.Fin.pow_succ a n
  zpow_neg a n := by
    show Fp.zpow a (-n) = Fp.inv (Fp.zpow a n)
    match n with
    | .ofNat 0 => exact Fp.inv_one'.symm
    | .ofNat (k + 1) => rfl
    | .negSucc k => exact (Fp.inv_inv' _).symm

end ZP

end Arith
end

section

namespace Arith

/-- Residues modulo p.  A type of its own, so that division is the field's and not that of Fin. -/
abbrev Zp (p : Nat) : Type := Arith.ZP p

/-- What the construction needs of p: p ≥ 3 and Fermat's little theorem. -/
class FermatPrime (p : Nat) : Prop where
  three_le : 3 ≤ p
  fermat : ∀ x : Nat, x % p ≠ 0 → x ^ (p - 1) % p = 1

instance {p : Nat} [h : FermatPrime p] : NeZero p := ⟨by have := h.three_le; omega⟩
instance {p : Nat} [h : FermatPrime p] : Arith.PrimeMod p := ⟨h.three_le, h.fermat⟩

end Arith
end

namespace Arith

instance (p : Nat) : FinT (Zp p) := inferInstanceAs (FinT (Fin p))

instance : FermatPrime 7 := ⟨by decide, fun x hx => by
  have : ∀ r, r < 7 → r ≠ 0 → r ^ 6 % 7 = 1 := by decide
  rw [Nat.pow_mod]; exact this _ (Nat.mod_lt _ (by decide)) hx⟩

end Arith
