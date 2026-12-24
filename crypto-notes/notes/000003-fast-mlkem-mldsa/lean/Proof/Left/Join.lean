import Proof.Left.Rel
import Proof.Left.Bits
/-! # Joins -/
namespace PQ.Left
open NistP.Edge
variable {Γ : Ctx}

theorem either_is {a b : V} {x} : (either a b).Is Γ x := by
  unfold either; cases a.isHigh || b.isHigh <;> trivial

theorem either_low {a b : V} (h : (either a b).isHigh = false) : a.isHigh = false ∧ b.isHigh = false := by
  unfold either at h; cases e : a.isHigh <;> cases e' : b.isHigh <;> simp_all [V.isHigh]

theorem V.join_is {a b : V} {x} (h : a.Is Γ x ∨ b.Is Γ x) : (a.join b).Is Γ x := by
  unfold V.join
  by_cases e : a = b
  · subst e; simpa using h
  simp only [e, decide_false, Bool.cond_false]
  split
  · rename_i r _ r' _
    by_cases c : r = r'
    · subst c
      simp only [decide_true, Bool.cond_true]
      rcases h with ⟨u, p, e, b, -⟩ | ⟨u, p, e, b, -⟩ <;> exact ⟨u, p, e, b, nofun⟩
    · simp only [c, decide_false, Bool.cond_false]; trivial
  · exact either_is

theorem V.join_left {a b : V} {x} (h : a.Is Γ x) : (a.join b).Is Γ x := V.join_is (.inl h)
theorem V.join_right {a b : V} {x} (h : b.Is Γ x) : (a.join b).Is Γ x := V.join_is (.inr h)

theorem V.join_low {a b : V} (h : (a.join b).isHigh = false) : a.isHigh = false ∧ b.isHigh = false := by
  unfold V.join at h
  by_cases e : a = b
  · subst e; simpa using h
  simp only [e, decide_false, Bool.cond_false] at h
  split at h
  · exact ⟨rfl, rfl⟩
  · exact either_low h

theorem Le.refl (s : S) : Le Γ s s := fun _ _ => .refl
theorem Le.trans {s t u : S} (h : Le Γ s t) (k : Le Γ t u) : Le Γ s u := fun c c' b => ((h c c' b).trans (k c c' (h c c' b).both) fun _ _ => trivial).mono id fun _ _ => trivial

/-- `b` says no more than `a`. -/
structure Obj.Le (a b : Obj) : Prop where
  size : b.size = a.size
  free : b.free = a.free
  out : b.out = a.out
  differs : ∀ i, a.Differs i → b.Differs i
  fixed : ∀ i, a.fixed.testBit i = true → b.fixed.testBit i = true

def V.Le (Γ : Ctx) (a b : V) : Prop := (∀ x, a.Is Γ x → b.Is Γ x) ∧ (b.isHigh = false → a.isHigh = false)

def Each {α : Type} (R : α → α → Prop) (l r : List α) : Prop := l.length = r.length ∧ ∀ (i : Nat) a b, l[i]? = some a → r[i]? = some b → R a b

theorem Each.get {α : Type} {R : α → α → Prop} {l r : List α} (h : Each R l r) {i : Nat} {b} (e : r[i]? = some b) : ∃ a, l[i]? = some a ∧ R a b := by
  have lt : i < l.length := h.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  exact ⟨_, List.getElem?_eq_getElem lt, h.2 i _ _ (List.getElem?_eq_getElem lt) e⟩

theorem Each.get' {α : Type} {R : α → α → Prop} {l r : List α} (h : Each R l r) {i : Nat} {a} (e : l[i]? = some a) : ∃ b, r[i]? = some b ∧ R a b := by
  have lt : i < r.length := h.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  exact ⟨_, List.getElem?_eq_getElem lt, h.2 i _ _ e (List.getElem?_eq_getElem lt)⟩

theorem Each.refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) (l : List α) : Each R l l := ⟨rfl, fun _ a _ x y => by cases x.symm.trans y; exact h a⟩

theorem all2_each {α : Type} {f : α → α → Bool} : ∀ {l r : List α}, all2 f l r = true → Each (f · · = true) l r
  | [], [], _ => ⟨rfl, by simp⟩
  | a :: l, b :: r, h => by
    simp only [all2, Bool.and_eq_true] at h
    have := all2_each h.2
    refine ⟨by simp [this.1], fun i x y u v => ?_⟩
    cases i with
    | zero => cases u; cases v; exact h.1
    | succ i => exact this.2 i x y u v
  | [], _ :: _, h | _ :: _, [], h => by simp [all2] at h

theorem Each.zipWith {α : Type} {Q R : α → α → Prop} {f : α → α → α} {l r : List α} (h : Each Q l r) :
    ((∀ a b, Q a b → R a (f a b)) → Each R l (List.zipWith f l r)) ∧ ((∀ a b, Q a b → R b (f a b)) → Each R r (List.zipWith f l r)) := by
  have key : ∀ (i : Nat) c, (List.zipWith f l r)[i]? = some c → ∃ a b, l[i]? = some a ∧ r[i]? = some b ∧ c = f a b := fun i c e => by
    rw [List.getElem?_zipWith] at e
    cases x : l[i]? <;> cases y : r[i]? <;> simp only [x, y, reduceCtorEq, Option.some.injEq] at e
    exact ⟨_, _, rfl, rfl, e.symm⟩
  refine ⟨fun k => ⟨by simp [h.1], fun i a c x z => ?_⟩, fun k => ⟨by simp [h.1], fun i a c x z => ?_⟩⟩ <;> obtain ⟨u, w, p, q, rfl⟩ := key i c z
  · cases x.symm.trans p; exact k _ _ (h.2 i _ _ p q)
  · cases x.symm.trans q; exact k _ _ (h.2 i _ _ p q)

theorem Vals.le {l r x} (h : Vals Γ l x) (k : Each (V.Le Γ) l r) : Vals Γ r x :=
  ⟨k.1 ▸ h.1, fun i _ y e f => let ⟨a, u, w⟩ := k.get e; w.1 y (h.2 i a y u f)⟩

theorem Same.le {l r x x'} (h : Same l x x') (k : Each (V.Le Γ) l r) : Same r x x' :=
  fun i _ e z => let ⟨a, u, w⟩ := k.get e; h i a u (w.2 z)

theorem Obj.Le.refl (a : Obj) : a.Le a := ⟨rfl, rfl, rfl, fun _ => id, fun _ => id⟩

theorem le_of {s t : S} (hv : Each (V.Le Γ) s.vars t.vars) (ha : Each Obj.Le s.args t.args) (hl : Each Obj.Le s.locs t.locs)
    (hf : ∀ x ∈ t.facts, x ∈ s.facts)
    (hx : ∀ m, Holds Γ s m → ∀ j o i, t.args[j]? = some o → o.after.testBit i = true ∨ o.fixed.testBit i = true → Γ.after j i) : Le Γ s t := by
  have obj : ∀ r b, t.obj r = some b → ∃ a, s.obj r = some a ∧ a.Le b := fun r b e => by
    cases r with
    | arg j => exact ha.get e
    | glob g => exact ⟨b, e, .refl b⟩
    | loc i => exact hl.get e
  have holds : ∀ m, Holds Γ s m → Holds Γ t m := fun m h =>
    ⟨hl.1 ▸ h.size, h.const, fun r o e real out free => let ⟨a, u, w⟩ := obj r o e; w.size ▸ h.extent r a u real (w.out ▸ out) (w.free ▸ free),
      fun r r' o e out => let ⟨a, u, w⟩ := obj r o e; h.apart r r' a u (w.out ▸ out), fun x hx => h.facts x (hf x hx), fun x hx => h.low x (hf x hx), hx m h⟩
  refine fun c c' b => ⟨⟨holds _ b.one, holds _ b.two, hl.1.symm, fun ⟨j, o, i, e, real, z, ne⟩ => ?_, fun e a => .inr ⟨⟨fun r o i u real d => ?_,
    fun x hx => e.facts x (hf x hx)⟩, a.1.le hv, trivial⟩⟩, b.vars.le hv, b.vars'.le hv⟩
  · obtain ⟨o', u, w⟩ := ha.get' e
    exact ⟨j, o', i, u, real, w.fixed i z, ne⟩
  · obtain ⟨a, u, w⟩ := obj r o u
    exact e.cells r a i u real fun x => d (w.differs i x)

theorem Obj.alike_iff {a b : Obj} : a.alike b = true ↔ a.size = b.size ∧ a.free = b.free ∧ a.out = b.out ∧ a.after = b.after ∧
    within a.fixed a.after = true ∧ within b.fixed b.after = true := by
  simp [Obj.alike, and_assoc]

theorem Obj.join_left {a b : Obj} : a.Le (a.join b) :=
  ⟨rfl, rfl, rfl, fun i h => h.imp (by simp +contextual [Obj.join]) (by simp +contextual [Obj.join]), by simp +contextual [Obj.join]⟩

theorem Obj.join_right {a b : Obj} (h : a.alike b = true) : b.Le (a.join b) :=
  have h := Obj.alike_iff.1 h
  ⟨h.1, h.2.1, h.2.2.1, fun i d => d.imp (by simp +contextual [Obj.join]) (by simp +contextual [Obj.join, h.1]), by simp +contextual [Obj.join]⟩

theorem V.le_left (a b : V) : V.Le Γ a (a.join b) := ⟨fun _ => V.join_left, fun h => (V.join_low h).1⟩
theorem V.le_right (a b : V) : V.Le Γ b (a.join b) := ⟨fun _ => V.join_right, fun h => (V.join_low h).2⟩

theorem alike_each {s t : S} (h : s.alike t = true) :
    Each (fun _ _ => True) s.vars t.vars ∧ Each (Obj.alike · · = true) s.args t.args ∧ Each (Obj.alike · · = true) s.locs t.locs := by
  simp only [S.alike, Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨⟨h.1.1, fun _ _ _ _ _ => trivial⟩, all2_each h.1.2, all2_each h.2⟩

theorem join_after {s t : S} (h : Each (Obj.alike · · = true) s.args t.args) {j : Nat} {o i} (e : (s.join t).args[j]? = some o)
    (z : o.after.testBit i = true ∨ o.fixed.testBit i = true) :
    ∃ a b, s.args[j]? = some a ∧ t.args[j]? = some b ∧ a.after.testBit i = true ∧ b.after.testBit i = true := by
  simp only [S.join, List.getElem?_zipWith] at e
  cases x : s.args[j]? <;> cases y : t.args[j]? <;> simp only [x, y, reduceCtorEq, Option.some.injEq] at e
  subst e
  obtain ⟨-, -, -, u, v, w⟩ := Obj.alike_iff.1 (h.2 j _ _ x y)
  refine ⟨_, _, rfl, rfl, and_self_iff.2 ?_ |>.imp_right (u ▸ ·)⟩
  simp only [Obj.join, Nat.testBit_or, Bool.or_eq_true] at z
  rcases z with z | z | z
  · exact z
  · exact within_bit v z
  · exact u ▸ within_bit w z

theorem join_left {s t : S} (h : s.alike t = true) : Le Γ s (s.join t) :=
  have ⟨v, a, l⟩ := alike_each h
  le_of (v.zipWith.1 fun a b _ => a.le_left b) (a.zipWith.1 fun _ _ _ => Obj.join_left) (l.zipWith.1 fun _ _ _ => Obj.join_left)
    (fun _ hx => (List.mem_filter.1 hx).1) fun _ k j _ i e z => let ⟨x, _, p, _, q, _⟩ := join_after a e z; k.after j x i p (.inl q)

theorem join_right {s t : S} (h : s.alike t = true) : Le Γ t (s.join t) :=
  have ⟨v, a, l⟩ := alike_each h
  le_of (v.zipWith.2 fun a b _ => a.le_right b) (a.zipWith.2 fun _ _ => Obj.join_right) (l.zipWith.2 fun _ _ => Obj.join_right)
    (fun _ hx => by simpa using (List.mem_filter.1 hx).2) fun _ k j _ i e z => let ⟨_, y, _, p, _, q⟩ := join_after a e z; k.after j y i p (.inl q)

theorem Each.flip {α : Type} {Q R : α → α → Prop} {l r : List α} (h : Each Q l r) (k : ∀ a b, Q a b → R b a) : Each R r l :=
  ⟨h.1.symm, fun i a b x y => k _ _ (h.2 i b a y x)⟩

theorem Obj.covers_le {a b : Obj} (h : a.covers b = true) : b.Le a := by
  simp only [Obj.covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h, u⟩, v⟩, w⟩ := h
  have h := Obj.alike_iff.1 h
  exact ⟨h.1, h.2.1, h.2.2.1, fun i d => d.imp (within_bit u) fun x => ⟨v.resolve_right (by simp [x.1]), h.1 ▸ x.2⟩, fun _ => within_bit w⟩

theorem covers_sound {s t : S} (h : s.covers t = true) : Le Γ t s := by
  simp only [S.covers, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨v, f⟩, a⟩, l⟩ := h
  refine le_of ((all2_each v).flip fun a b e => ?_) ((all2_each a).flip fun _ _ => Obj.covers_le) ((all2_each l).flip fun _ _ => Obj.covers_le)
    (fun x hx => by simpa using f x hx) fun _ k j o i e z => ?_
  · have := V.le_right (Γ := Γ) a b
    rwa [of_decide_eq_true e] at this
  · obtain ⟨b, p, c⟩ := (all2_each a).get' e
    simp only [Obj.covers, Bool.and_eq_true] at c
    obtain ⟨-, -, -, u, w, -⟩ := Obj.alike_iff.1 c.1.1.1
    exact k.after j b i p (.inl (u ▸ z.elim id (within_bit w)))

theorem widen_sound {E s seen left} : Le Γ s (widen E s seen left) := by
  unfold widen
  split
  · rename_i t r
    cases h : s.alike t
    · exact Le.refl s
    simp only [Bool.cond_true]
    cases Nat.blt E.unroll (t :: r).length
    · cases left
      · exact Le.refl s
      · exact le_of ((alike_each h).1.zipWith.1 fun a b _ => a.le_left b) (.refl Obj.Le.refl _) (.refl Obj.Le.refl _) (fun _ => id) fun _ k => k.after
    · exact join_left h
  · exact Le.refl s

theorem Res.Le.refl (a : Res) : a.Le Γ a := fun _ => ⟨id, fun _ _ _ => id⟩
theorem Res.Le.trans {a b c : Res} (h : a.Le Γ b) (k : b.Le Γ c) : a.Le Γ c := fun e =>
  ⟨(k e).1 ∘ (h e).1, fun e' x y z => (k e).2 e' ((h e).1 x) ((h e').1 y) ((h e).2 e' x y z)⟩

theorem Res.ok_le {a b : V} (h : V.Le Γ a b) : (Res.ok [a]).Le Γ (.ok [b]) := fun e => by
  have k : Each (V.Le Γ) [a] [b] := ⟨rfl, fun i x y u v => by cases i <;> simp at u v; subst u v; exact h⟩
  refine ⟨fun ⟨x, p, q⟩ => ⟨x, p, q.le k⟩, ?_⟩
  rintro _ ⟨x, rfl, -⟩ ⟨y, rfl, -⟩ z
  exact Same.le z k

theorem Res.ret_le {a b : V} (h : V.Le Γ a b) : (Res.ret a).Le Γ (.ret b) := fun e => by
  refine ⟨fun ⟨x, p, q⟩ => ⟨x, p, h.1 x q⟩, ?_⟩
  rintro _ ⟨x, rfl, -⟩ ⟨y, rfl, -⟩ z
  exact fun w => z (h.2 w)

theorem Res.join_le {a b c : Res} (h : a.join b = some c) : a.Le Γ c ∧ b.Le Γ c ∧ (c = .cont ↔ a = .cont) ∧ (c = .cont ↔ b = .cont) := by
  unfold Res.join at h
  split at h
  · rename_i x y
    cases e : x.near y <;> simp only [e, Bool.cond_false, Bool.cond_true, reduceCtorEq, Option.some.injEq] at h
    subst h; exact ⟨Res.ok_le (x.le_left y), Res.ok_le (x.le_right y), by simp, by simp⟩
  · rename_i x y
    cases e : x.near y <;> simp only [e, Bool.cond_false, Bool.cond_true, reduceCtorEq, Option.some.injEq] at h
    subst h; exact ⟨Res.ret_le (x.le_left y), Res.ret_le (x.le_right y), by simp, by simp⟩
  · cases h; exact ⟨.refl _, .refl _, .rfl, .rfl⟩
  · cases h; exact ⟨.refl _, .refl _, .rfl, .rfl⟩
  · cases h

theorem add_sound {x : Res × S} : ∀ {l : Outs} {z}, z = x ∨ z ∈ l → ∃ y ∈ add x l, z.1.Le Γ y.1 ∧ Le Γ z.2 y.2 ∧ again y = again z
  | [], z, h => ⟨z, by simpa [add] using h, .refl _, .refl _, rfl⟩
  | y :: l, z, h => by
    have next : ∃ w ∈ y :: add x l, z.1.Le Γ w.1 ∧ Le Γ z.2 w.2 ∧ again w = again z := by
      rcases h with h | h
      · exact let ⟨w, a, b⟩ := add_sound (l := l) (.inl h); ⟨w, List.mem_cons_of_mem _ a, b⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨z, List.mem_cons_self .., .refl _, .refl _, rfl⟩
      · exact let ⟨w, a, b⟩ := add_sound (l := l) (.inr h); ⟨w, List.mem_cons_of_mem _ a, b⟩
    unfold add
    split
    · rename_i r e
      cases c : all2 V.near x.2.vars y.2.vars && decide (x.2.facts = y.2.facts) && x.2.alike y.2
      · exact next
      have a := (Bool.and_eq_true_iff.1 c).2
      obtain ⟨p, q, u, v⟩ := Res.join_le (Γ := Γ) e
      simp only [Bool.cond_true]
      rcases h with rfl | h
      · exact ⟨_, List.mem_cons_self .., p, join_left a, by simp [again, u]⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self .., q, join_right a, by simp [again, v]⟩
      · exact ⟨z, List.mem_cons_of_mem _ h, .refl _, .refl _, rfl⟩
    · exact next

theorem merge_sound {l : Outs} {x} (h : x ∈ l) : ∃ y ∈ merge l, x.1.Le Γ y.1 ∧ Le Γ x.2 y.2 ∧ again y = again x := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact add_sound (.inl rfl)
    · obtain ⟨y, p, q, r, e⟩ := ih h
      obtain ⟨w, p', q', r', e'⟩ := add_sound (Γ := Γ) (x := a) (.inr p)
      exact ⟨w, p', q.trans q', r.trans r', e'.trans e⟩

end PQ.Left
