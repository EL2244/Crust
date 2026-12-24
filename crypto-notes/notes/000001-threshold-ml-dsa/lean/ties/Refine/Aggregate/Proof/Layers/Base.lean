import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Proof.Keccak.Steps
import Aggregate.Outer.Statement.Words
import Rust.AggregateVerify.Types.OuterKeccakLayers
import Rust.AggregateVerify.Types.Subfield
open Aggregate.Iop Aggregate.Iop.Keccak Aggregate.Reader aggregate_verify.outer.keccak_layers aggregate_verify.subfield

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow

structure FeOk {F E : Type} [Field E] (I : Fe F) (φ : F → E) : Prop where
  zero : I.ZERO ⦃ z => φ z = 0 ⦄
  one : I.ONE ⦃ z => φ z = 1 ⦄
  add : ∀ a b, I.coreopsarithAddInst.add a b ⦃ c => φ c = φ a + φ b ⦄
  addAssign : ∀ a b, I.coreopsarithAddAssignInst.add_assign a b ⦃ c => φ c = φ a + φ b ⦄
  mul : ∀ a b, I.coreopsarithMulInst.mul a b ⦃ c => φ c = φ a * φ b ⦄
  eq : ∀ a b, I.corecmpPartialEqInst.eq a b ⦃ r => (r = true ↔ φ a = φ b) ⦄
  ne : ∀ a b, I.corecmpPartialEqInst.ne a b ⦃ r => (r = true ↔ φ a ≠ φ b) ⦄
  clone : ∀ a, I.coremarkerCopyInst.cloneInst.clone a = ok a

section Steps
variable {F E : Type} [Field E] {I : Fe F} {φ : F → E}

@[step] theorem zero_spec (h : FeOk I φ) : I.ZERO ⦃ z => φ z = 0 ⦄ := h.zero
@[step] theorem one_spec (h : FeOk I φ) : I.ONE ⦃ z => φ z = 1 ⦄ := h.one
@[step] theorem add_spec (h : FeOk I φ) (a b : F) :
    I.coreopsarithAddInst.add a b ⦃ c => φ c = φ a + φ b ⦄ := h.add a b
@[step] theorem addAssign_spec (h : FeOk I φ) (a b : F) :
    I.coreopsarithAddAssignInst.add_assign a b ⦃ c => φ c = φ a + φ b ⦄ := h.addAssign a b
@[step] theorem mul_spec (h : FeOk I φ) (a b : F) :
    I.coreopsarithMulInst.mul a b ⦃ c => φ c = φ a * φ b ⦄ := h.mul a b
@[step] theorem eq_spec (h : FeOk I φ) (a b : F) :
    I.corecmpPartialEqInst.eq a b ⦃ r => (r = true ↔ φ a = φ b) ⦄ := h.eq a b
@[step] theorem ne_spec (h : FeOk I φ) (a b : F) :
    I.corecmpPartialEqInst.ne a b ⦃ r => (r = true ↔ φ a ≠ φ b) ⦄ := h.ne a b
end Steps

section Tables
variable {F E : Type} [Zero E] (φ : F → E)

def tab (l : List F) : ℕ → E := pt (l.map φ)

theorem tab_getElem (l : List F) (i : ℕ) (h : i < l.length) : φ l[i] = tab φ l i := by
  simp [tab, pt, h]
theorem tab_past (l : List F) (i : ℕ) (h : l.length ≤ i) : tab φ l i = 0 := by
  simp [tab, pt, h]
theorem tab_set (l : List F) (i : ℕ) (x : F) (h : i < l.length) :
    tab φ (l.set i x) = Function.update (tab φ l) i (φ x) := by
  funext j
  by_cases e : j = i
  · subst e; simp [tab, pt, h]
  · simp [tab, pt, Function.update_of_ne e, List.getElem?_set_ne (Ne.symm e)]
theorem tab_concat (l : List F) (x : F) : tab φ (l ++ [x]) = Function.update (tab φ l) l.length (φ x) := by
  funext j
  rcases lt_trichotomy j l.length with h | h | h
  · simp [tab, pt, Function.update_of_ne h.ne, List.getElem?_append_left, h]
  · subst h; simp [tab, pt]
  · rw [Function.update_of_ne h.ne', tab_past φ l j h.le, tab_past φ _ j (by simp; omega)]
theorem tab_replicate (n : ℕ) (z : F) (i : ℕ) : tab φ (List.replicate n z) i = if i < n then φ z else 0 := by
  split <;> simp_all [tab, pt]
theorem tab_replicate_zero (n : ℕ) (z : F) (h : φ z = 0) : tab φ (List.replicate n z) = fun _ => 0 := by
  funext i; simp [tab_replicate, h]
theorem tab_drop (l : List F) (n i : ℕ) : tab φ (l.drop n) i = tab φ l (n + i) := by
  simp [tab, pt]
theorem tab_take (l : List F) (n i : ℕ) (h : i < n) : tab φ (l.take n) i = tab φ l i := by
  simp [tab, pt, List.getElem?_take, h]
theorem tab_slice (l : List F) (a b i : ℕ) (h : a + i < b) : tab φ (l.slice a b) i = tab φ l (a + i) := by
  rw [List.slice, tab_take φ _ _ _ (by omega), tab_drop]
theorem map_eq_range (l : List F) : l.map φ = (List.range l.length).map (tab φ l) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [tab_getElem φ l i (by simpa using h1)]

def fac (j : ℕ) (w : List (Array F 2#usize)) : ℕ → E := tab (fun a => tab φ a.val j) w
end Tables

structure LayoutOk (lay : aggregate_verify.base.Layout) (ly : Layout) : Prop where
  mu : lay.mu.val = ly.mu
  lu : lay.lu.val = ly.lu
  nn : lay.nn.val = ly.nn
  nb : lay.nb.val = ly.nb
  na : lay.na.val = ly.na
  fits : Fits ly

structure SizesOk (sz : Sizes) (ly : Layout) : Prop where
  lu : sz.lu.val = ly.lu
  lf : sz.lf.val = ly.lf
  v : sz.v.val = ly.fv
  lb : sz.lb.val = ly.mu - 6 - ly.lu
  nn : sz.nn.val = ly.nn
  nb : sz.nb.val = ly.nb
  na : sz.na.val = ly.na
  fits : Fits ly

theorem fits_lf {ly : Layout} (h : Fits ly) : ly.lf ≤ ly.mu - 6 - ly.lu :=
  Nat.clog_le_of_le_pow h.2.2.2.2.2
theorem fits_banks (ly : Layout) : ly.nb + ly.na ≤ 2 ^ ly.lf := Nat.le_pow_clog (by norm_num) _
theorem fits_small {ly : Layout} (h : Fits ly) :
    4 ≤ ly.lu ∧ ly.lu + 6 + ly.lf ≤ ly.mu ∧ ly.mu ≤ 29 ∧ ly.lf ≤ 19 ∧ ly.fv = ly.lu + 1 + ly.lf ∧ ly.fv ≤ 24 ∧
      ly.nn ≤ ly.nb ∧ ly.nb + ly.na ≤ 524288 := by
  have h1 := fits_lf h
  obtain ⟨a, -, b, c, d, -⟩ := h
  have h2 : ly.lf ≤ 19 := by omega
  have h3 := (fits_banks ly).trans (Nat.pow_le_pow_right (by norm_num) h2)
  refine ⟨a, by omega, b, h2, rfl, by unfold Layout.fv; omega, d, h3⟩

def car {F E : Type} (φ : F → E) (c : aggregate_verify.outer.keccak_layers.Carried F) : Keccak.Carried E × ℕ :=
  ((c.kind.val, match c.src with | .Col x => .inl x.val | .Const w => .inr w.val, φ c.cc), c.origin.val)
def cars {F E : Type} (φ : F → E) (l : List (aggregate_verify.outer.keccak_layers.Carried F)) : List (Keccak.Carried E × ℕ) := l.map (car φ)
def words {F E : Type} (φ : F → E) (l : List (aggregate_verify.outer.keccak_layers.Carried F)) : List (Keccak.Carried E) := (cars φ l).map Prod.fst

theorem lt_numBits {k : ℕ} (h : k < 32) : k < System.Platform.numBits := by
  rcases System.Platform.numBits_eq with e | e <;> omega

theorem range_loop {σ β : Type}
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : Usize) (Inv : ℕ → σ → Prop) (post : β → Prop)
    (last : ∀ it it' st, Inv n.val st → core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it') →
      body (it, st) ⦃ r => ∃ y, r = done y ∧ post y ⦄)
    (turn : ∀ (k : Usize) it it' st, k.val < n.val → Inv k.val st →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some k, it') →
      body (it, st) ⦃ r => (∃ st', r = cont (it', st') ∧ Inv (k.val + 1) st') ∨ ∃ y, r = done y ∧ post y ⦄)
    (a : Usize) (st : σ) (ha : a.val ≤ n.val) (hI : Inv a.val st) : loop body (⟨a, n⟩, st) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n.val - x.1.start.val)
    (fun x => x.1.end = n ∧ x.1.start.val ≤ n.val ∧ Inv x.1.start.val x.2) post body _ ?_ ⟨rfl, ha, hI⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hlt : it.start.val < it.end.val
  · obtain ⟨⟨o, it'⟩, e1, e2, e3, e4⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
    subst e2
    rw [h1] at hlt
    refine spec_mono (turn it.start it it' s hlt h3 e1) ?_
    rintro r (⟨s', rfl, h4⟩ | ⟨y, rfl, hy⟩)
    · exact ⟨⟨by rw [e4, h1], by dsimp only; omega, by dsimp only; rw [e3]; exact h4⟩, by dsimp only; omega⟩
    · exact hy
  · obtain ⟨⟨o, it'⟩, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    have e3 : o = none := by simp at e2; first | exact e2 | exact e2.1
    subst e3
    refine spec_mono (last it it' s (by rw [h1] at hlt; rwa [show n.val = it.start.val by omega]) e1) ?_
    rintro r ⟨y, rfl, h4⟩
    exact h4

theorem range_loop_u8 {σ β : Type}
    (body : core.ops.range.Range U8 × σ → Result (ControlFlow (core.ops.range.Range U8 × σ) β))
    (n : U8) (Inv : ℕ → σ → Prop) (post : β → Prop)
    (last : ∀ it it' st, Inv n.val st → core.iter.range.IteratorRange.next core.iter.range.StepU8 it = ok (none, it') →
      body (it, st) ⦃ r => ∃ y, r = done y ∧ post y ⦄)
    (turn : ∀ (k : U8) it it' st, k.val < n.val → Inv k.val st →
      core.iter.range.IteratorRange.next core.iter.range.StepU8 it = ok (some k, it') →
      body (it, st) ⦃ r => (∃ st', r = cont (it', st') ∧ Inv (k.val + 1) st') ∨ ∃ y, r = done y ∧ post y ⦄)
    (a : U8) (st : σ) (ha : a.val ≤ n.val) (hI : Inv a.val st) : loop body (⟨a, n⟩, st) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n.val - x.1.start.val)
    (fun x => x.1.end = n ∧ x.1.start.val ≤ n.val ∧ Inv x.1.start.val x.2) post body _ ?_ ⟨rfl, ha, hI⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hlt : it.start.val < it.end.val
  · obtain ⟨⟨o, it'⟩, e1, e2, e3, e4⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U8_some_spec it hlt)
    subst e2
    rw [h1] at hlt
    refine spec_mono (turn it.start it it' s hlt h3 e1) ?_
    rintro r (⟨s', rfl, h4⟩ | ⟨y, rfl, hy⟩)
    · exact ⟨⟨by rw [e4, h1], by dsimp only; omega, by dsimp only; rw [e3]; exact h4⟩, by dsimp only; omega⟩
    · exact hy
  · obtain ⟨⟨o, it'⟩, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U8_none_spec it (by omega))
    have e3 : o = none := by simp at e2; first | exact e2 | exact e2.1
    subst e3
    refine spec_mono (last it it' s (by rw [h1] at hlt; rwa [show n.val = it.start.val by omega]) e1) ?_
    rintro r ⟨y, rfl, h4⟩
    exact h4

end Refine.Aggregate.Layers
