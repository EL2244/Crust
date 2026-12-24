import Refine.Ogive.Proof.Circuit.Base
/-! # Steps of the program: what each keeps -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed

namespace Make
variable {α β : Type}
theorem bind_eq {m : Make α} {f : α → Make β} {c c' : Program} {a : α} (e : m c = (a, c')) : (m >>= f) c = f a c' := by
  show StateT.bind m f c = _
  unfold StateT.bind; rw [e]; rfl
theorem pure_eq (a : α) (c : Program) : (pure a : Make α) c = (a, c) := rfl
theorem modify_eq (f : Program → Program) (c : Program) : (modify f : Make PUnit) c = (⟨⟩, f c) := rfl
theorem fold_succ {f : α → ℕ → Make α} {init t t' : α} {c₀ c c' : Program} {a k : ℕ} (h : a ≤ k)
    (e : (List.range' a (k - a)).foldlM f init c₀ = (t, c)) (e' : f t k c = (t', c')) :
    (List.range' a (k + 1 - a)).foldlM f init c₀ = (t', c') := by
  rw [show k + 1 - a = k - a + 1 by omega, List.range'_concat, List.foldlM_append, bind_eq e, show a + 1 * (k - a) = k by omega]
  simp only [List.foldlM_cons, List.foldlM_nil]
  rw [bind_eq e']; rfl
end Make

/-- A loop of the code beside a fold of the program's steps. -/
theorem Circ.make_loop {σ τ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (f : τ → ℕ → Make τ) (init : τ) (c₀ : Program)
    (I : ℕ → σ → τ → Program → Prop) (post : β → Prop) (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s init c₀)
    (hs : ∀ (i : Usize) it it' s t c, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → I i.val s t c →
      body (it, s) ⦃ r => ∃ s' t' c', r = cont (it', s') ∧ f t i.val c = (t', c') ∧ I (i.val + 1) s' t' c' ⦄)
    (hd : ∀ it it' s t c, nextOf it = ok (none, it') → (List.range' a.val (b.val - a.val)).foldlM f init c₀ = (t, c) → I b.val s t c →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k s => a.val ≤ k ∧ ∃ t c, (List.range' a.val (k - a.val)).foldlM f init c₀ = (t, c) ∧ I k s t c) post a b s hab
    ⟨le_rfl, init, c₀, by rw [Nat.sub_self]; rfl, h0⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h, t, c, e1, h1⟩
    refine spec_mono (hs i it it' s t c h hi e h1) ?_
    rintro _ ⟨s', t', c', rfl, e2, h2⟩
    exact ⟨s', rfl, by omega, t', c', Make.fold_succ h e1 e2, h2⟩
  · rintro it it' s e ⟨-, t, c, e1, h1⟩
    exact hd it it' s t c e e1 h1

namespace Program
/-- What each step keeps. -/
structure Formed (c : Program) : Prop where
  layer : c.layer.length = c.ops.length
  low : ∀ l ∈ c.layer, l ≤ c.gates.length
  counts : c.rands ≤ c.ops.length ∧ c.gates.length ≤ c.ops.length
  reads : ∀ i < c.ops.length, c.Reads i c.ops[i]!
  gates : c.gates.Nodup ∧ ∀ g ∈ c.gates, g < c.ops.length ∧ c.ops[g]!.isDot
  ends : ∀ x ∈ c.masks ++ c.verdicts, x < c.ops.length
/-- c' adds at most K steps to c. -/
structure Grows (c c' : Program) (K : ℕ) : Prop where
  layer : c.layer <+: c'.layer
  size : c.ops.length ≤ c'.ops.length ∧ c'.ops.length ≤ c.ops.length + K
  masks : c'.masks = c.masks
  verdicts : c'.verdicts = c.verdicts
theorem Grows.refl (c : Program) : c.Grows c 0 := ⟨List.prefix_rfl, ⟨le_rfl, le_rfl⟩, rfl, rfl⟩
theorem Grows.trans {a b c : Program} {K L : ℕ} (h : a.Grows b K) (k : b.Grows c L) : a.Grows c (K + L) :=
  ⟨h.layer.trans k.layer, by have := h.size; have := k.size; omega, k.masks.trans h.masks, k.verdicts.trans h.verdicts⟩
theorem Grows.mono {a b : Program} {K L : ℕ} (h : a.Grows b K) (k : K ≤ L) : a.Grows b L :=
  ⟨h.layer, by have := h.size; omega, h.masks, h.verdicts⟩
theorem foldl_max_le (l : List ℕ) (a b : ℕ) : l.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ l, x ≤ b := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih, and_assoc]
theorem le_foldl_max (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := (foldl_max_le l a _).1 le_rfl
theorem Grows.layers {a b : Program} {K : ℕ} (h : a.Grows b K) : a.layers ≤ b.layers :=
  (foldl_max_le _ _ _).2 ⟨Nat.zero_le _, fun x hx => (le_foldl_max b.layer 0).2 x (h.layer.subset hx)⟩
theorem Grows.at {a b : Program} {K i : ℕ} (h : a.Grows b K) (hi : i < a.layer.length) : b.layer[i]! = a.layer[i]! := by
  obtain ⟨r, e⟩ := h.layer
  rw [← e, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]
/-- The wires of a list exist. -/
def Has (c : Program) (l : List ℕ) : Prop := ∀ y ∈ l, y < c.ops.length
theorem Has.grow {a b : Program} {K : ℕ} {l : List ℕ} (h : a.Has l) (k : a.Grows b K) : b.Has l :=
  fun y hy => (h y hy).trans_le k.size.1
theorem Has.get {c : Program} {l : List ℕ} (h : c.Has l) {i : ℕ} (hi : i < l.length) : l[i]! < c.ops.length :=
  h _ (by rw [getElem!_pos l i hi]; exact List.getElem_mem hi)
theorem Has.snoc {c : Program} {l : List ℕ} (h : c.Has l) {y : ℕ} (hy : y < c.ops.length) : c.Has (l ++ [y]) := by
  intro z hz; rcases List.mem_append.1 hz with k | k
  · exact h z k
  · rw [List.mem_singleton.1 k]; exact hy
theorem has_nil (c : Program) : c.Has [] := fun _ h => nomatch h

theorem snoc_left {α : Type} [Inhabited α] (l : List α) (a : α) {i : ℕ} (h : i < l.length) : (l ++ [a])[i]! = l[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
theorem snoc_last {α : Type} [Inhabited α] (l : List α) (a : α) : (l ++ [a])[l.length]! = a := by simp
/-- One more step, with r random wires and the gates g after it. -/
theorem Formed.push {c : Program} (h : c.Formed) (op : Op) (l r : ℕ) (g : List ℕ) (hr : c.rands ≤ r ∧ r ≤ c.rands + 1)
    (hg : g = c.gates ∧ l ≤ c.gates.length ∨ g = c.gates ++ [c.ops.length] ∧ op.isDot ∧ l ≤ c.gates.length + 1)
    (ho : Reads { c with ops := c.ops ++ [op], layer := c.layer ++ [l], rands := r, gates := g } c.ops.length op) :
    Formed { c with ops := c.ops ++ [op], layer := c.layer ++ [l], rands := r, gates := g } := by
  have hl := h.layer; have hc := h.counts
  have sub : ∀ x ∈ c.gates, x ∈ g := by rcases hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp +contextual
  have len : c.gates.length ≤ g.length ∧ g.length ≤ c.gates.length + 1 ∧ l ≤ g.length := by
    rcases hg with ⟨rfl, k⟩ | ⟨rfl, -, k⟩ <;> simp <;> omega
  refine ⟨by simp [hl], ?_, by simp only [List.length_append, List.length_singleton] at hc ⊢; omega, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with k | k
    · exact (h.low x k).trans len.1
    · rw [List.mem_singleton.1 k]; exact len.2.2
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | rfl
    · have e (y : ℕ) (hy : y ≤ i) : (c.layer ++ [l])[y]! = c.layer[y]! := snoc_left _ _ (by rw [hl]; exact hy.trans_lt k)
      have := h.reads i k
      show Reads _ i (c.ops ++ [op])[i]!
      rw [snoc_left _ _ k]
      revert this
      cases c.ops[i]! with
      | rand f => exact fun ⟨a, b⟩ => ⟨a.trans_le hr.1, (e i le_rfl).trans b⟩
      | one => exact fun b => (e i le_rfl).trans b
      | «only» x _ => exact fun ⟨a, b⟩ => ⟨a, by show (c.layer ++ [l])[x]! ≤ (c.layer ++ [l])[i]!; rwa [e i le_rfl, e x a.le]⟩
      | sum x => exact fun a y hy => ⟨(a y hy).1, by
          show (c.layer ++ [l])[y]! ≤ (c.layer ++ [l])[i]!; rw [e i le_rfl, e y (a y hy).1.le]; exact (a y hy).2⟩
      | dot x => exact fun ⟨a, b, d⟩ => ⟨a, sub _ b, fun y hy => by
          obtain ⟨d1, d2, d3, d4⟩ := d y hy
          refine ⟨d1, d2, ?_, ?_⟩
          · show (c.layer ++ [l])[y.1]! < (c.layer ++ [l])[i]!; rwa [e i le_rfl, e _ d1.le]
          · show (c.layer ++ [l])[y.2]! < (c.layer ++ [l])[i]!; rwa [e i le_rfl, e _ d2.le]⟩
    · show Reads _ c.ops.length (c.ops ++ [op])[c.ops.length]!
      rw [snoc_last]; exact ho
  · rcases hg with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h.gates.1
    · exact List.nodup_append.2 ⟨h.gates.1, List.nodup_singleton _, fun a ha b hb => by
        rw [List.mem_singleton.1 hb]; exact (h.gates.2 a ha).1.ne⟩
  · have old : ∀ x ∈ c.gates, x < (c.ops ++ [op]).length ∧ (c.ops ++ [op])[x]!.isDot := fun x hx => by
      have := h.gates.2 x hx
      rw [snoc_left _ _ this.1]; exact ⟨by simp only [List.length_append]; exact this.1.trans_le (Nat.le_add_right ..), this.2⟩
    rcases hg with ⟨rfl, -⟩ | ⟨rfl, k, -⟩
    · exact old
    · intro x hx
      rcases List.mem_append.1 hx with j | j
      · exact old x j
      · rw [List.mem_singleton.1 j]
        exact ⟨by simp, by show (c.ops ++ [op])[c.ops.length]!.isDot = true; rw [snoc_last]; exact k⟩
  · intro x hx
    have := h.ends x hx
    simp only [List.length_append] at this ⊢; omega
theorem grows_push (c : Program) (op : Op) (l r : ℕ) (g : List ℕ) :
    c.Grows { c with ops := c.ops ++ [op], layer := c.layer ++ [l], rands := r, gates := g } 1 :=
  ⟨List.prefix_append .., by simp, rfl, rfl⟩
end Program

namespace Circ
/-- The code's program under construction. -/
def IsBuilt (x : circuit.Program) (c : Program) : Prop := IsProgram x c ∧ c.Formed
/-- The call ran the steps m on c, which added at most K steps and gave a value that meets P. -/
def Ran {α β : Type} (m : Make β) (c : Program) (K : ℕ) (P : α → β → Program → Prop) (r : α × circuit.Program) : Prop :=
  ∃ b c', m c = (b, c') ∧ IsBuilt r.2 c' ∧ c.Grows c' K ∧ P r.1 b c'
/-- One wire, and a list of n wires. -/
def IsWire (r : Usize) (b : ℕ) (c : Program) : Prop := r.val = b ∧ b < c.ops.length
def AreWires (n : ℕ) (r : alloc.vec.Vec Usize) (b : List ℕ) (c : Program) : Prop := nats r.val = b ∧ b.length = n ∧ c.Has b

/-! ## Reads and writes of lists of words -/
theorem nats_get {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) : (nats l)[i]! = (l[i]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | some => rfl
  | none => cases ty <;> rfl
theorem vec_read {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ r => r = v.val[i.val]! ⦄ := by
  step as ⟨r, e⟩
  rw [e, getElem!_pos v.val i.val h]
theorem slice_read {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i ⦃ r => r = v.val[i.val]! ⦄ := by
  step as ⟨r, e⟩
  rw [e, getElem!_pos v.val i.val h]
theorem array_read {T : Type} [Inhabited T] {N : Usize} (v : Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize v i ⦃ r => r = v.val[i.val]! ⦄ := by
  have := v.property
  step as ⟨r, e⟩
  rw [e, getElem!_pos v.val i.val (by omega)]
theorem word_read {ty : UScalarTy} (v : alloc.vec.Vec (UScalar ty)) {l : List ℕ} (hl : nats v.val = l) (i : Usize) {k : ℕ} (e : i.val = k)
    (h : k < l.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (UScalar ty)) v i ⦃ r => r.val = l[k]! ⦄ := by
  subst hl e
  exact spec_mono (vec_read v i (by simpa using h)) fun r e => by rw [e, nats_get]
theorem word_slice {ty : UScalarTy} (v : Slice (UScalar ty)) {l : List ℕ} (hl : nats v.val = l) (i : Usize) {k : ℕ} (e : i.val = k)
    (h : k < l.length) : Slice.index_usize v i ⦃ r => r.val = l[k]! ⦄ := by
  subst hl e
  exact spec_mono (slice_read v i (by simpa using h)) fun r e => by rw [e, nats_get]
theorem push_at {T : Type} (v : alloc.vec.Vec T) (a : T) (h : v.val.length < 2 ^ 31) :
    alloc.vec.Vec.push v a ⦃ r => r.val = v.val ++ [a] ⦄ := by
  have := usize_big
  step as ⟨r, e⟩
  exact e
theorem word_push {ty : UScalarTy} (v : alloc.vec.Vec (UScalar ty)) {l : List ℕ} (hl : nats v.val = l) (a : UScalar ty) {k : ℕ}
    (e : a.val = k) (h : l.length < 2 ^ 31) : alloc.vec.Vec.push v a ⦃ r => nats r.val = l ++ [k] ⦄ := by
  subst hl e
  exact spec_mono (push_at v a (by simpa using h)) fun r e => by rw [e]; simp [nats]
end Circ
end Refine.Ogive
