import Refine.SeedEngine.Statement.Arith
import Refine.Mldsa.Proof.Scalar
import Rust.Std.Spec
/-! # Reads, writes and products as the loops of roots.rs use them -/
noncomputable section
namespace Refine.SeedEngine.Proof.Roots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine

theorem vget {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e, getElem!_pos]
theorem sget {α : Type} [Inhabited α] (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  rw [e, getElem!_pos]
theorem vmut {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]!, v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  rw [alloc.vec.Vec.index_mut_slice_index, e, getElem!_pos]
theorem vget' {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i = ok v.val[i.val]! := by rw [← alloc.vec.Vec.index_slice_index, vget v i h]
theorem vmut' {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i = ok (v.val[i.val]!, v.set i) := by rw [← alloc.vec.Vec.index_mut_slice_index, vmut v i h]
theorem set_same {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) (x : α) : (l.set i x)[i]! = x := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
theorem set_other {α : Type} [Inhabited α] (l : List α) {i j : ℕ} (h : i ≠ j) (x : α) : (l.set i x)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]
theorem push_last {α : Type} [Inhabited α] (l : List α) (x : α) : (l ++ [x])[l.length]! = x := by
  simp
theorem push_before {α : Type} [Inhabited α] {l : List α} {j : ℕ} (h : j < l.length) (x : α) : (l ++ [x])[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
theorem nats_get {ty} {l : List (UScalar ty)} {i : ℕ} (h : i < l.length) : (nats l)[i]! = (l[i]!).val := by
  rw [getElem!_pos _ _ (by simpa using h), getElem!_pos l i h]; simp [nats]
theorem mem_nats {ty} (l : List (UScalar ty)) (p : ℕ → Prop) : (∃ y ∈ nats l, p y) ↔ ∃ j < l.length, p (l[j]!).val := by
  constructor
  · rintro ⟨_, hy, h⟩
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy'
    exact ⟨j, hj, by rwa [getElem!_pos l j hj]⟩
  · rintro ⟨j, hj, h⟩
    rw [getElem!_pos l j hj] at h
    exact ⟨_, List.mem_map_of_mem (List.getElem_mem hj), h⟩
theorem upto_succ (p : ℕ → Prop) (k : ℕ) : (∃ j < k + 1, p j) ↔ (∃ j < k, p j) ∨ p k := by
  constructor
  · rintro ⟨j, hj, l⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    exacts [.inl ⟨j, c, l⟩, .inr l]
  · rintro (⟨j, hj, l⟩ | l)
    exacts [⟨j, by omega, l⟩, ⟨_, Nat.lt_succ_self _, l⟩]
theorem bne_val {ty} (x y : UScalar ty) : (x != y) = true ↔ ¬ x.val = y.val := nums.2.2.2.2.2.1 x y
theorem eq_val {ty} (x y : UScalar ty) : x = y ↔ x.val = y.val := nums.2.2.2.2.1 x y

theorem isQ_val {r : U32} {y : Fq} (h : IsQ r y) : r.val = y.val := by
  rw [← h.2, res, ZMod.val_natCast, Nat.mod_eq_of_lt h.1]
theorem isQ_self {r : U32} (h : r.val < q) : IsQ r (res r) := ⟨h, rfl⟩
theorem red_get {l : List U32} (h : Red l) {i : ℕ} (hi : i < l.length) : IsQ l[i]! (res l[i]!) :=
  isQ_self (h _ (by rw [getElem!_pos l i hi]; exact List.getElem_mem hi))
theorem res_zero {r : U32} (h : r.val < q) : res r = 0 ↔ r.val = 0 := by
  rw [isQ_val (isQ_self h), ZMod.val_eq_zero]
theorem mulq {x y} {a b : U32} (ha : IsQ a x) (hb : IsQ b y) : mldsa.ring.mul a b ⦃ r => IsQ r (x * y) ⦄ :=
  spec_mono (Refine.Mldsa.mul_spec a b ha.1 hb.1) fun _ h => ⟨h.1, by rw [← ha.2, ← hb.2]; exact h.2⟩
theorem addq {x y} {a b : U32} (ha : IsQ a x) (hb : IsQ b y) : mldsa.ring.add a b ⦃ r => IsQ r (x + y) ⦄ :=
  spec_mono (Refine.Mldsa.add_spec a b ha.1 hb.1) fun _ h => ⟨h.1, by rw [← ha.2, ← hb.2]; exact h.2⟩
theorem subq {x y} {a b : U32} (ha : IsQ a x) (hb : IsQ b y) : mldsa.ring.sub a b ⦃ r => IsQ r (x - y) ⦄ :=
  spec_mono (Refine.Mldsa.sub_spec a b ha.1 hb.1) fun _ h => ⟨h.1, by rw [← ha.2, ← hb.2]; exact h.2⟩
theorem Q_val : mldsa.ring.Q.val = 8380417 := Refine.Mldsa.Q_val

/-- A loop that ends since a number d, which the state need not hold, falls at each turn. -/
theorem probe_loop {α β : Type} (body : α → Result (ControlFlow α β)) (P : ℕ → α → Prop) (post : β → Prop)
    (hs : ∀ d x, P d x → body x ⦃ r => (∃ x' d', r = cont x' ∧ d' < d ∧ P d' x') ∨ ∃ y, r = done y ∧ post y ⦄)
    (d : ℕ) (x : α) (h : P d x) : loop body x ⦃ post ⦄ := by
  induction d using Nat.strong_induction_on generalizing x with
  | _ d ih =>
    rw [loop]
    refine spec_bind (hs d x h) ?_
    rintro _ (⟨x', d', rfl, l, h'⟩ | ⟨y, rfl, hy⟩)
    · exact ih d' l x' h'
    · simpa using hy

/-- A loop that writes place i of a vector at turn i, over all places. -/
theorem rewrite_loop {T : Type} [Inhabited T] (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (b : Usize) (s : alloc.vec.Vec T) (hb : s.val.length = b.val)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') → x.val.length = b.val →
      x.val[i.val]! = s.val[i.val]! → body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val.length = b.val ∧ ∀ j < b.val, P j r.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = b.val ∧ (∀ j < k, P j x.val[j]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!) _ _ b s
    (by simp) ⟨hb, fun j h => by simp at h, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x hi e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simpa using h0, fun j hj => ?_, fun j hj => ?_⟩
    · rw [alloc.vec.Vec.set_val_eq]
      by_cases c : i.val = j
      · subst c; rwa [set_same (by omega)]
      · rw [set_other _ c]; exact h1 j (by omega)
    · rw [alloc.vec.Vec.set_val_eq, set_other _ (by omega)]; exact h2 j (by omega)
  · rintro it it' x e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0, h1⟩

end Refine.SeedEngine.Proof.Roots
