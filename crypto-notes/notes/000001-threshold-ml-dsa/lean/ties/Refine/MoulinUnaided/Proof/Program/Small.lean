import Refine.MoulinUnaided.Proof.Program.Sites
import MoulinUnaided.Proof.Placing.Rule
/-! # Steps on small numbers, and lists of words read at an index -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Pl
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Proof.Placing
open _root_.MoulinUnaided.Box (Trit Tn)

theorem fits {n : ℕ} (h : n < 2 ^ 31) : n < Usize.max := by have := usize_big; omega
theorem add_is {x y : Usize} {n : ℕ} (h : x.val + y.val = n) (hn : n < 2 ^ 31) : x + y ⦃ z => z.val = n ⦄ :=
  spec_mono (Usize.add_spec (h ▸ (fits hn).le)) fun _ e => e.trans h
theorem mul_is {x y : Usize} {n : ℕ} (h : x.val * y.val = n) (hn : n < 2 ^ 31) : x * y ⦃ z => z.val = n ⦄ :=
  spec_mono (Usize.mul_spec (h ▸ (fits hn).le)) fun _ e => e.trans h
theorem sub_is {x y : Usize} {n : ℕ} (h : x.val = y.val + n) : x - y ⦃ z => z.val = n ⦄ :=
  spec_mono (Usize.sub_spec (by omega)) fun _ e => by omega
theorem div_is {x y : Usize} {d : ℕ} (h : y.val = d) (hd : 0 < d) : x / y ⦃ z => z.val = x.val / d ⦄ :=
  spec_mono (Usize.div_spec x (by omega)) fun _ e => h ▸ e
theorem rem_is {x y : Usize} {d : ℕ} (h : y.val = d) (hd : 0 < d) : x % y ⦃ z => z.val = x.val % d ⦄ :=
  spec_mono (Usize.rem_spec x (by omega)) fun _ e => h ▸ e
theorem ceil_is {x y : Usize} {d : ℕ} (h : y.val = d) (hd : 0 < d) :
    core.num.Usize.div_ceil x y ⦃ z => z.val = (x.val + d - 1) / d ⦄ :=
  spec_mono (core.num.Usize.div_ceil_spec x y (by omega)) fun _ e => h ▸ e
theorem to_u32 {x : Usize} (h : x.val < 2 ^ 31) : lift (UScalar.cast .U32 x) ⦃ y => y.val = x.val ⦄ :=
  UScalar.cast_inBounds_spec _ x (by scalar_tac)
theorem to_usize (x : U32) : lift (UScalar.cast .Usize x) ⦃ y => y.val = x.val ⦄ :=
  UScalar.cast_inBounds_spec _ x (by have := usize_big; scalar_tac)
theorem assert_ok {p : Prop} [Decidable p] (h : p) : massert p ⦃ _ => True ⦄ := by simp [massert, h]
theorem of_eq {α : Type} {x : Result α} {a : α} (h : x = ok a) : x ⦃ r => r = a ⦄ := h ▸ (spec_ok _).2 rfl
theorem ite_spec {α : Type} {c : Prop} [Decidable c] {a b : Result α} {P : α → Prop} (h1 : c → a ⦃ x => P x ⦄) (h2 : ¬ c → b ⦃ x => P x ⦄) :
    (if c then a else b) ⦃ x => P x ⦄ := by split_ifs with h; exacts [h1 h, h2 h]
theorem max32 : core.num.U32.MAX.val = U32.max := by
  rw [show core.num.U32.MAX.val = 4294967295 from rfl, U32.max_eq]
theorem slots_val : layout.SLOTS.val = 16384 := by unfold layout.SLOTS ring.N; rfl
theorem masks_val : mac.MASKS.val = 3 := by unfold mac.MASKS; rfl
theorem push_is {α : Type} (v : alloc.vec.Vec α) (a : α) (h : v.val.length < 2 ^ 31) : v.push a ⦃ w => w.val = v.val ++ [a] ⦄ :=
  alloc.vec.Vec.push_spec v a (fits h)
theorem vec_at {α : Type} [Inhabited α] (v : alloc.vec.Vec α) {i : Usize} (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ a => a = v.val[i.val]! ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec v i h) fun _ e => by rw [e, getElem!_pos]
theorem slice_at {α : Type} [Inhabited α] (v : Slice α) {i : Usize} (h : i.val < v.val.length) :
    Slice.index_usize v i ⦃ a => a = v.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec v i h) fun _ e => by rw [e, getElem!_pos]
theorem array_at {α : Type} [Inhabited α] {N : Usize} (v : Array α N) {i : Usize} (h : i.val < N.val) :
    Array.index_usize v i ⦃ a => a = v.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec v i (by simpa using h)) fun _ e => by rw [e, getElem!_pos]
theorem vec_put {α : Type} (v : alloc.vec.Vec α) {i : Usize} (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ r => ∀ a, (r.2 a).val = v.val.set i.val a ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine spec_mono (alloc.vec.Vec.index_mut_usize_spec v i h) ?_
  rintro ⟨x, y⟩ ⟨-, rfl⟩ a
  simp
theorem clone_vec {ty : UScalarTy} {I : core.clone.Clone (UScalar ty)} (hI : ∀ x, I.clone x = ok x) (v : alloc.vec.Vec (UScalar ty)) :
    alloc.vec.CloneVec.clone I v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := I.clone) (s := v.slice) fun x _ => hI x)
  simp [alloc.vec.CloneVec.clone, e, ← h]

theorem bang_push {α : Type} [Inhabited α] (l : List α) (a : α) (x : ℕ) : (l ++ [a])[x]! = if x = l.length then a else l[x]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem bang_set {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) (a : α) (x : ℕ) :
    (l.set i a)[x]! = if x = i then a else l[x]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h2 <;> first | rfl | omega
section Nats
variable {ty : UScalarTy} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ}
theorem nats_len (h : nats l = (List.range n).map f) : l.length = n := by simpa [nats] using congrArg List.length h
theorem nats_at (h : nats l = (List.range n).map f) {i : ℕ} (hi : i < n) : l[i]!.val = f i := by
  have hl := nats_len h
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem (hl ▸ hi : i < l.length), Option.map_some,
    Option.some.injEq] at this
  rw [getElem!_pos l i (hl ▸ hi), this]
theorem nats_of (hl : l.length = n) (h : ∀ i < n, l[i]!.val = f i) : nats l = (List.range n).map f :=
  List.ext_getElem (by simpa [nats] using hl) fun i h1 _ => by
    have hi : i < l.length := by simpa [nats] using h1
    have := h i (hl ▸ hi)
    rw [getElem!_pos l i hi] at this
    simpa [nats] using this
theorem nats_push (h : nats l = (List.range n).map f) {a : UScalar ty} (ha : a.val = f n) :
    nats (l ++ [a]) = (List.range (n + 1)).map f := by
  rw [List.range_succ, List.map_append, ← h]; simp [nats, ha]
theorem nats_congr {g : ℕ → ℕ} (h : nats l = (List.range n).map f) (e : ∀ i < n, f i = g i) : nats l = (List.range n).map g :=
  h.trans (List.map_congr_left fun i hi => e i (List.mem_range.1 hi))
theorem nats_vec_at {v : alloc.vec.Vec (UScalar ty)} (h : nats v.val = (List.range n).map f) {i : Usize} (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i ⦃ a => a.val = f i.val ⦄ :=
  spec_mono (vec_at v (nats_len h ▸ hi)) fun _ e => e ▸ nats_at h hi
theorem nats_slice_at {v : Slice (UScalar ty)} (h : nats v.val = (List.range n).map f) {i : Usize} (hi : i.val < n) :
    Slice.index_usize v i ⦃ a => a.val = f i.val ⦄ :=
  spec_mono (slice_at v (nats_len h ▸ hi)) fun _ e => e ▸ nats_at h hi
end Nats
/-- Pairs of words as pairs of numbers. -/
abbrev Two (ty : UScalarTy) := Array (UScalar ty) 2#usize
def twos {ty : UScalarTy} (l : List (Two ty)) : List (ℕ × ℕ) := l.map fun a => (a.val[0]!.val, a.val[1]!.val)
theorem twos_push {ty : UScalarTy} (l : List (Two ty)) {x : Two ty} {a b : UScalar ty} (h : x.val = [a, b]) :
    twos (l ++ [x]) = twos l ++ [(a.val, b.val)] := by
  rw [twos, List.map_append, List.map_singleton, h]; rfl
theorem twos_len {ty : UScalarTy} (l : List (Two ty)) : (twos l).length = l.length := by simp [twos]

variable {k : Kind}
theorem c_cases (k : Kind) : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
/-- Bounds on the counts of a valid kind. -/
theorem sizes (hk : k.Valid) : 0 < k.stacks ∧ k.stacks ≤ 8 ∧ k.copies ≤ 40 ∧ k.plainAt ≤ 176 ∧ k.cts ≤ 176 ∧ k.blocks ≤ 8 ∧
    k.rowed ≤ k.gaps + 16384 * k.covers ∧ 2946 / k.c ≤ k.gaps ∧ k.pairs.length ≤ 192 := by
  rcases ten hk with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide +kernel
theorem first_succ (k : Kind) (s : ℕ) : k.first (s + 1) = k.first s + (3 + k.width s) := by
  unfold Kind.first Kind.width
  split_ifs with h
  · rw [min_eq_left (by omega), min_eq_left (by omega), show s + 1 - (k.full + 1) = 0 by omega, show s - (k.full + 1) = 0 by omega]; ring
  · rw [min_eq_right (by omega), min_eq_right (by omega), show s + 1 - (k.full + 1) = s - (k.full + 1) + 1 by omega]; ring
theorem width_le (k : Kind) (s : ℕ) : 0 < k.width s ∧ k.width s ≤ 3 := by
  have := width_cases (k := k) s; have := c_cases k; omega
theorem first_le (hk : k.Valid) {s : ℕ} (hs : s < k.stacks) : k.first s + 3 + k.width s ≤ k.copies := by
  have := (first_facts hk hs (j := 2 + k.width s) (by omega)).1; omega
end Refine.MoulinUnaided.Prog.Pl
