import Refine.Gyre.Statement.Values
import Refine.Mldsa.Proof.Scalar
import Rust.Gyre.Funs.Field
/-! # Words as field elements, and loops that append -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (nth)

/-- The word `x` is the residue of `v`. -/
def Is (x : U32) (v : Fq) : Prop := x.val < q ∧ (x.val : Fq) = v
/-- The first `n` words of `l` are the values of `f`. -/
def Reads (l : List U32) (n : ℕ) (f : ℕ → Fq) : Prop := n ≤ l.length ∧ ∀ i < n, Is l[i]! (f i)
/-- `l` is the `n` values of `f`. -/
def Has (l : List U32) (n : ℕ) (f : ℕ → Fq) : Prop := l.length = n ∧ ∀ i < n, Is l[i]! (f i)
variable {l : List U32} {n m : ℕ} {f g : ℕ → Fq} {x y : U32} {u v : Fq}

theorem Is.val (h : Is x v) : x.val = v.val := by rw [← h.2, ZMod.val_natCast_of_lt h.1]
theorem is_iff : Is x v ↔ x.val = v.val :=
  ⟨Is.val, fun h => ⟨h ▸ ZMod.val_lt v, by rw [h, ZMod.natCast_zmod_val]⟩⟩
theorem Is.of_eq (h : Is x u) (e : u = v) : Is x v := e ▸ h
theorem Is.eq_iff (h : Is x u) (h' : Is y v) : x = y ↔ u = v :=
  ⟨fun e => by rw [← h.2, ← h'.2, e], fun e => UScalar.eq_of_val_eq (by rw [h.val, h'.val, e])⟩
theorem is_lit (x : U32) (k : ℕ) (h : x.val = k) (hk : k < q) : Is x k := ⟨h ▸ hk, by rw [h]⟩
theorem is_zero : Is 0#u32 0 := ⟨by decide, rfl⟩
theorem is_one : Is 1#u32 1 := ⟨by decide, rfl⟩
theorem Has.reads (h : Has l n f) : Reads l n f := ⟨h.1.ge, h.2⟩
theorem Reads.mono (h : Reads l n f) (hm : m ≤ n) : Reads l m f := ⟨hm.trans h.1, fun i hi => h.2 i (by omega)⟩
theorem Reads.congr (h : Reads l n f) (e : ∀ i < n, f i = g i) : Reads l n g := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem Has.congr (h : Has l n f) (e : ∀ i < n, f i = g i) : Has l n g := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem has_nil : Has [] 0 f := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Has.push (h : Has l n f) (hx : Is x (f n)) : Has (l ++ [x]) (n + 1) f := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
  · have := h.2 i c
    rwa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h.1 ▸ c), ← List.getElem!_eq_getElem?_getD]
  · rw [List.getElem!_eq_getElem?_getD, ← h.1, List.getElem?_concat_length]; exact h.1 ▸ hx
theorem holds_iff {w : List Fq} : Holds l w ↔ Has l w.length (w.getD · 0) := by
  unfold Holds Rust.nats
  constructor
  · intro h
    have e : l.length = w.length := by simpa using congrArg List.length h
    refine ⟨e, fun i hi => is_iff.2 ?_⟩
    have := congrArg (·[i]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (e ▸ hi : i < l.length),
      Option.map_some, Option.some.injEq] at this
    show _ = (w.getD i 0).val
    rw [getElem!_pos l i (e ▸ hi), List.getD_eq_getElem _ _ hi, this]
  · rintro ⟨e, h⟩
    refine List.ext_getElem (by simp [e]) fun i h1 h2 => ?_
    have hi : i < w.length := by simpa using h2
    have : _ = (w.getD i 0).val := (h i hi).val
    rw [getElem!_pos l i (e ▸ hi), List.getD_eq_getElem _ _ hi] at this
    simpa using this
theorem holds_range : Holds l ((List.range n).map f) ↔ Has l n f := by
  rw [holds_iff, List.length_map, List.length_range]
  have e (i : ℕ) (hi : i < n) : ((List.range n).map f).getD i 0 = f i := by simp [List.getD_eq_getElem?_getD, hi]
  exact ⟨fun h => h.congr e, fun h => h.congr fun i hi => (e i hi).symm⟩
theorem holds_ofFn {w : Fin n → Fq} : Holds l (List.ofFn w) ↔ Has l n (nth w) := by
  rw [holds_iff, List.length_ofFn]
  have e (i : ℕ) (hi : i < n) : (List.ofFn w).getD i 0 = nth w i := by simp [List.getD_eq_getElem?_getD, hi, nth]
  exact ⟨fun h => h.congr e, fun h => h.congr fun i hi => (e i hi).symm⟩

section Holds
variable {l' : List U32} {w w' : List Fq}
theorem Holds.length (h : Holds l w) : l.length = w.length := (holds_iff.1 h).1
theorem Holds.place (h : Holds l w) {i : ℕ} (hi : i < w.length) : Is l[i]! (w.getD i 0) := (holds_iff.1 h).2 i hi
theorem Holds.bound (h : Holds l w) {x : U32} (hx : x ∈ l) : x.val < q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact getElem!_pos l i hi ▸ (h.place (h.length ▸ hi)).1
theorem Holds.reads (h : Holds l w) : Reads l w.length (w.getD · 0) := (holds_iff.1 h).reads
theorem holds_nil : Holds [] [] := rfl
theorem Holds.append (h : Holds l w) (h' : Holds l' w') : Holds (l ++ l') (w ++ w') := by
  unfold Holds Rust.nats at *; rw [List.map_append, List.map_append, h, h']
theorem Holds.push (h : Holds l w) (hx : Is x v) : Holds (l ++ [x]) (w ++ [v]) :=
  h.append (by unfold Holds Rust.nats; simp [hx.val])
theorem Holds.take (h : Holds l w) (k : ℕ) : Holds (l.take k) (w.take k) := by
  unfold Holds Rust.nats at *; rw [List.map_take, List.map_take, h]
theorem Holds.drop (h : Holds l w) (k : ℕ) : Holds (l.drop k) (w.drop k) := by
  unfold Holds Rust.nats at *; rw [List.map_drop, List.map_drop, h]
theorem Holds.set (h : Holds l w) (i : ℕ) (hx : Is x v) : Holds (l.set i x) (w.set i v) := by
  unfold Holds Rust.nats at *; rw [List.map_set, List.map_set, h, hx.val]
theorem holds_zeros (k : ℕ) : Holds (List.replicate k 0#u32) (List.replicate k 0) := by
  unfold Holds Rust.nats; simp
theorem Holds.unique (h : Holds l w) (h' : Holds l w') : w = w' :=
  List.map_injective_iff.2 (ZMod.val_injective q) (h.symm.trans h')
/-- Words below `q` hold their residues. -/
theorem holds_of_bound (h : ∀ x ∈ l, x.val < q) : Holds l (l.map fun x => (x.val : Fq)) := by
  unfold Holds Rust.nats
  rw [List.map_map]
  exact List.map_congr_left fun x hx => (ZMod.val_natCast_of_lt (h x hx)).symm
theorem Has.append {k : ℕ} (h : Has l n f) (h' : Has l' k fun i => f (n + i)) : Has (l ++ l') (n + k) f := by
  rw [← holds_range] at *
  rw [List.range_add, List.map_append, List.map_map]
  exact h.append h'
theorem Has.set (h : Has l n f) {i : ℕ} (hx : Is x v) : Has (l.set i x) n (Function.update f i v) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  by_cases e : j = i
  · subst e; rw [Function.update_self, getElem!_pos _ j (by simp [h.1, hj]), List.getElem_set_self]; exact hx
  · have := h.2 j hj
    rwa [Function.update_of_ne e, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e),
      ← List.getElem!_eq_getElem?_getD]
theorem Reads.drop (h : Reads l n f) (k : ℕ) : Reads (l.drop k) (n - k) fun i => f (k + i) := by
  refine ⟨by have := h.1; simp; omega, fun i hi => ?_⟩
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
  exact h.2 _ (by omega)
end Holds

theorem add_is (hx : Is x u) (hy : Is y v) : mldsa.ring.add x y ⦃ r => Is r (u + v) ⦄ :=
  spec_mono (Mldsa.add_spec x y hx.1 hy.1) fun _ h => ⟨h.1, by rw [h.2, hx.2, hy.2]⟩
theorem sub_is (hx : Is x u) (hy : Is y v) : mldsa.ring.sub x y ⦃ r => Is r (u - v) ⦄ :=
  spec_mono (Mldsa.sub_spec x y hx.1 hy.1) fun _ h => ⟨h.1, by rw [h.2, hx.2, hy.2]⟩
theorem mul_is (hx : Is x u) (hy : Is y v) : mldsa.ring.mul x y ⦃ r => Is r (u * v) ⦄ :=
  spec_mono (Mldsa.mul_spec x y hx.1 hy.1) fun _ h => ⟨h.1, by rw [h.2, hx.2, hy.2]⟩
theorem read_slice {s : Slice U32} (h : Reads s.val n f) {i : Usize} {k : ℕ} (e : i.val = k) (hi : k < n) :
    Slice.index_usize s i ⦃ x => Is x (f k) ⦄ := by
  subst e
  have hl : i.val < s.val.length := hi.trans_le h.1
  refine spec_mono (Slice.index_usize_spec s i hl) fun x hx => ?_
  have := h.2 _ hi
  rwa [hx, ← getElem!_pos s.val i.val hl]
theorem read_vec {s : alloc.vec.Vec U32} (h : Reads s.val n f) {i : Usize} {k : ℕ} (e : i.val = k) (hi : k < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s i ⦃ x => Is x (f k) ⦄ := by
  subst e
  have hl : i.val < s.val.length := hi.trans_le h.1
  step as ⟨x, hx⟩
  have := h.2 _ hi
  rwa [hx, ← getElem!_pos s.val i.val hl]
theorem push_has {s : alloc.vec.Vec U32} (h : Has s.val n f) (hx : Is x (f n)) (hn : n < 2 ^ 31) :
    alloc.vec.Vec.push s x ⦃ r => Has r.val (n + 1) f ⦄ := by
  have := h.1
  step as ⟨r, hr⟩
  rw [hr]; exact h.push hx
@[step] theorem with_room_spec (n : Usize) : field.Shares.with_room n ⦃ r => r.val = [] ⦄ := by
  unfold field.Shares.with_room; simp [alloc.vec.Vec.with_capacity]
@[step] theorem zeros_spec (n : Usize) : field.Shares.zeros n ⦃ r => r.val = List.replicate n.val 0#u32 ⦄ := by
  unfold field.Shares.zeros
  step as ⟨v, hv⟩
  simpa using hv
theorem clone32 (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
@[step] theorem copy_spec (s : field.Shares) : field.Shares.copy s ⦃ r => r = s ⦄ := by
  unfold field.Shares.copy
  simp [clone32]
end Refine.Gyre
