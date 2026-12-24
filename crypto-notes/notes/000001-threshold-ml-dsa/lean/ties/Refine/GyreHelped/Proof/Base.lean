import Refine.GyreHelped.Statement
import Rust.Std.Spec
import Refine.Mldsa.Proof.Scalar
/-! # Words, elements and decoding -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-- The word `a` holds the value `x`. -/
def Is (a : U32) (x : Fq) : Prop := a.val = x.val
/-- The array `a` holds the element `y`. -/
def IsF (a : Array U32 11#usize) (y : F11) : Prop := Holds a.val (ofFn (coords y))

theorem Is.lt {a x} (h : Is a x) : a.val < q := by
  rw [h]; exact ZMod.val_lt x
theorem Is.cast {a x} (h : Is a x) : (a.val : Fq) = x := by
  rw [h]; exact ZMod.natCast_zmod_val x
theorem is_of_lt {a : U32} (h : a.val < q) : Is a (a.val : Fq) := by
  exact (ZMod.val_cast_of_lt h).symm
theorem Holds.length {l x} (h : Holds l x) : l.length = x.length := by
  simpa using congrArg List.length h
theorem Holds.get {l x} (h : Holds l x) {i : ℕ} (hi : i < x.length) : Is l[i]! x[i] := by
  have hl := h.length
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi : i < l.length),
    Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos l i (hl ▸ hi)]
  exact this
theorem Holds.ofFn_get {n : ℕ} {l} {x : Fin n → Fq} (h : Holds l (ofFn x)) (i : Fin n) : Is l[i.val]! (x i) := by
  simpa using h.get (i := i.val) (by simp)
theorem holds_ofFn {n : ℕ} {l : List U32} {x : Fin n → Fq} (hl : l.length = n) (h : ∀ i : Fin n, Is l[i.val]! (x i)) :
    Holds l (ofFn x) := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have hi : i < n := by simpa using h2
  have := h ⟨i, hi⟩
  rw [getElem!_pos l i (hl ▸ hi)] at this
  simpa [nats, Is] using this
theorem holds_iff {l x} : Holds l x ↔ l.length = x.length ∧ ∀ i (hi : i < x.length), Is l[i]! x[i] := by
  refine ⟨fun h => ⟨h.length, fun i hi => h.get hi⟩, fun ⟨hl, h⟩ => ?_⟩
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have hi : i < x.length := by simpa using h2
  have := h i hi
  rw [getElem!_pos l i (hl ▸ hi)] at this
  simpa [nats, Is] using this
theorem Holds.append {l l' x x'} (h : Holds l x) (h' : Holds l' x') : Holds (l ++ l') (x ++ x') := by
  unfold Holds at *; rw [nats_append, h, h', List.map_append]
theorem Holds.push {l x a y} (h : Holds l x) (h' : Is a y) : Holds (l ++ [a]) (x ++ [y]) := by
  exact h.append (show [a.val] = [y.val] by rw [h'])
theorem Holds.slice {l x} (h : Holds l x) (a n : ℕ) : Holds ((l.drop a).take n) ((x.drop a).take n) := by
  unfold Holds nats at *; rw [List.map_take, List.map_drop, h, List.map_take, List.map_drop]
theorem Holds.left_unique {l l' x} (h : Holds l x) (h' : Holds l' x) : l = l' := by
  exact List.map_injective_iff.2 (fun a b e => UScalar.eq_of_val_eq e) (h.trans h'.symm)
theorem Holds.right_unique {l x x'} (h : Holds l x) (h' : Holds l x') : x = x' := by
  exact List.map_injective_iff.2 (ZMod.val_injective q) (h.symm.trans h')
theorem exists_holds {l : List U32} (h : ∀ a ∈ l, a.val < q) : Holds l (l.map fun a => (a.val : Fq)) := by
  unfold Holds nats; rw [List.map_map]; exact List.map_congr_left fun a ha => is_of_lt (h a ha)
theorem holdsF_iff {l y} : HoldsF l y ↔ l.length = y.length ∧ ∀ i (hi : i < y.length), IsF l[i]! y[i] := by
  rw [HoldsF, List.forall₂_iff_get]
  refine and_congr_right fun hl => ⟨fun h i hi => ?_, fun h i h1 h2 => ?_⟩
  · rw [getElem!_pos l i (hl ▸ hi)]; exact h i _ hi
  · have := h i h2
    rwa [getElem!_pos l i h1] at this
theorem HoldsF.ofFn_get {n : ℕ} {l} {y : Fin n → F11} (h : HoldsF l (ofFn y)) (i : Fin n) : IsF l[i.val]! (y i) := by
  simpa using (holdsF_iff.1 h).2 i.val (by simp)
theorem isF_elem {a : Array U32 11#usize} {c : Fin 11 → Fq} (h : Holds a.val (ofFn c)) : IsF a (elem c) := by
  rwa [IsF, coords_elem]

/-! ## The field -/
theorem add_is {a b x y} (ha : Is a x) (hb : Is b y) : mldsa.ring.add a b ⦃ r => Is r (x + y) ⦄ := by
  exact WP.spec_mono (Mldsa.add_spec a b ha.lt hb.lt) fun r hr => by rw [← ha.cast, ← hb.cast, ← hr.2]; exact is_of_lt hr.1
theorem sub_is {a b x y} (ha : Is a x) (hb : Is b y) : mldsa.ring.sub a b ⦃ r => Is r (x - y) ⦄ := by
  exact WP.spec_mono (Mldsa.sub_spec a b ha.lt hb.lt) fun r hr => by rw [← ha.cast, ← hb.cast, ← hr.2]; exact is_of_lt hr.1
theorem mul_is {a b x y} (ha : Is a x) (hb : Is b y) : mldsa.ring.mul a b ⦃ r => Is r (x * y) ⦄ := by
  exact WP.spec_mono (Mldsa.mul_spec a b ha.lt hb.lt) fun r hr => by rw [← ha.cast, ← hb.cast, ← hr.2]; exact is_of_lt hr.1

theorem is_mod {r : U32} {n : ℕ} (h : r.val = n % q) : Is r (n : Fq) := by rw [Is, h, ZMod.val_natCast]

/-! ## Cells and loops -/
section
variable {T : Type} [Inhabited T]
theorem array_get {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ :=
  WP.spec_mono (Array.index_usize_spec a i (by simpa using h)) fun _ e => by rw [e, getElem!_pos]
theorem slice_get (a : Slice T) (i : Usize) (h : i.val < a.val.length) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ :=
  WP.spec_mono (Slice.index_usize_spec a i h) fun _ e => by rw [e, getElem!_pos]
theorem vec_get (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ :=
  WP.spec_mono (alloc.vec.Vec.index_usize_spec a i h) fun _ e => by rw [e, getElem!_pos]
theorem get_set {l : List T} {i : ℕ} (h : i < l.length) (v : T) (j : ℕ) : (l.set i v)[j]! = if j = i then v else l[j]! := by
  by_cases c : j = i
  · subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), c]
theorem get_repeat {N : Usize} (v : T) {j : ℕ} (h : j < N.val) : (Std.Array.repeat N v).val[j]! = v := by
  simp [Std.Array.repeat, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, h]
end

/-- A loop on 0..n that appends one entry in each turn. -/
theorem push_loop {T : Type} [Inhabited T] (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (n : Usize) (s : alloc.vec.Vec T) (hs : s.val = [])
    (turn : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = i.val →
      body (it, x) ⦃ r => ∃ v x', P i.val v ∧ x'.val = x.val ++ [v] ∧ r = .cont (it', x') ⦄)
    (stop : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val.length = n.val ∧ ∀ j < n.val, P j r.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = k ∧ ∀ j < k, P j x.val[j]!) _ _ n s (by simp) ⟨by simp [hs], by simp⟩ ?_ ?_
  · intro i it it' x hi e ⟨hl, h⟩
    refine WP.spec_mono (turn i it it' x hi e hl) ?_
    rintro r ⟨v, x', hv, hx, rfl⟩
    refine ⟨x', rfl, by simp [hx, hl], fun j hj => ?_⟩
    rw [hx]
    by_cases c : j < i.val
    · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos _ j (by omega)]
      exact h j c
    · obtain rfl : j = x.val.length := by omega
      rw [getElem!_pos _ _ (by simp), List.getElem_concat_length rfl, hl]
      exact hv
  · intro it it' x e h
    exact WP.spec_mono (stop it it' x e) fun r hr => ⟨x, hr, h⟩

/-! ## Decoding -/
theorem read_enc {α : Type} {enc : α → Bytes} {x : α} (h : ∀ y, enc y = enc x → y = x) : read enc (enc x) = some x := by
  have e : ∃ y, enc y = enc x := ⟨x, rfl⟩
  rw [read, dif_pos e, h _ e.choose_spec]
theorem read_none {α : Type} {enc : α → Bytes} {b : Bytes} (h : ∀ x, enc x ≠ b) : read enc b = none := by
  exact dif_neg fun ⟨x, e⟩ => h x e
theorem read_some {α : Type} {enc : α → Bytes} {b : Bytes} {x : α} (h : read enc b = some x) : enc x = b := by
  unfold read at h
  split_ifs at h with e
  rw [← Option.some.inj h]; exact e.choose_spec

/-! ## Shares as lists -/
variable {N : ℕ}
theorem flatF_length (S : List (Fin N)) (y : Fin N → F11) : (flatF S y).length = 11 * S.length := by
  induction S with
  | nil => rfl
  | cons a S ih => simp only [flatF, List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons] at *; omega
theorem flatF_get (S : List (Fin N)) (y : Fin N → F11) (p : Fin S.length) (b : Fin 11) :
    (flatF S y).getD (11 * p + b) 0 = coords (y S[p]) b := by
  induction S with
  | nil => exact p.elim0
  | cons a S ih =>
    obtain ⟨p, hp⟩ := p
    have hb := b.2
    cases p with
    | zero =>
      simp only [flatF, List.flatMap_cons, List.getD_eq_getElem?_getD, Nat.mul_zero, Nat.zero_add]
      rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hb), List.getElem?_ofFn, dif_pos hb]
      rfl
    | succ p =>
      have := ih ⟨p, by simpa using hp⟩
      simp only [flatF, List.flatMap_cons, List.getD_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_append_right (by simp; omega), List.length_ofFn, show 11 * (p + 1) + b - 11 = 11 * p + b by omega]
      simpa using this
theorem ofFn_range {α : Type} (n : ℕ) (v : ℕ → α) : ofFn (fun i : Fin n => v i) = (List.range n).map v := by
  apply List.ext_getElem <;> simp
theorem flatF_elemsAt {S : List (Fin N)} (h : S.Nodup) (v : ℕ → Fq) (a : ℕ) :
    flatF S (elemsAt S v a) = (List.range (11 * S.length)).map fun i => v (a + i) := by
  apply List.ext_getElem (by simp [flatF_length])
  intro i h1 h2
  rw [flatF_length] at h1
  have := flatF_get S (elemsAt S v a) ⟨i / 11, by omega⟩ ⟨i % 11, by omega⟩
  rw [show 11 * (i / 11) + i % 11 = i by omega, List.getD_eq_getElem _ _ (by rw [flatF_length]; omega)] at this
  rw [this, elemsAt, if_pos (by exact List.getElem_mem _), coords_elem]
  simp only [Fin.getElem_fin, List.getElem_map, List.getElem_range, h.idxOf_getElem]
  congr 1
  omega
theorem Share.flat_length (S : List (Fin N)) (s : Share N) : (s.flat S).length = 3764 + 11 * S.length := by
  simp only [Share.flat, List.length_append, List.length_ofFn, flatF_length]
theorem Share.flat_of {S : List (Fin N)} (h : S.Nodup) (v : ℕ → Fq) :
    (Share.of S v).flat S = (List.range (3764 + 11 * S.length)).map v := by
  simp only [Share.flat, Share.of, flatF_elemsAt h]
  rw [ofFn_range _ v, ofFn_range _ fun i => v (1280 + i), ofFn_range _ fun i => v (2816 + i), ofFn_range _ fun i => v (3124 + i), show 3764 + 11 * S.length = 5 * 256 + 6 * 256 + 308 + 640 + 11 * S.length by omega]
  simp only [List.range_add, List.map_append, List.map_map, Function.comp_def]
theorem Third.flat_of {S : List (Fin N)} (h : S.Nodup) (v : ℕ → Fq) :
    (Third.of S v).flat S = (List.range (640 + 11 * S.length)).map v := by
  simp only [Third.flat, Third.of, flatF_elemsAt h, ofFn_range]
  simp only [List.range_add, List.map_append, List.map_map, Function.comp_def]
theorem coords_add (x y : F11) : coords (x + y) = coords x + coords y := by
  rw [← elem_coords x, ← elem_coords y, ← elem_add, coords_elem, coords_elem, coords_elem]
theorem coords_smul (a : Fq) (y : F11) : coords (a • y) = a • coords y := by
  rw [← elem_coords y, ← elem_smul, coords_elem, coords_elem]
end Refine.GyreHelped
