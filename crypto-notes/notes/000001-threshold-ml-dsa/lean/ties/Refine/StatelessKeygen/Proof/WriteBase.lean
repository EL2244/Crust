import Rust.NunatakStatelessKeygen.Funs.Engine
import Refine.StatelessKeygen.Proof.Base
/-! # Calls that append bytes, and the writers of the engine -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow

/-- The call appends x to any vector that has room for it. -/
def Puts (f : alloc.vec.Vec U8 → Result (alloc.vec.Vec U8)) (x : Bytes) : Prop :=
  ∀ o, o.val.length + x.length ≤ Usize.max → f o ⦃ r => bytes r.val = bytes o.val ++ x ⦄
/-- The same for a call that gives k of the vector. -/
def PutsTo {β : Type} (k : alloc.vec.Vec U8 → β) (f : alloc.vec.Vec U8 → Result β) (x : Bytes) : Prop :=
  ∀ o, o.val.length + x.length ≤ Usize.max → f o ⦃ r => ∃ o', r = k o' ∧ bytes o'.val = bytes o.val ++ x ⦄
theorem length_of {a b : List U8} {x : Bytes} (e : bytes a = bytes b ++ x) : a.length = b.length + x.length := by
  simpa using congrArg List.length e
theorem Puts.of_eq {f x y} (h : Puts f x) (e : x = y) : Puts f y := e ▸ h
theorem PutsTo.of_eq {β} {k : _ → β} {f x y} (h : PutsTo k f x) (e : x = y) : PutsTo k f y := e ▸ h
theorem Puts.bind {f g x y} (hf : Puts f x) (hg : Puts g y) : Puts (fun o => f o >>= g) (x ++ y) := fun o h => by
  rw [List.length_append] at h
  refine spec_bind (hf o (by omega)) fun r e => spec_mono (hg r (by rw [length_of e]; omega)) fun s e' => ?_
  rw [e', e, List.append_assoc]
theorem Puts.bindTo {β} {k : _ → β} {f g x y} (hf : Puts f x) (hg : PutsTo k g y) :
    PutsTo k (fun o => f o >>= g) (x ++ y) := fun o h => by
  rw [List.length_append] at h
  refine spec_bind (hf o (by omega)) fun r e => spec_mono (hg r (by rw [length_of e]; omega)) ?_
  rintro s ⟨o', rfl, e'⟩
  exact ⟨o', rfl, by rw [e', e, List.append_assoc]⟩
theorem PutsTo.done {β} (k : _ → β) : PutsTo k (fun o => ok (k o)) [] := fun o _ => (spec_ok _).2 ⟨o, rfl, by simp⟩
theorem Puts.last {β} {k : _ → β} {f x} (hf : Puts f x) : PutsTo k (fun o => f o >>= fun r => ok (k r)) x :=
  (hf.bindTo (.done k)).of_eq (by simp)
theorem Puts.skip : Puts ok [] := fun o _ => (spec_ok _).2 (by simp)
theorem one_byte (b : U8) : n1 b.val = [Rust.byte b] := by
  simp only [n1, le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one, List.cons.injEq, and_true]
  exact Fin.ext (by simp [Fin.ofNat])
theorem Puts.push (b : U8) : Puts (alloc.vec.Vec.push · b) (n1 b.val) := fun o h => by
  have : o.val.length < Usize.max := by simp at h; omega
  step as ⟨r, e⟩
  rw [e, one_byte]; simp
theorem one_cast (x : Usize) : n1 (UScalar.cast .U8 x).val = n1 x.val := by
  simp [n1, le, UScalar.cast_val_eq, Fin.ofNat]
theorem Puts.cast (x : Usize) : Puts (alloc.vec.Vec.push · (UScalar.cast .U8 x)) (n1 x.val) := one_cast x ▸ Puts.push _
theorem Puts.extend (s : Slice U8) : Puts (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 · s) (bytes s.val) := fun o h => by
  step with extend_spec o s (by simpa using h) as ⟨r, e⟩
  rw [e, bytes_append]
theorem Puts.vec (v : alloc.vec.Vec U8) :
    Puts (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 · v.deref) (bytes v.val) :=
  (Puts.extend v.deref).of_eq (by simp)
theorem Puts.array {N : Usize} (a : Std.Array U8 N) :
    Puts (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 · a.to_slice) (bytes a.val) :=
  (Puts.extend a.to_slice).of_eq (by simp)
theorem Puts.number (x : Usize) : Puts (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ·
    (core.num.U32.to_le_bytes (UScalar.cast .U32 x)).to_slice) (n4 x.val) :=
  (Puts.extend _).of_eq (by rw [Stateless.u32_bytes, Stateless.le_cast])
theorem Puts.string (v : alloc.vec.Vec U8) : Puts (link.put_string · v.deref) (str4 (bytes v.val)) := fun o h => by
  step with Stateless.put_string_spec o v.deref (by simp [str4] at h ⊢; omega) as ⟨r, e⟩
  rw [e]; simp [str4]
theorem range_le (f : ℕ → Bytes) {i n : ℕ} (h : i < n) :
    ((List.range i).flatMap f).length + (f i).length ≤ ((List.range n).flatMap f).length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show i + k + 1 = (i + 1) + k by omega, List.range_add, List.range_succ]
  simp
/-- A loop on 0..n whose turn i appends f i. -/
theorem Puts.range (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (f : ℕ → Bytes) (n : Usize)
    (hs : ∀ (i : Usize) it it', i.val < n.val → nextOf it = ok (some i, it') →
      PutsTo (fun o => cont (it', o)) (fun o => body (it, o)) (f i.val))
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) = ok (done o)) :
    Puts (fun o => Std.loop body (⟨0#usize, n⟩, o)) ((List.range n.val).flatMap f) := fun out h => by
  refine index_loop _ (fun k o => bytes o.val = bytes out.val ++ (List.range k).flatMap f) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e l
    refine spec_mono (hs i it it' hi e o (by rw [length_of l]; have := range_le f hi; omega)) ?_
    rintro _ ⟨o', rfl, e'⟩
    exact ⟨_, rfl, by rw [e', l, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]⟩
  · intro it it' o e l
    rw [hd it it' o e]
    exact (spec_ok _).2 ⟨o, rfl, l⟩
theorem range_flatMap' {α : Type} (l : List α) (g : α → Bytes) :
    (List.range l.length).flatMap (fun j => l[j]?.elim [] g) = l.flatMap g := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append, List.flatMap_append, ← ih]
    congr 1
    · exact List.flatMap_congr fun j hj => by rw [List.getElem?_append_left (by simpa using hj)]
    · simp
/-- A loop over a list whose turn appends g of the entry. -/
theorem Puts.each {α : Type} (l : List α) (g : α → Bytes)
    (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8))) (n : Usize)
    (hn : n.val = l.length)
    (hs : ∀ (i : Usize) it it' (hi : i.val < l.length), nextOf it = ok (some i, it') →
      PutsTo (fun o => cont (it', o)) (fun o => body (it, o)) (g l[i.val]))
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) = ok (done o)) :
    Puts (fun o => Std.loop body (⟨0#usize, n⟩, o)) (l.flatMap g) :=
  (Puts.range body (fun j => l[j]?.elim [] g) n (fun i it it' hi e =>
    (hs i it it' (hn ▸ hi) e).of_eq (by rw [List.getElem?_eq_getElem (hn ▸ hi)]; rfl)) hd).of_eq (by rw [hn, range_flatMap'])
theorem vec_at {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, e, hx]
theorem slice_at {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  rw [e, hx]
theorem array_at {α : Type} {N : Usize} (v : Std.Array α N) (i : Usize) (h : i.val < v.val.length) :
    Array.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Array.index_usize_spec v i (by simpa using h))
  rw [e, hx]
/-- The three low bytes of a word. -/
theorem low_three (x : U32) : ∃ s : Slice U8, core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (core.num.U32.to_le_bytes x) { «end» := 3#usize } = ok s ∧
    bytes s.val = le 3 x.val := by
  have : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
      (core.num.U32.to_le_bytes x) { «end» := 3#usize } ⦃ s => bytes s.val = le 3 x.val ⦄ := by
    step as ⟨s, es⟩
    have e3 : s.val = (core.num.U32.to_le_bytes x).val.take 3 := by rw [es]; simp [List.slice]
    rw [e3, bytes_take, u32_to_le]; simp [le, List.range_succ]
  exact spec_imp_exists this

/-! ## Lengths -/

theorem length_flatMap_le {α : Type} {l : List α} {f : α → Bytes} {n : ℕ} (h : ∀ x ∈ l, (f x).length ≤ n) :
    (l.flatMap f).length ≤ n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp); have := ih fun x hx => h x (by simp [hx])
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem counted_le {α : Type} {l : List α} {f : α → Bytes} {n m : ℕ} (hl : l.length ≤ m) (h : ∀ x ∈ l, (f x).length ≤ n) :
    (counted f l).length ≤ 1 + n * m := by
  have := length_flatMap_le h; have := Nat.mul_le_mul_left n hl
  simp only [counted, List.length_append, le_length]; omega
theorem flagged_le {α : Type} {x : Option α} {f : α → Bytes} {n : ℕ} (h : ∀ a ∈ x, (f a).length ≤ n) :
    (flagged f x).length ≤ 1 + n := by
  cases x with
  | none => simp [flagged]
  | some a => have := h a rfl; simp [flagged]; omega
@[simp] theorem K.bytes_length (e : K) : e.bytes.length = 48 := by simp [K.bytes, List.length_flatMap]
theorem Proof.bytes_length (p : Proof) : p.bytes.length = 49 + 48 * p.rounds.length := by
  simp [Proof.bytes, counted, List.length_flatMap]; omega
theorem valueBytes_length (v : List Fq) : (valueBytes v).length = 4 + 3 * v.length := by
  simp [valueBytes, List.length_flatMap]; omega
theorem windowBytes_length (w : List engine.Window) : (windowBytes (w.map toWindow)).length = 4 + 12 * w.length := by
  simp [windowBytes, List.length_flatMap, Window.bytes, toWindow, nats, Function.comp_def]; omega

/-! ## The writers of the engine -/

theorem elem_bytes (x : extension.Fq16) (h : Low x.val) :
    (elem x).bytes = (List.range 16).flatMap fun i => le 3 (x.val[i]!).val :=
  List.flatMap_congr fun i hi => by
    have hi : i < 16 := by simpa using hi
    have l : i < x.val.length := by simpa using hi
    rw [elem, K.coeff_mk _ _ hi, val_cast (by rw [getElem!_pos x.val i l]; exact h _ (List.getElem_mem l))]
theorem fq16_puts (x : extension.Fq16) (h : Low x.val) : Puts (extension.Fq16.put x) (elem x).bytes := fun out ho => by
  have d : extension.DEGREE.val = 16 := by unfold extension.DEGREE; rfl
  rw [K.bytes_length] at ho
  unfold extension.Fq16.put extension.Fq16.put_loop
  refine index_loop _ (fun k s => s.1 = x ∧ bytes s.2.val = bytes out.val ++ (List.range k).flatMap fun i => le 3 (x.val[i]!).val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨y, o⟩ hi e ⟨hy, l⟩
    obtain rfl : x = y := hy.symm
    dsimp only at l
    rw [d] at hi
    have li : i.val < x.val.length := by simpa using hi
    obtain ⟨s, es, e3⟩ := low_three x.val[i.val]
    have lo := length_of l
    have := length_flatMap_le (l := List.range i.val) (f := fun i => le 3 (x.val[i]!).val) (n := 3) (by simp)
    simp only [extension.Fq16.put_loop.body, e, bind_tc_ok, uncurry_apply_pair, array_at x i li, lift, es]
    refine spec_bind (Puts.extend s o (by rw [e3]; simp only [List.length_range, le_length] at this ⊢; omega)) fun r er => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rw [er, l, e3, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, getElem!_pos x.val _ li]
  · rintro it it' ⟨y, o⟩ e ⟨hy, l⟩
    obtain rfl : x = y := hy.symm
    dsimp only at l
    simp only [extension.Fq16.put_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [l, d, elem_bytes x h]⟩
theorem proof_puts (p : engine.Proof) (h : Low p.nu.val) (hr : ∀ x ∈ p.rounds.val, Low x.val) :
    Puts (engine.Proof.put p) (toProof p).bytes := by
  unfold engine.Proof.put engine.Proof.put_loop
  simp only [lift, bind_tc_ok]
  refine ((fq16_puts _ h).bind ((Puts.cast _).bind (Puts.each p.rounds.val (fun x => (elem x).bytes) _ _ (by simp) ?_ ?_))).of_eq
    (by simp [Proof.bytes, toProof, counted, List.flatMap_map])
  · intro i it it' hi e
    simp only [engine.Proof.put_loop.body, e, bind_tc_ok, uncurry_apply_pair, vec_at _ i hi]
    exact (fq16_puts _ (hr _ (List.getElem_mem hi))).last
  · intro it it' o e; simp [engine.Proof.put_loop.body, e]
theorem windows_puts (w : Slice engine.Window) : Puts (engine.put_windows w) (windowBytes (w.val.map toWindow)) := by
  unfold engine.put_windows engine.put_windows_loop0
  simp only [lift, bind_tc_ok]
  refine ((Puts.number _).bind (Puts.each w.val (fun x => (toWindow x).bytes) _ _ (by simp) ?_ ?_)).of_eq
    (by simp [windowBytes, List.flatMap_map])
  · intro k it it' hk e
    simp only [engine.put_windows_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ k hk, lift, engine.put_windows_loop0_loop0]
    refine ((Puts.cast _).bindTo ((Puts.number _).bindTo ((Puts.number _).bindTo
      (Puts.each w.val[k.val].parties.val (n1 ·.val) _ 3#usize (by simp) ?_ ?_).last))).of_eq
      (by simp [Window.bytes, toWindow, nats, List.flatMap_map])
    · intro i it it' hi e
      simp only [engine.put_windows_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ k hk, array_at _ i hi, lift]
      exact (Puts.cast _).last
    · intro it it' o e; simp [engine.put_windows_loop0_loop0.body, e]
  · intro it it' o e; simp [engine.put_windows_loop0.body, e]

@[step] theorem fq16_put_spec (x : extension.Fq16) (out : alloc.vec.Vec U8) (h : Low x.val)
    (ho : out.val.length + 48 ≤ Usize.max) : extension.Fq16.put x out ⦃ r =>
      bytes r.val = bytes out.val ++ (elem x).bytes ∧ r.val.length = out.val.length + 48 ⦄ :=
  spec_mono (fq16_puts x h out (by simpa using ho)) fun _ e => ⟨e, by simpa using length_of e⟩
@[step] theorem proof_put_spec (p : engine.Proof) (out : alloc.vec.Vec U8) (h : GoodProof p)
    (ho : out.val.length + 2449 ≤ Usize.max) : engine.Proof.put p out ⦃ r =>
      bytes r.val = bytes out.val ++ (toProof p).bytes ∧ r.val.length ≤ out.val.length + 2449 ⦄ := by
  have l : (toProof p).bytes.length ≤ 2449 := by have := h.2.1; rw [Proof.bytes_length]; simp [toProof]; omega
  exact spec_mono (proof_puts p h.1 h.2.2 out (by omega)) fun _ e => ⟨e, by have := length_of e; omega⟩
@[step] theorem put_windows_spec (w : Slice engine.Window) (out : alloc.vec.Vec U8)
    (ho : out.val.length + 4 + 12 * w.val.length ≤ Usize.max) : engine.put_windows w out ⦃ r =>
      bytes r.val = bytes out.val ++ windowBytes (w.val.map toWindow) ∧
      r.val.length = out.val.length + 4 + 12 * w.val.length ⦄ :=
  spec_mono (windows_puts w out (by rw [windowBytes_length]; omega)) fun _ e =>
    ⟨e, by rw [length_of e, windowBytes_length]; omega⟩

end Refine.StatelessKeygen
