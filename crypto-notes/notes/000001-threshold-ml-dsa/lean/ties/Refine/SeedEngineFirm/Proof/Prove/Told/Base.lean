import Refine.SeedEngineFirm.Proof.Prove.Rows
import Refine.SeedEngine.Proof.Check.BatchWhole
/-! # Rows that grow under a bound -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Told
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)

/-- The code holds the rows y, which have at most k entries. -/
structure Has (C : Field R T) (r : check.prove.Rows T) (y : Rows R) (k : ℕ) : Prop where
  is : IsRows C r y
  size : y.lin.length + y.left.length + y.inputs.length ≤ k
  ends : y.ends.length = y.lin.length
  sides : y.left.length = y.right.length
/-- c holds the claim p, which has no groups. -/
structure Flat (C : Field R T) (c : check.Side T) (p : Parts R) : Prop where
  x : Are C.good C.el c.x.val p.xw
  y : Are C.good C.el c.y.val p.yw
  z : Is C.good C.el c.z p.z
  xs : p.xs = []
  len : p.xw.length = p.yw.length ∧ p.xw.length < 2 ^ 34

variable {r : check.prove.Rows T} {y : Rows R} {k : ℕ}
theorem Has.mono (h : Has C r y k) {k'} (e : k ≤ k') : Has C r y k' := ⟨h.is, h.size.trans e, h.ends, h.sides⟩
theorem Has.room (h : Has C r y k) (hk : k < 2 ^ 55) : Room y 1 := ⟨by have := h.size; omega, h.ends, h.sides⟩

/-- Turn n changes the rows by item n of a list, and adds at most c entries. -/
theorem rows_loop {σ γ : Type} (l : List γ) (f : Rows R → γ → Rows R) (view : σ → check.prove.Rows T) (J : ℕ → σ → Prop)
    (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (a b : Usize) (hb : b.val = a.val + l.length) (c : ℕ) {s : σ}
    (h0 : Has C (view s) y k) (j0 : J 0 s)
    (hs : ∀ (i : Usize) it it' s n (hn : n < l.length) y' k', i.val = a.val + n → nextOf it = ok (some i, it') → k' + c ≤ k + c * l.length →
      y' = (l.take n).foldl f y → Has C (view s) y' k' → J n s →
      body (it, s) ⦃ u => ∃ s', u = cont (it', s') ∧ Has C (view s') (f y' l[n]) (k' + c) ∧ J (n + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) ⦃ u => u = done s ⦄) :
    loop body (⟨a, b⟩, s) ⦃ s' => Has C (view s') (l.foldl f y) (k + c * l.length) ∧ J l.length s' ⦄ := by
  refine index_loop body (fun i s => ∃ n, i = a.val + n ∧ Has C (view s) ((l.take n).foldl f y) (k + c * n) ∧ J n s) _ a b s (by omega)
    ⟨0, rfl, by simpa using h0, j0⟩ ?_ ?_
  · rintro i it it' s hi e ⟨n, en, h, j⟩
    have hn : n < l.length := by omega
    have : c * (n + 1) ≤ c * l.length := Nat.mul_le_mul_left _ hn
    refine spec_mono (hs i it it' s n hn _ _ en e (by rw [Nat.mul_succ] at this; omega) rfl h j) ?_
    rintro _ ⟨s', rfl, h', j'⟩
    refine ⟨s', rfl, n + 1, by omega, ?_, j'⟩
    rwa [List.take_succ_eq_append_getElem hn, List.foldl_append, Nat.mul_succ, ← Nat.add_assoc]
  · rintro it it' s e ⟨n, en, h, j⟩
    obtain rfl : n = l.length := by omega
    exact spec_mono (hd it it' s e) fun u eu => ⟨s, eu, by rwa [List.take_length] at h, j⟩

/-- A cell of a slice that stands in a relation to a list. -/
theorem rel_at {α β : Type} {rel : α → β → Prop} {s : Slice α} {l : List β} (h : List.Forall₂ rel s.val l) (i : Usize) {n} (e : i.val = n)
    (hn : n < l.length) : Slice.index_usize s i ⦃ a => rel a l[n] ⦄ := by
  subst e
  have hi : i.val < s.val.length := h.length_eq ▸ hn
  exact spec_mono (Slice.index_usize_spec s i hi) fun a ea => ea ▸ (List.forall₂_iff_get.1 h).2 _ hi hn
theorem vec_cell {α : Type} (v : alloc.vec.Vec α) (i : Usize) {n} (e : i.val = n) (hn : n < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ a => a = v.val[n] ⦄ := by
  subst e; rw [alloc.vec.Vec.index_slice_index]; exact alloc.vec.Vec.index_usize_spec v i hn

variable (W : Words64) (L : Levels C B)
include W L
theorem Has.product (h : Has C r y k) (hk : k < 2 ^ 55) {a b x z} (ha : Is C.good C.el a x) (hb : Is C.good C.el b z) :
    check.prove.Rows.product B.WholeInst.zeroizeDefaultIsZeroesInst r a b ⦃ n r' =>
      n.val = y.left.length ∧ Has C r' (y.product x z) (k + 1) ⦄ := by
  refine spec_mono (product_spec W L h.is (h.room hk) ha hb) ?_
  rintro ⟨n, r'⟩ ⟨e, h'⟩
  have := h.size
  exact ⟨e, h', by simp [Rows.product]; omega, h.ends, by simp [Rows.product, h.sides]⟩
theorem Has.row (h : Has C r y k) (hk : k < 2 ^ 55) {a x} (ha : Is C.good C.el a x) :
    check.prove.Rows.row B.WholeInst.zeroizeDefaultIsZeroesInst r a ⦃ n r' => n.val = y.lin.length ∧ Has C r' (y.row x) (k + 1) ⦄ := by
  refine spec_mono (row_spec W L h.is (h.room hk) ha) ?_
  rintro ⟨n, r'⟩ ⟨e, h'⟩
  have := h.size
  exact ⟨e, h', by simp [Rows.row]; omega, by simp [Rows.row, h.ends], h.sides⟩
theorem Has.input (h : Has C r y k) (hk : k < 2 ^ 55) (i n : Usize) :
    check.prove.Rows.input B.WholeInst.zeroizeDefaultIsZeroesInst r i n ⦃ r' => Has C r' (y.input i.val n.val) (k + 1) ⦄ := by
  refine spec_mono (input_spec W L h.is (h.room hk) i n) fun r' h' => ?_
  have := h.size
  exact ⟨h', by simp [Rows.input]; omega, h.ends, h.sides⟩
omit W
theorem of_holds {d z} (h : C.Holds d z) : B.WholeInst.of d ⦃ s => Are C.good C.el s.val z ⦄ := by
  obtain ⟨v, rfl, hv⟩ := h
  exact spec_mono (L.read.1 v) fun s e => e ▸ hv
/-- The first entry of a vector. -/
theorem first_of {β : Type} {d z} (h : C.Holds d z) (h0 : z ≠ []) {f : T → Result β} {post}
    (hf : ∀ a, Is C.good C.el a (z.getD 0 0) → f a ⦃ post ⦄) :
    (do let s ← B.WholeInst.of d; let a ← Slice.index_usize s 0#usize; f a) ⦃ post ⦄ :=
  spec_bind (of_holds L h) fun s hs => spec_bind (slice_is hs 0#usize (by rw [hs.length]; exact List.length_pos_iff.2 h0)) hf
/-- The points of a whole wire. -/
theorem points_of {β : Type} {P s x} (hs : Stands P s x) {a : Wire} {n} (ha : IsWire P a.val C.whole n) (t : (x.points a.val).There)
    {f : Slice T → Result β} {post} (hf : ∀ v : Slice T, Are C.good C.el v.val (C.values (x.points a.val)) → v.val.length = n → f v ⦃ post ⦄) :
    (do let d ← store.Store.point s a; let v ← B.WholeInst.of d; f v) ⦃ post ⦄ :=
  spec_bind (point_whole (C := C.toChecks) hs ha) fun d hd => spec_bind (L.whole.of _ _ _ d _ hd t) fun v hv => hf v hv.1 hv.2
theorem head_of {β : Type} {P s x} (hs : Stands P s x) {a : Wire} (ha : IsWire P a.val C.whole 1) (t : (x.points a.val).There)
    {f : T → Result β} {post} (hf : ∀ v, Is C.good C.el v (Slots.head C x a) → f v ⦃ post ⦄) :
    (do let d ← store.Store.point s a; let v ← B.WholeInst.of d; let u ← Slice.index_usize v 0#usize; f u) ⦃ post ⦄ :=
  points_of L hs ha t fun v hv l => spec_bind (slice_is hv 0#usize (by simp [l])) hf

end Refine.SeedEngineFirm.Prove.Told
