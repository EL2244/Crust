import Refine.SeedEngineFirm.Proof.Prove.Lists
import Refine.SeedEngine.Proof.Check
/-! # The values of grids -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Refine.SeedEngineFirm.Proof
/-- A word under p. -/
abbrev low (x : U32) : Prop := x.val < 1021
theorem IsGrid.lengths {g y} (h : IsGrid g y) : g.left.val.length = y.left.length ∧ g.right.val.length = y.right.length ∧
    g.lin.val.length = y.lin.length := ⟨Are.length (good := low) h.2.1, Are.length (good := low) h.2.2.1, Are.length (good := low) h.2.2.2.1⟩
theorem IsGrid.size {g y} (h : IsGrid g y) : g.sizes.index_usize 0#usize ⦃ r => r.val = y.outer ⦄ ∧ g.sizes.index_usize 1#usize ⦃ r => r.val = y.rows ⦄ ∧
    g.sizes.index_usize 2#usize ⦃ r => r.val = y.cols ⦄ ∧ g.sizes.index_usize 3#usize ⦃ r => r.val = y.inner ⦄ := by
  have e (i : ℕ) (hi : i < 4) : (g.sizes.val[i]'(by simpa using hi)).val = [y.outer, y.rows, y.cols, y.inner][i] := by
    simp only [← h.1, nats, List.getElem_map]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine spec_mono (Array.index_usize_spec _ _ (by simp)) fun r hr => ?_ <;> rw [hr]
  exacts [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
theorem wipe_shorts (v : alloc.vec.Vec U32) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  Bits.wipe_vec _ (fun _ => by simp [zeroize.Zeroize.Blanket.zeroize, U32.Insts.ZeroizeDefaultIsZeroes]) v
/-- A loop that writes each word of a slice from its old value. -/
theorem each_loop (body : Span × Slice U32 → Result (ControlFlow (Span × Slice U32) (Slice U32))) (a : Slice U32) {x} (ha : Are low resS a.val x)
    (new : ℕ → Fs) (hs : ∀ (i : Usize) it it' (v : Slice U32), i.val < v.val.length → i.val < x.length → nextOf it = ok (some i, it') →
      v.index_usize i ⦃ r => Is low resS r (x.getD i.val 0) ⦄ → body (it, v) ⦃ r => ∃ c, r = cont (it', v.set i c) ∧ Is low resS c (new i.val) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, a.len⟩, a) ⦃ r => Are low resS r.val ((List.range x.length).map new) ⦄ := by
  refine index_loop body (fun k v => Upto low resS x.length new (x.getD · 0) k v.val) _ _ _ _ (by simp) (.start ha _) ?_ ?_
  · intro i it it' v hi e g
    have hi : i.val < x.length := by simpa [ha.length] using hi
    refine spec_mono (hs i it it' v (g.1 ▸ hi) hi e (spec_mono (slice_is (are_self g.2.1) i (g.1 ▸ hi)) fun r => g.old hi)) ?_
    rintro _ ⟨c, rfl, hc⟩
    exact ⟨_, rfl, g.set hi hc (by simp)⟩
  · intro it it' v e g
    rw [show a.len.val = x.length by simp [ha.length]] at g
    exact spec_mono (hd it it' v e) fun r h => ⟨v, h, g.done⟩
theorem add_lanes_spec {a u v : Slice U32} {x y z} (ha : Are low resS a.val x) (hu : Are low resS u.val y) (hv : Are low resS v.val z)
    (lu : x.length ≤ y.length) (lv : x.length ≤ z.length) : check.prove.add_lanes a u v ⦃ r =>
      Are low resS r.val ((List.range x.length).map fun o => x.getD o 0 + y.getD o 0 * z.getD o 0) ⦄ := by
  unfold check.prove.add_lanes check.prove.add_lanes_loop
  refine each_loop _ a ha _ ?_ fun it it' x e => by simp [check.prove.add_lanes_loop.body, e]
  intro i it it' w hw hi e old
  simp only [check.prove.add_lanes_loop.body, e, bind_tc_ok, lift]
  refine spec_bind (slice_is hu i (by rw [hu.length]; omega)) fun b hb => spec_bind (slice_is hv i (by rw [hv.length]; omega)) fun c hc => ?_
  refine spec_bind old fun d hd => spec_bind (fp.reduce_spec _) fun r hr => spec_bind (Slice.update_spec w i r hw) fun s es => ?_
  refine (spec_ok _).2 ⟨r, by rw [es], ?_⟩
  have p := short_prod hb.1 hc.1
  have d1 : d.val < 1021 := hd.1
  rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, Refine.Mldsa.size32,
    Nat.mod_eq_of_lt (a := b.val * c.val) (by omega), Nat.mod_eq_of_lt (a := _ + _) (by omega)] at hr
  have := isS_mod hr
  rwa [Nat.cast_add, Nat.cast_mul, ← resS, ← resS, ← resS, hb.2, hc.2, hd.2, add_comm] at this
theorem add_residues_spec {a u : Slice U32} {x y} (ha : Are low resS a.val x) (hu : Are low resS u.val y) (lu : x.length ≤ y.length) :
    check.prove.add_residues a u ⦃ r => Are low resS r.val (.zipWith (· + ·) x y) ⦄ := by
  unfold check.prove.add_residues check.prove.add_residues_loop
  rw [zip_eq _ lu]
  refine each_loop _ a ha _ ?_ fun it it' x e => by simp [check.prove.add_residues_loop.body, e]
  intro i it it' w hw hi e old
  simp only [check.prove.add_residues_loop.body, e, bind_tc_ok]
  refine spec_bind old fun d hd => spec_bind (slice_is hu i (by rw [hu.length]; omega)) fun b hb => ?_
  refine spec_bind (fp.add_spec d b hd hb) fun r hr => spec_bind (Slice.update_spec w i r hw) fun s es => (spec_ok _).2 ⟨r, by rw [es], hr⟩
theorem take_residues_spec {a u : Slice U32} {x y} (ha : Are low resS a.val x) (hu : Are low resS u.val y) (lu : x.length ≤ y.length) :
    check.prove.take_residues a u ⦃ r => Are low resS r.val (.zipWith (· - ·) x y) ⦄ := by
  unfold check.prove.take_residues check.prove.take_residues_loop
  rw [zip_eq _ lu]
  refine each_loop _ a ha _ ?_ fun it it' x e => by simp [check.prove.take_residues_loop.body, e]
  intro i it it' w hw hi e old
  simp only [check.prove.take_residues_loop.body, e, bind_tc_ok]
  refine spec_bind old fun d hd => spec_bind (slice_is hu i (by rw [hu.length]; omega)) fun b hb => ?_
  refine spec_bind (fp.sub_spec d b hd hb) fun r hr => spec_bind (Slice.update_spec w i r hw) fun s es => (spec_ok _).2 ⟨r, by rw [es], hr⟩
theorem tail_at {α : Type} (v : alloc.vec.Vec α) (a : Usize) (h : a.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) v ⟨a⟩ ⦃ s => s.val = v.val.drop a.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ v.slice h) fun _ e => e.1
/-- The place (a m + b) k, of a block of k entries among n m. -/
theorem block_ok {β} (W : Words64) {a m b k : Usize} {n : ℕ} (ha : a.val < n) (hb : b.val < m.val) (hk : 0 < k.val) (h : n * m.val * k.val < 2 ^ 32)
    {f : Usize → Result β} {post} (hf : ∀ i : Usize, i.val = (a.val * m.val + b.val) * k.val → i.val + k.val ≤ n * m.val * k.val → f i ⦃ post ⦄) :
    (do let i ← a * m; let j ← i + b; let l ← j * k; f l) ⦃ post ⦄ := by
  have h1 := place_lt' ha hb
  have h2 : (a.val * m.val + b.val + 1) * k.val ≤ n * m.val * k.val := Nat.mul_le_mul_right _ h1
  have h3 : n * m.val ≤ n * m.val * k.val := Nat.le_mul_of_pos_right _ hk
  rw [Nat.succ_mul] at h2
  refine spec_bind (mul_ok W _ _ (by omega)) fun i e => spec_bind (add_ok W _ _ (by omega)) fun j e' => ?_
  exact spec_bind (mul_ok W _ _ (by rw [e', e]; omega)) fun l el => hf l (by rw [el, e', e]) (by rw [el, e', e]; omega)
/-- The rows before i are whole, and row i has k terms. -/
def Part (y : Grid) (i k : ℕ) : List Fs := (List.range y.lin.length).map fun n => y.lin.getD n 0 +
  ∑ b ∈ range (if n / y.outer < i then y.inner else if n / y.outer = i then k else 0),
    y.left.getD ((n / y.outer / y.cols * y.inner + b) * y.outer + n % y.outer) 0 *
      y.right.getD ((n / y.outer % y.cols * y.inner + b) * y.outer + n % y.outer) 0

variable (W : Words64) {g : check.prove.Grid} {y : Grid} {n : ℕ} (h : IsGrid g y) (ok : y.Ok n)
  (hs : y.left.length + y.right.length + y.lin.length + n < cap)
include W h ok hs
theorem row_values {outer cols inner i : Usize} (eo : outer.val = y.outer) (ec : cols.val = y.cols) (ei : inner.val = y.inner)
    (hi : i.val < y.rows * y.cols) (out : alloc.vec.Vec U32) (ho : Are low resS out.val (Part y i.val 0)) :
    check.prove.Grid.values_loop0_loop0 ⟨0#usize, inner⟩ g.left g.right outer cols inner out i ⦃ r => Are low resS r.val (Part y (i.val + 1) 0) ⦄ := by
  obtain ⟨l1, l2, l3⟩ := h.lengths
  obtain ⟨o1, o2, o3, o4, o5, o6, -⟩ := ok
  unfold cap at hs
  have lp : ∀ i k, (Part y i k).length = y.lin.length := by simp [Part]
  unfold check.prove.Grid.values_loop0_loop0
  refine index_loop _ (fun k r => Are low resS r.val (Part y i.val k)) _ _ _ _ (by simp) ho ?_ ?_
  · intro b it it' v hb e hv
    simp only [check.prove.Grid.values_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Usize.div_spec _ (by omega)) fun q eq => ?_
    refine block_ok W (n := y.rows) (by rw [eq, ec]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) hb (by omega) (by rw [eo, ei]; omega)
      fun i4 e4 b4 => spec_bind (tail_at _ i4 (by rw [eo, ei] at b4; omega)) fun u eu => ?_
    refine spec_bind (Usize.rem_spec _ (by omega)) fun q' eq' => ?_
    refine block_ok W (n := y.cols) (by rw [eq', ec]; exact Nat.mod_lt _ o2) hb (by omega) (by rw [eo, ei]; omega)
      fun i8 e8 b8 => spec_bind (tail_at _ i8 (by rw [eo, ei] at b8; omega)) fun u' eu' => ?_
    have b1 : (i.val + 1) * y.outer ≤ y.rows * y.cols * y.outer := Nat.mul_le_mul_right _ hi
    have b2 : y.rows * y.cols ≤ y.rows * y.cols * y.outer := Nat.le_mul_of_pos_right _ o1
    have b3 := Nat.add_one_mul i.val y.outer
    refine spec_bind (mul_ok W _ _ (by rw [eo]; omega)) fun i9 e9 => spec_bind (add_ok W _ _ (by simp; omega)) fun i10 e10 => ?_
    have e10 : i10.val = i.val + 1 := by simpa using e10
    refine spec_bind (mul_ok W _ _ (by rw [eo, e10]; omega)) fun i11 e11 => ?_
    rw [eo] at e9 e11 e4 e8 b4 b8; rw [e10] at e11; rw [ei] at e4 e8 b4 b8 hb; rw [eq, ec] at e4; rw [eq', ec] at e8
    have lv := hv.length
    rw [lp] at lv
    refine spec_bind (vec_mut v i9 i11 (by omega) (by omega)) ?_
    rintro ⟨s, back⟩ ⟨es, eb⟩
    have hs1 : Are low resS s.val (((Part y i.val b.val).drop i9.val).take (i11.val - i9.val)) := es ▸ (hv.drop _).take _
    have ls : (((Part y i.val b.val).drop i9.val).take (i11.val - i9.val)).length = y.outer := by simp [lp]; omega
    refine spec_bind (add_lanes_spec hs1 (eu ▸ Are.drop h.2.1 _) (eu' ▸ Are.drop h.2.2.1 _) (by rw [ls]; simp; omega) (by rw [ls]; simp; omega))
      fun s1 h1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ls] at h1
    rw [eb s1 (by rw [h1.length]; simp; omega)]
    refine (congrArg (Are low resS _) (ext_getD (by simp [lp]; omega) fun m hm => ?_)).mp (((hv.take _).append h1).append (hv.drop _))
    have hm : m < y.lin.length := by simp [lp] at hm; omega
    rw [getD_splice _ _ (by rw [lp]; omega) (by omega) (by simp; omega)]
    split
    · next c =>
      obtain ⟨o, rfl⟩ := Nat.exists_eq_add_of_le c.1
      have ho : o < y.outer := by omega
      rw [Nat.add_sub_cancel_left, getD_range_map, if_pos ho, piece_getD _ _ (by omega), getD_drop, getD_drop, Part, Part, getD_range_map,
        getD_range_map, if_pos hm, if_pos hm, e9, (place_div ho).1, (place_div ho).2, e4, e8]
      simp only [lt_irrefl, if_false, if_true, sum_range_succ, add_assoc]
    · next c =>
      have : m / y.outer ≠ i.val := fun k => c (by
        have a := Nat.div_add_mod m y.outer; have := Nat.mod_lt m o1; rw [k, Nat.mul_comm] at a; omega)
      rw [Part, Part, getD_range_map, getD_range_map, if_neg this, if_neg this]
  · intro it it' v e hv
    simp only [check.prove.Grid.values_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, (congrArg (Are low resS _) (List.map_congr_left fun m _ => ?_)).mp hv⟩
    congr 3
    rw [ei]; split <;> split <;> (try split) <;> (try split) <;> omega
theorem grid_values : check.prove.Grid.values g ⦃ r => Shorts r.val y.values ⦄ := by
  obtain ⟨s0, s1, s2, s3⟩ := h.size
  have ⟨o1, o2, o3, o4, o5, o6, _⟩ := ok
  have b2 : y.rows * y.cols ≤ y.rows * y.cols * y.outer := Nat.le_mul_of_pos_right _ o1
  unfold check.prove.Grid.values check.prove.Grid.values_loop0
  refine spec_bind s0 fun outer eo => spec_bind s1 fun rows er => spec_bind s2 fun cols ec => spec_bind s3 fun inner ei => ?_
  refine spec_bind (clone_vec _ (fun _ => rfl) _) fun out e => spec_bind (mul_ok W _ _ (by rw [er, ec]; unfold cap at hs; omega)) fun m em => ?_
  rw [er, ec] at em
  refine index_loop _ (fun k r => Are low resS r.val (Part y k 0)) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [e]
    exact (congrArg (Are low resS _) (ext_getD (by simp [Part]) fun k hk => by simp [Part, getD_range_map, hk, -List.getD_eq_getElem?_getD])).mp h.2.2.2.1
  · intro i it it' v hi e hv
    simp only [check.prove.Grid.values_loop0.body, e, bind_tc_ok]
    exact spec_bind (row_values W h ok hs eo ec ei (em ▸ hi) v hv) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' v e hv
    simp only [check.prove.Grid.values_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, (congrArg (Are low resS _) (List.map_congr_left fun k hk => ?_)).mp hv⟩
    rw [if_pos (Nat.div_lt_of_lt_mul (by rw [em, Nat.mul_comm, ← o6]; simpa using hk)), add_comm]; rfl
omit W ok hs in
theorem grid_like {g' y'} (h' : IsGrid g' y') : check.prove.Grid.like g g' ⦃ r =>
    (r = true ↔ ([y.outer, y.rows, y.cols, y.inner], y.ends, y.reads) = ([y'.outer, y'.rows, y'.cols, y'.inner], y'.ends, y'.reads)) ⦄ := by
  have inj : Function.Injective (Option.map fun a : Usize => a.val) := Option.map_injective fun _ _ => UScalar.eq_of_val_eq
  have eq := core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec core.cmp.PartialEqUsize fun x y => by simp
  rw [← h.1, ← h'.1, ← h.2.2.2.2.1, ← h'.2.2.2.2.1, ← h.2.2.2.2.2, ← h'.2.2.2.2.2]
  simp only [Prod.mk.injEq, nats_inj, inj.eq_iff]
  unfold check.prove.Grid.like
  refine spec_bind (array_eq' _ (fun a b => by simp) _ _) fun b1 e1 => ?_
  split
  · next k =>
    refine spec_bind (eq _ _) fun b2 e2 => ?_
    split
    · next k2 => exact spec_mono (eq _ _) fun b3 e3 => by simp_all
    · next k2 => exact (spec_ok _).2 (by simp_all)
  · next k => exact (spec_ok _).2 (by simp_all)
omit W hs in
theorem grid_add {g' y' n'} (h' : IsGrid g' y') (ok' : y'.Ok n') (e : [y.outer, y.rows, y.cols, y.inner] = [y'.outer, y'.rows, y'.cols, y'.inner]) :
    check.prove.Grid.add g g' ⦃ r => IsGrid r (y.add y') ⦄ := by
  obtain ⟨-, -, -, o4, o5, o6, -⟩ := ok
  obtain ⟨-, -, -, p4, p5, p6, -⟩ := ok'
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  unfold check.prove.Grid.add
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (add_residues_spec (a := g.left.slice) (u := g'.left.deref) h.2.1 (by rw [deref_val]; exact h'.2.1) (by simp [*])) fun a ha => ?_
  refine spec_bind (add_residues_spec (a := g.right.slice) (u := g'.right.deref) h.2.2.1 (by rw [deref_val]; exact h'.2.2.1) (by simp [*])) fun b hb => ?_
  refine spec_bind (add_residues_spec (a := g.lin.slice) (u := g'.lin.deref) h.2.2.2.1 (by rw [deref_val]; exact h'.2.2.2.1) (by simp [*])) fun c hc => ?_
  exact (spec_ok _).2 ⟨h.1, ha, hb, hc, h.2.2.2.2⟩
theorem grid_inner {s : Slice U32} {l} (hl : Shorts s.val l) (e : l.length = n) : check.prove.Grid.inner g s ⦃ r =>
    Shorts r.val (y.ends.elim l fun a => l.take a ++ y.values ++ l.drop (a + y.lin.length)) ⦄ := by
  have he := h.2.2.2.2.1
  have ls := Are.length (good := low) hl
  unfold check.prove.Grid.inner
  split
  · next k => rw [k] at he; rw [← he]; exact (spec_ok _).2 hl
  next a k =>
  rw [k] at he
  have b := ok.2.2.2.2.2.2.1 a.val (by rw [← he]; rfl)
  rw [← he]
  refine spec_bind (grid_values W h ok hs) fun v hv => ?_
  have lv : v.val.length = y.lin.length := by simpa [Grid.values] using Are.length (good := low) hv
  refine spec_bind (add_ok W _ _ (by unfold cap at hs; simp; omega)) fun c ec => ?_
  rw [vec_len_val, lv] at ec
  refine spec_bind (slice_mut s a c (by omega) (by omega)) ?_
  rintro ⟨u, back⟩ ⟨eu, eb⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ u v.deref (by simp [eu]; omega)) fun w ew => ?_
  refine spec_bind (wipe_shorts _) fun _ _ => (spec_ok _).2 ?_
  rw [eb w (by simp [ew]; omega), ew, deref_val, ec]
  exact ((Are.take (good := low) hl _).append hv).append (Are.drop hl _)
theorem grid_enter {s : Slice U32} {l} (hl : Shorts s.val l) (e : n ≤ l.length) : check.prove.Grid.enter g s ⦃ r => IsGrid r (y.enter l) ⦄ := by
  obtain ⟨l1, l2, l3⟩ := h.lengths
  have ls := Are.length (good := low) hl
  have he := h.2.2.2.2.1
  have hr := h.2.2.2.2.2
  unfold check.prove.Grid.enter
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun p => p.2 = g.ends ∧ Shorts p.1.val (y.enter l).lin) ?_ ?_
  · split
    · next k => rw [k] at he; exact (spec_ok _).2 ⟨k.symm, by rw [Grid.enter, ← he]; exact h.2.2.2.1⟩
    next a k =>
    rw [k] at he
    have b := ok.2.2.2.2.2.2.1 a.val (by rw [← he]; rfl)
    refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ s (by simp; omega)) fun u eu => ?_
    refine spec_bind (take_residues_spec (a := g.lin.slice) h.2.2.2.1 (eu.1 ▸ Are.drop hl _) (by simp; omega)) fun w hw => ?_
    exact (spec_ok _).2 ⟨rfl, by rw [Grid.enter, ← he]; exact hw⟩
  rintro ⟨v, o⟩ ⟨rfl, hv⟩
  simp only [uncurry_apply_pair]
  split
  · next k => rw [k] at hr; exact (spec_ok _).2 ⟨h.1, h.2.1, by rw [Grid.enter, ← hr]; exact h.2.2.1, hv, he, by rw [k]; exact hr⟩
  next a k =>
  rw [k] at hr
  have b := ok.2.2.2.2.2.2.2 a.val (by rw [← hr]; rfl)
  refine spec_bind (add_ok W _ _ (by unfold cap at hs; simp; omega)) fun c ec => ?_
  rw [vec_len_val, l2] at ec
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, c⟩ s (by simp; omega) (by simp; omega)) fun u eu => ?_
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ u (by rw [eu.2]; simp; change g.right.val.length = _; omega)) fun w ew => ?_
  refine (spec_ok _).2 ⟨h.1, h.2.1, ?_, hv, he, by rw [k]; exact hr⟩
  rw [Grid.enter, ← hr, ew, vec_mk_val, eu.1, List.slice, show c.val - a.val = y.right.length by omega]
  exact (Are.drop (good := low) hl _).take _
theorem grid_any : check.prove.Grid.any g ⦃ r => (r.val = 0 ↔ ∀ v ∈ y.values, v = 0) ⦄ := by
  unfold check.prove.Grid.any check.prove.Grid.any_loop
  refine spec_bind (grid_values W h ok hs) fun v hv => ?_
  have lv := Are.length (good := low) hv
  refine spec_bind (any_loop _ (fun j => y.values.getD j 0 = 0) _ _ ?_ fun it it' x e => by simp [check.prove.Grid.any_loop.body, e]) fun r hr => ?_
  · intro i it it' x hi e
    simp only [check.prove.Grid.any_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (vec_at (good := low) hv i (by simpa using hi)) fun a ha => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← ha.2, resS, ZMod.natCast_eq_zero_iff, U32.cast_U64_val_eq]
    exact ⟨fun k => k ▸ dvd_zero _, fun k => Nat.eq_zero_of_dvd_of_lt k ha.1⟩
  · refine spec_bind (wipe_shorts _) fun _ _ => (spec_ok _).2 (hr.trans ?_)
    rw [vec_len_val, lv, List.forall_mem_iff_forall_getElem]
    exact ⟨fun k i hi => by rw [← List.getD_eq_getElem _ 0]; exact k.2 i hi, fun k => ⟨rfl, fun i hi => by rw [List.getD_eq_getElem _ _ hi]; exact k i hi⟩⟩

end Refine.SeedEngineFirm.Prove
