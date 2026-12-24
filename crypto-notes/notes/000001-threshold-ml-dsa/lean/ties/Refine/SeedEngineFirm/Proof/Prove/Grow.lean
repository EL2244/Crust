import Refine.SeedEngineFirm.Statement.ProveCalls
import Refine.SeedEngineFirm.Proof.Slots.Laws
import Refine.SeedEngineFirm.Proof.Loops
/-! # Rows in one ring grow and have values -/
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

/-- The code holds rows whose lists stay under 2^56 entries. -/
def Room (y : Rows R) (n : ℕ) : Prop := y.lin.length + y.left.length + y.inputs.length + n < 2 ^ 56 ∧
  y.ends.length = y.lin.length ∧ y.left.length = y.right.length
/-- Words that copy and wipe. -/
def Wipes (I : zeroize.DefaultIsZeroes T) : Prop := (∀ a, I.coremarkerCopyInst.cloneInst.clone a = ok a) ∧
  ∀ v, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket I) v ⦃ _ => True ⦄
theorem _root_.Refine.SeedEngineFirm.Slots.Levels.wipes (L : Levels C B) : Wipes B.WholeInst.zeroizeDefaultIsZeroesInst :=
  ⟨L.whole.clone', L.whole.wipe_vec⟩
theorem IsRows.lengths {r : check.prove.Rows T} {y : Rows R} (h : IsRows C r y) : r.lin.val.length = y.lin.length ∧
    r.left.val.length = y.left.length ∧ r.right.val.length = y.right.length ∧ r.ends.val.length = y.ends.length ∧
    r.inputs.val.length = y.inputs.length :=
  ⟨Are.length h.1, Are.length h.2.1, Are.length h.2.2.1, by rw [← h.2.2.2.1]; simp [nats], by rw [← h.2.2.2.2]; simp⟩
theorem Rows.Ok.room {y : Rows R} (ok : y.Ok) : Room y 1 := ⟨by have := ok.2.2.1; unfold cap at this; omega, ok.1, ok.2.1⟩

section Grow
variable (W : Words64) {I : zeroize.DefaultIsZeroes T} (L : Wipes I) {r : check.prove.Rows T} {y : Rows R}
include W L
theorem push_spec (v : alloc.vec.Vec T) (x : T) (hv : v.val.length < 2 ^ 58) : check.prove.push I v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  have := umax W
  unfold check.prove.push
  refine spec_bind (add_ok W _ _ (by simp; omega)) fun more e => spec_bind (Usize.sub_spec (by simp at e ⊢; omega)) fun i1 _ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.val = v.val) ?_ fun v1 e1 => ?_
  · split
    · refine spec_bind (add_ok W _ _ (by simp at e ⊢; omega)) fun i4 _ => spec_bind (extend_spec' _ L.1 _ _ (by simp)) fun w ew => ?_
      exact spec_bind (L.2 _) fun _ _ => (spec_ok _).2 (by simpa using ew)
    · exact (spec_ok _).2 rfl
  · exact spec_mono (alloc.vec.Vec.push_spec v1 x (by rw [e1]; omega)) fun r h => by rw [h, e1]
theorem product_of (h : IsRows C r y) (hr : Room y 1) {a b x z} (ha : C.Is a x) (hb : C.Is b z) :
    check.prove.Rows.product I r a b ⦃ n r' => n.val = y.left.length ∧ IsRows C r' (y.product x z) ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  obtain ⟨r1, r2, r3⟩ := hr
  unfold check.prove.Rows.product
  refine spec_bind (push_spec W L _ a (by omega)) fun v ev => spec_bind (push_spec W L _ b (by omega)) fun v1 ev1 => ?_
  refine spec_bind (Usize.sub_spec (by simp [ev])) fun i e => (spec_ok _).2 ⟨by simp [ev] at e; omega, h.1, ?_, ?_, h.2.2.2⟩
  · dsimp only; rw [ev]; exact Are.push h.2.1 ha
  · dsimp only; rw [ev1]; exact Are.push h.2.2.1 hb
theorem row_of (h : IsRows C r y) (hr : Room y 1) {a x} (ha : C.Is a x) :
    check.prove.Rows.row I r a ⦃ n r' => n.val = y.lin.length ∧ IsRows C r' (y.row x) ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  obtain ⟨r1, r2, r3⟩ := hr
  have := umax W
  unfold check.prove.Rows.row
  refine spec_bind (push_spec W L _ a (by omega)) fun v ev => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v1 ev1 => ?_
  refine spec_bind (Usize.sub_spec (by simp [ev])) fun i e => (spec_ok _).2 ⟨by simp [ev] at e; omega, ?_, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  · dsimp only; rw [ev]; exact Are.push h.1 ha
  · dsimp only [Rows.row]; rw [ev1, ← h.2.2.2.1, ← l2]; simp [nats]
theorem input_of (h : IsRows C r y) (hr : Room y 1) (i k : Usize) :
    check.prove.Rows.input I r i k ⦃ r' => IsRows C r' (y.input i.val k.val) ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  obtain ⟨r1, r2, r3⟩ := hr
  have := umax W
  unfold check.prove.Rows.input
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v ev => (spec_ok _).2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  dsimp only [Rows.input]; rw [ev, ← h.2.2.2.2]; simp
theorem grows_of : GrowsOn C I := fun _ _ h ok => ⟨fun _ _ ha hb => product_of W L h ok.room ⟨ha, rfl⟩ ⟨hb, rfl⟩,
  fun _ ha => row_of W L h ok.room ⟨ha, rfl⟩, input_of W L h ok.room⟩
end Grow

theorem Rows.Ok.start {y : Rows R} (ok : y.Ok) {i : ℕ} (hi : i < y.lin.length) :
    y.start i ≤ y.start (i + 1) ∧ y.start (i + 1) ≤ y.left.length := by
  obtain ⟨p1, -, p2⟩ := List.pairwise_append.1 ok.2.2.2.1
  have hi' : i < y.ends.length := ok.1 ▸ hi
  have e : y.start (i + 1) = y.ends[i] := by simp [Rows.start, List.getD_eq_getElem?_getD, hi']
  refine ⟨?_, e ▸ p2 _ (List.getElem_mem _) _ (by simp)⟩
  cases i with
  | zero => simp [Rows.start]
  | succ i =>
    rw [e, show y.start (i + 1) = y.ends[i] by simp [Rows.start, List.getD_eq_getElem?_getD, show i < y.ends.length by omega]]
    exact List.pairwise_iff_getElem.1 p1 i (i + 1) _ _ (by omega)
theorem size_at {v : alloc.vec.Vec Usize} {l : List ℕ} (e : nats v.val = l) (i : Usize) (hi : i.val < l.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v i ⦃ x => x.val = l.getD i.val 0 ⦄ := by
  rw [alloc.vec.Vec.index_slice_index, List.getD_eq_getElem _ _ hi]; exact nats_at e i hi
theorem item_at {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => x = v.val[i.val] ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]; exact alloc.vec.Vec.index_usize_spec v i hi
theorem range_at {α : Type} (v : alloc.vec.Vec α) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v ⟨a, b⟩ ⦃ s => s.val = (v.val.drop a.val).take (b.val - a.val) ⦄ := by
  step as ⟨s, es⟩
  rw [es, List.slice]

variable (W : Words64) (L : Levels C B) {r : check.prove.Rows T} {y : Rows R}
include W L
theorem product_spec (h : IsRows C r y) (hr : Room y 1) {a b x z} (ha : C.Is a x) (hb : C.Is b z) :
    check.prove.Rows.product B.WholeInst.zeroizeDefaultIsZeroesInst r a b ⦃ n r' => n.val = y.left.length ∧ IsRows C r' (y.product x z) ⦄ :=
  product_of W L.wipes h hr ha hb
theorem row_spec (h : IsRows C r y) (hr : Room y 1) {a x} (ha : C.Is a x) :
    check.prove.Rows.row B.WholeInst.zeroizeDefaultIsZeroesInst r a ⦃ n r' => n.val = y.lin.length ∧ IsRows C r' (y.row x) ⦄ :=
  row_of W L.wipes h hr ha
theorem input_spec (h : IsRows C r y) (hr : Room y 1) (i k : Usize) :
    check.prove.Rows.input B.WholeInst.zeroizeDefaultIsZeroesInst r i k ⦃ r' => IsRows C r' (y.input i.val k.val) ⦄ :=
  input_of W L.wipes h hr i k
theorem value_spec (h : IsRows C r y) (ok : y.Ok) (i : Usize) (hi : i.val < y.lin.length) :
    check.prove.value B r i ⦃ a => Is C.good C.el a (y.value i.val) ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  obtain ⟨s1, s2⟩ := ok.start hi
  have o1 := ok.1; have o2 := ok.2.1
  unfold check.prove.value
  refine spec_bind (Pₘ := fun p => p.1 = r ∧ p.2.val = y.start i.val) ?_ ?_
  · split
    · next k => subst k; exact (spec_ok _).2 ⟨rfl, by simp [Rows.start]⟩
    · next k =>
      have k : i.val ≠ 0 := fun e => k (UScalar.eq_of_val_eq (by simpa using e))
      refine spec_bind (Usize.sub_spec (by simp; omega)) fun i1 e1 => spec_bind (size_at h.2.2.2.1 i1 (by simp at e1; omega)) fun a ea => ?_
      refine (spec_ok _).2 ⟨rfl, ?_⟩
      rw [ea, show i.val = i1.val + 1 by simp at e1; omega]; rfl
  rintro ⟨r1, a⟩ ⟨e1, ea⟩
  dsimp only at e1 ea ⊢
  subst r1
  refine spec_bind (size_at h.2.2.2.1 i (by omega)) fun b eb => ?_
  change b.val = y.start (i.val + 1) at eb
  refine spec_bind (range_at _ a b (by omega) (by omega)) fun s es => spec_bind (size_at h.2.2.2.1 i (by omega)) fun b' eb' => ?_
  change b'.val = y.start (i.val + 1) at eb'
  refine spec_bind (range_at _ a b' (by omega) (by omega)) fun s' es' => ?_
  have hs : Are C.good C.el s.val ((y.left.drop a.val).take (b.val - a.val)) := es ▸ (Are.drop h.2.1 _).take _
  have hs' : Are C.good C.el s'.val ((y.right.drop a.val).take (b'.val - a.val)) := es' ▸ (Are.drop h.2.2.1 _).take _
  refine spec_bind (L.whole.dot' hs hs' (by rw [es, es']; simp; omega)) fun t ht => spec_bind (vec_at h.1 i (by omega)) fun t1 ht1 => ?_
  refine spec_mono (L.whole.plus' ht ht1) fun u hu => ⟨hu.1, hu.2.trans ?_⟩
  rw [Rows.value, sum_Ico_eq_sum_range, dot_getD _ _ (n := y.start (i.val + 1) - y.start i.val) (by simp; omega), ea, eb, eb']
  exact congrArg (· + _) (sum_congr rfl fun k hk => by rw [piece_getD _ _ (mem_range.1 hk), piece_getD _ _ (mem_range.1 hk)])
theorem values_spec (h : IsRows C r y) (ok : y.Ok) : check.prove.values B r ⦃ d => C.Holds d ((List.range y.lin.length).map y.value) ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  have := umax W; have := ok.room.1
  unfold check.prove.values check.prove.values_loop
  refine spec_bind (list_loop _ C.el y.value C.good _ _ rfl ?_ ?_) fun v hv => ?_
  · intro i it it' x hi e lx
    simp only [check.prove.values_loop.body, e, bind_tc_ok]
    have hi : i.val < y.lin.length := by simpa [l1] using hi
    refine spec_bind (value_spec W L h ok i hi) fun t ht => spec_bind (alloc.vec.Vec.push_spec x t (by omega)) fun o eo => ?_
    exact (spec_ok _).2 ⟨_, t, rfl, eo, ht.2, ht.1⟩
  · intro it it' x e
    simp [check.prove.values_loop.body, e]
  · rw [L.wrap]; exact (spec_ok _).2 ⟨v, rfl, hv.2, by simpa [l1] using hv.1⟩
omit W L in
theorem IsRows.input (h : IsRows C r y) (k : Usize) (hk : k.val < y.inputs.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × Usize)) r.inputs k ⦃ a b => (a.val, b.val) = y.inputs[k.val] ⦄ := by
  refine spec_mono (item_at _ k (h.lengths.2.2.2.2 ▸ hk)) ?_
  rintro ⟨a, b⟩ e
  have := h.2.2.2.2
  change (a.val, b.val) = _
  simp only [← this, List.getElem_map, ← e]
theorem inner_spec (h : IsRows C r y) (ok : y.Ok) : check.prove.inner B r ⦃ d => C.Holds d y.inner ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  have := umax W; have := ok.room.1
  unfold check.prove.inner check.prove.inner_loop
  refine spec_bind (list_loop _ C.el (fun k => y.value (y.inputs.getD k (0, 0)).1) C.good _ _ rfl ?_ ?_) fun v hv => ?_
  · intro i it it' x hi e lx
    simp only [check.prove.inner_loop.body, e, bind_tc_ok]
    have hi : i.val < y.inputs.length := by simpa [l5] using hi
    refine spec_bind (h.input i hi) ?_
    rintro ⟨a, b⟩ ea
    have m := (ok.2.2.2.2 _ (List.getElem_mem hi)).1
    rw [← ea] at m
    refine spec_bind (value_spec W L h ok a m) fun t ht => spec_bind (alloc.vec.Vec.push_spec x t (by omega)) fun o eo => ?_
    exact (spec_ok _).2 ⟨_, t, rfl, eo, by rw [List.getD_eq_getElem _ _ hi, ← ea]; exact ht.2, ht.1⟩
  · intro it it' x e
    simp [check.prove.inner_loop.body, e]
  · rw [L.wrap]
    refine (spec_ok _).2 ⟨v, rfl, hv.2, hv.1.trans (List.ext_getElem (by simp [Rows.inner, l5]) fun k h1 h2 => ?_)⟩
    simp only [Rows.inner, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem]

end Refine.SeedEngineFirm.Prove
