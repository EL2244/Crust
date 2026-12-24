import Sylvanite.TCB.Lib.Traits
import Sylvanite.TCB.Lib.RustIter
/-! Ranges, slice and vector iterators, and adapters. -/
open Aeneas Aeneas.Std Result core.iter core.iter.traits.iterator core.ops.range

namespace Lib
variable {σ τ α α' β β' : Type}

/-- From a good state s, `next` returns the first item of `rest s` (None if there is none) and leaves the others.
It does not panic, and the new state is good. -/
def Iterates (next : σ → Result (Option α × σ)) (read : α → β) (rest : σ → List β) (good : σ → Prop) : Prop :=
  ∀ s, good s → ∃ o s', next s = ok (o, s') ∧ o.map read = (rest s).head? ∧ rest s' = (rest s).tail ∧ good s'

def anyState (_ : σ) : Prop := True

/-! ## Ranges -/

/-- The Step implementation of an integer type. Going back is stated only from values above `low`. -/
structure Steps (read : α → Int) (low : Int) (st : range.Step α) : Prop where
  clone : Plain st.cloneInst
  lt : ∀ x y, st.partialOrdInst.lt x y = ok (decide (read x < read y))
  le : ∀ x y, st.partialOrdInst.le x y = ok (decide (read x ≤ read y))
  forward : ∀ x y, read x < read y → ∃ z, st.forward_checked x 1#usize = ok (some z) ∧ read z = read x + 1
  backward : ∀ x, low < read x → ∃ z, st.backward_checked x 1#usize = ok (some z) ∧ read z = read x - 1

private theorem usteps {t} {c p} (hc : Plain c) (o : core.cmp.Ord (UScalar t)) (ho : Compares uval o)
    (hp : o.partialOrdInst = p) : Steps uval 0 (range.UScalarStep t c p) where
  clone := hc
  lt := hp ▸ ho.lt
  le := hp ▸ ho.le
  forward x y h := by
    have hy : y.val ≤ UScalar.max t := by scalar_tac
    have : x.val + 1 ≤ UScalar.max t := by unfold uval at h; omega
    simp [range.UScalarStep, range.UScalarStep.forward_checked, this, uval]
  backward x h := by
    have : 1 ≤ x.val := by unfold uval at h; omega
    simp [range.UScalarStep, range.UScalarStep.backward_checked, this, uval]

private theorem isteps {t} {c p} (hc : Plain c) (o : core.cmp.Ord (IScalar t)) (ho : Compares IScalar.val o)
    (hp : o.partialOrdInst = p) : Steps IScalar.val 0 (range.IScalarStep t c p) where
  clone := hc
  lt := hp ▸ ho.lt
  le := hp ▸ ho.le
  forward x y h := by
    have hy : y.val ≤ IScalar.max t := by scalar_tac
    have : x.val + 1 ≤ IScalar.max t := by omega
    simp [range.IScalarStep, range.IScalarStep.forward_checked, this]
  backward x h := by
    have : 1 ≤ x.val := by omega
    simp [range.IScalarStep, range.IScalarStep.backward_checked, this]

/-- The instances of `Steps` for the integer types. -/
theorem steps :
    Steps uval 0 range.StepU8 ∧
    Steps uval 0 range.StepU16 ∧
    Steps uval 0 range.StepU32 ∧
    Steps uval 0 range.StepU64 ∧
    Steps uval 0 range.StepU128 ∧
    Steps uval 0 range.StepUsize ∧
    Steps IScalar.val 0 range.StepI8 ∧
    Steps IScalar.val 0 range.StepI16 ∧
    Steps IScalar.val 0 range.StepI32 ∧
    Steps IScalar.val 0 range.StepI64 ∧
    Steps IScalar.val 0 range.StepI128 ∧
    Steps IScalar.val 0 range.StepIsize :=
  ⟨usteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_U8 rfl,
   usteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_U16 rfl,
   usteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_U32 rfl,
   usteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_U64 rfl,
   usteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_U128 rfl,
   usteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_Usize rfl,
   isteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_I8 rfl,
   isteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_I16 rfl,
   isteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_I32 rfl,
   isteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_I64 rfl,
   isteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_I128 rfl,
   isteps ⟨fun _ => rfl, fun _ _ => rfl⟩ _ ord_Isize rfl⟩

variable {read : α → Int} {low : Int} {st : range.Step α}

private theorem upTo_cons {a b : Int} (h : a < b) : Rust.upTo a b = a :: Rust.upTo (a + 1) b := by
  unfold Rust.upTo
  obtain ⟨n, hn⟩ : ∃ n : Nat, (b - a).toNat = n + 1 := ⟨(b - a).toNat - 1, by omega⟩
  rw [hn, show (b - (a + 1)).toNat = n by omega, List.range_succ_eq_map]
  simp [Function.comp_def]; intros; omega

private theorem upTo_concat {a b : Int} (h : a < b) : Rust.upTo a b = Rust.upTo a (b - 1) ++ [b - 1] := by
  unfold Rust.upTo
  obtain ⟨n, hn⟩ : ∃ n : Nat, (b - a).toNat = n + 1 := ⟨(b - a).toNat - 1, by omega⟩
  rw [hn, show (b - 1 - a).toNat = n by omega, List.range_succ]
  simp; omega

private theorem upTo_nil {a b : Int} (h : ¬a < b) : Rust.upTo a b = [] := by
  unfold Rust.upTo; rw [show (b - a).toNat = 0 by omega]; rfl

/-- Range::next, whose fields are public: start moves up by one, or nothing changes. -/
theorem range_next (h : Steps read low st) (r : Range α) :
    if read r.start < read r.end then
      ∃ z, range.IteratorRange.next st r = ok (some r.start, ⟨z, r.end⟩) ∧ read z = read r.start + 1
    else range.IteratorRange.next st r = ok (none, r) := by
  split
  · next hlt =>
    obtain ⟨z, hz, hv⟩ := h.forward _ _ hlt
    exact ⟨z, by simp [range.IteratorRange.next, h.lt, h.clone.1, hlt, hz], hv⟩
  · next hlt => simp [range.IteratorRange.next, h.lt, hlt]

/-- `for i in a..b` -/
theorem range_iterates (h : Steps read low st) :
    Iterates (IteratorRange st).next read (fun r => Rust.upTo (read r.start) (read r.end)) anyState := by
  intro r _
  have := range_next h r
  split at this
  · next hlt =>
    obtain ⟨z, hz, hv⟩ := this
    exact ⟨_, _, hz, by simp [upTo_cons hlt], by simp [upTo_cons hlt, hv], trivial⟩
  · next hlt => exact ⟨_, _, this, by simp [upTo_nil hlt], by simp [upTo_nil hlt], trivial⟩

/-- Range::next_back, for ranges that start at `low` or above. -/
theorem range_back (h : Steps read low st) :
    Iterates (Range.Insts.DoubleEndedIterator st).next_back read
      (fun r => (Rust.upTo (read r.start) (read r.end)).reverse) fun r => low ≤ read r.start := by
  intro r hr
  by_cases hlt : read r.start < read r.end
  · obtain ⟨z, hz, hv⟩ := h.backward r.end (by omega)
    refine ⟨some z, ⟨r.start, z⟩, ?_, by simp [upTo_concat hlt, hv], by simp [upTo_concat hlt, hv], hr⟩
    simp [Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, h.lt, hlt, hz]
  · refine ⟨none, r, ?_, by simp [upTo_nil hlt], by simp [upTo_nil hlt], hr⟩
    simp [Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, h.lt, hlt]

theorem range_back_named (r : Range α) : (Range.Insts.DoubleEndedIterator st).next_back r =
    Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back st r := rfl

theorem rangeIncl_new (a b : α) : RangeInclusive.new a b = ok ⟨a, b, false⟩ := rfl

theorem rangeIncl_is_empty (h : Steps read low st) (r : RangeInclusive α) :
    RangeInclusive.is_empty st.partialOrdInst r = ok (Rust.upToIncl (read r.start) (read r.end) r.exhausted).isEmpty := by
  unfold RangeInclusive.is_empty Rust.upToIncl
  cases r.exhausted
  · by_cases hle : read r.start ≤ read r.end
    · simp [h.le, hle, upTo_cons (show read r.start < read r.end + 1 by omega), pure, -bind_pure_comp]
    · simp [h.le, hle, upTo_nil (show ¬read r.start < read r.end + 1 by omega), pure, -bind_pure_comp]
  · simp

/-- `for i in a..=b` -/
theorem rangeIncl_iterates (h : Steps read low st) :
    Iterates (RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next st) read
      (fun r => Rust.upToIncl (read r.start) (read r.end) r.exhausted) anyState ∧
    (RangeInclusive.Insts.CoreIterTraitsIteratorIterator st).next =
      RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next st := by
  refine ⟨fun r _ => ?_, rfl⟩
  unfold RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
  rw [rangeIncl_is_empty h]
  obtain ⟨a, b, ex⟩ := r
  cases ex
  · rcases lt_trichotomy (read a) (read b) with hlt | he | hgt
    · obtain ⟨z, hz, hv⟩ := h.forward _ _ hlt
      have e := upTo_cons (show read a < read b + 1 by omega)
      exact ⟨some a, ⟨z, b, false⟩, by simp [Rust.upToIncl, e, h.lt, hlt, hz], by simp [Rust.upToIncl, e],
        by simp [Rust.upToIncl, e, hv], trivial⟩
    · have e := upTo_cons (show read a < read b + 1 by omega)
      have e' := upTo_nil (show ¬read a + 1 < read b + 1 by omega)
      have hn : ¬read a < read b := by omega
      exact ⟨some a, ⟨a, b, true⟩, by simp [Rust.upToIncl, e, h.lt, hn, h.clone.1], by simp [Rust.upToIncl, e],
        by simp [Rust.upToIncl, e, e'], trivial⟩
    · have e := upTo_nil (show ¬read a < read b + 1 by omega)
      exact ⟨none, ⟨a, b, false⟩, by simp [Rust.upToIncl, e], by simp [Rust.upToIncl, e], by simp [Rust.upToIncl, e], trivial⟩
  · exact ⟨none, ⟨a, b, true⟩, by simp [Rust.upToIncl], by simp [Rust.upToIncl], by simp [Rust.upToIncl], trivial⟩

theorem rangeIncl_back (h : Steps read low st) :
    Iterates (RangeInclusive.Insts.CoreIterTraitsDoubleEndedIterator.next_back st) read
      (fun r => (Rust.upToIncl (read r.start) (read r.end) r.exhausted).reverse) fun r => low ≤ read r.start := by
  intro r hr
  unfold RangeInclusive.Insts.CoreIterTraitsDoubleEndedIterator.next_back
  rw [rangeIncl_is_empty h]
  obtain ⟨a, b, ex⟩ := r
  cases ex
  · rcases lt_trichotomy (read a) (read b) with hlt | he | hgt
    · obtain ⟨z, hz, hv⟩ := h.backward b (by simp at hr; omega)
      have e := upTo_concat (show read a < read b + 1 by omega)
      exact ⟨some b, ⟨a, z, false⟩, by simp [Rust.upToIncl, e, h.lt, hlt, hz], by simp [Rust.upToIncl, e],
        by simp [Rust.upToIncl, e, hv], hr⟩
    · have e := upTo_concat (show read a < read b + 1 by omega)
      have e' := upTo_nil (show ¬read a < read b by omega)
      have hn : ¬read a < read b := by omega
      exact ⟨some b, ⟨a, b, true⟩, by simp [Rust.upToIncl, e, h.lt, hn, h.clone.1], by simp [Rust.upToIncl, e],
        by simp [Rust.upToIncl, e, e'], hr⟩
    · have e := upTo_nil (show ¬read a < read b + 1 by omega)
      exact ⟨none, ⟨a, b, false⟩, by simp [Rust.upToIncl, e], by simp [Rust.upToIncl, e], by simp [Rust.upToIncl, e], hr⟩
  · exact ⟨none, ⟨a, b, true⟩, by simp [Rust.upToIncl], by simp [Rust.upToIncl], by simp [Rust.upToIncl], hr⟩

/-! ## Slices and vectors -/

/-- s.iter(), and `for x in &s` for slices and arrays, start with all of s. -/
theorem slice_iter_new (s : Slice α) {n} (a : Std.Array α n) :
    core.slice.Slice.iter s = ok ⟨s, 0⟩ ∧
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s = ok ⟨s, 0⟩ ∧
    (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter α).into_iter s = ok ⟨s, 0⟩ ∧
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a = ok ⟨a.to_slice, 0⟩ ∧
    (SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter α n).into_iter a = ok ⟨a.to_slice, 0⟩ ∧
    (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter α).iteratorInst = IteratorSliceIter α ∧
    (SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter α n).iteratorInst = IteratorSliceIter α :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem slice_iterates :
    Iterates (core.slice.iter.IteratorSliceIter.next (T := α)) id (fun it => it.slice.val.drop it.i) anyState ∧
    (IteratorSliceIter α).next = core.slice.iter.IteratorSliceIter.next := by
  refine ⟨fun it _ => ?_, rfl⟩
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · next h =>
    refine ⟨_, _, rfl, ?_, by simp, trivial⟩
    simp at h
    simp [List.head?_drop, List.getElem?_eq_getElem h]; rfl
  · next h =>
    simp at h
    exact ⟨_, _, rfl, by simp [List.drop_eq_nil_of_le h], by simp [List.drop_eq_nil_of_le h], trivial⟩

/-- s.iter_mut() starts at 0; the slice is written back as the iterator leaves it. -/
theorem slice_iter_mut_new (s : Slice α) : core.slice.Slice.iter_mut s = ok (⟨s, 0⟩, fun it => it.slice) := rfl

/-- IterMut::next lends item i, and its new value is written at i. -/
theorem slice_iter_mut_next (it : core.slice.iter.IterMut α) :
    ∃ o it' back, core.slice.iter.IteratorIterMut.next it = ok (o, it', back) ∧ o = Rust.index it.slice.val it.i ∧
      it'.slice = it.slice ∧ it'.i = (if o.isSome then it.i + 1 else it.i) ∧
      ∀ later x, (back later (o.map fun _ => x)).i = later.i ∧
        (back later (o.map fun _ => x)).slice.val = if o.isSome then later.slice.val.set it.i x else later.slice.val := by
  unfold core.slice.iter.IteratorIterMut.next
  split
  · next h =>
    simp at h
    refine ⟨_, _, _, rfl, ?_, rfl, rfl, fun later x => ⟨rfl, by simp [Slice.setAtNat]⟩⟩
    simp [Rust.index, List.getElem?_eq_getElem h]; rfl
  · next h =>
    simp at h
    exact ⟨_, _, _, rfl, by simp [Rust.index, h], rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem toChunks (n : Nat) (hn : 0 < n) (l : List α) : List.toChunksExact n hn l = Rust.chunksExact l n := by
  induction l using List.toChunksExact.induct n hn with
  | case1 l h => rw [List.toChunksExact]; simp [h, Rust.chunksExact, Nat.div_eq_of_lt h]
  | case2 l h c r hc ih =>
    rw [List.toChunksExact]
    simp only [h, ↓reduceDIte, ih, Rust.chunksExact, List.length_drop]
    rw [Nat.div_eq_sub_div hn (Nat.le_of_not_lt h), List.range_succ_eq_map]
    simp [Function.comp_def, Nat.add_mul, Nat.add_comm]

/-- Panics if n = 0. -/
theorem chunks_exact_new (s : Slice α) (n : Usize) :
    Does (core.slice.Slice.chunks_exact s n) (fun c => (c.chunks.map (·.val), c.remainder.val))
      (if n.val = 0 then none else some (Rust.chunksExact s.val n.val)) := by
  unfold core.slice.Slice.chunks_exact
  split
  · next h =>
    rw [if_neg (by omega), ← toChunks _ h]
    refine ⟨_, rfl, ?_⟩
    simp [Function.comp_def]
  · next h => rw [if_pos (by omega)]; exact ⟨_, rfl⟩

theorem chunks_exact_iterates :
    Iterates (core.slice.iter.IteratorChunksExact.next (T := α)) id (·.chunks) anyState ∧
    (IteratorChunksExact α).next = core.slice.iter.IteratorChunksExact.next ∧
    ∀ c : core.slice.iter.ChunksExact α, c.getRemainder = ok c.remainder ∧
      ∀ o c', core.slice.iter.IteratorChunksExact.next c = ok (o, c') → c'.remainder = c.remainder := by
  refine ⟨fun ⟨c, r⟩ _ => ?_, rfl, fun ⟨c, r⟩ => ⟨rfl, fun o c' h => ?_⟩⟩
  · cases c <;> exact ⟨_, _, rfl, rfl, rfl, trivial⟩
  · cases c <;> simp [core.slice.iter.IteratorChunksExact.next] at h <;> rw [← h.2]

theorem vec_iterates :
    (∀ v : alloc.vec.Vec α, alloc.vec.IntoIteratorVec.into_iter v = ok v ∧ (traits.collect.IntoIteratorVec α).into_iter v = ok v) ∧
    Iterates (alloc.vec.into_iter.IteratorIntoIter.next (T := α)) id (fun v => alloc.vec.Vec.val v) anyState ∧
    (IteratorVecIntoIter α).next = alloc.vec.into_iter.IteratorIntoIter.next ∧
    (traits.collect.IntoIteratorVec α).iteratorInst = IteratorVecIntoIter α := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun v _ => ?_, rfl, rfl⟩
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · next h => exact ⟨_, _, rfl, by simp [h], by simp [h], trivial⟩
  · next h => exact ⟨_, _, rfl, by simp [h], by simp [h], trivial⟩

/-! ## Adapters, over an iterator that does not panic and has no other effect -/

variable {I : Iterator σ α} {J : Iterator τ α'} {rd : α → β} {rd' : α' → β'}
  {rest : σ → List β} {rest' : τ → List β'} {good : σ → Prop} {good' : τ → Prop}

theorem into_iter_self (s : σ) :
    traits.collect.IntoIterator.Blanket.into_iter I s = ok s ∧ (traits.collect.IntoIterator.Blanket I).into_iter s = ok s ∧
    (traits.collect.IntoIterator.Blanket I).iteratorInst = I := ⟨rfl, rfl, rfl⟩

/-- The adapters' constructors. step_by(0) panics. -/
theorem adapters_new {υ : Type} (s : σ) (n : Usize) (d : traits.double_ended.DoubleEndedIterator σ α)
    (c : traits.collect.IntoIterator υ α' τ) (u : υ) :
    Does (Iterator.step_by.trait_default I s n) id (if n.val = 0 then none else some ⟨s, n⟩) ∧
    Iterator.enumerate.trait_default I s = ok ⟨s, 0#usize⟩ ∧ Iterator.take.trait_default I s n = ok ⟨s, n⟩ ∧
    Iterator.rev.trait_default I d s = ok ⟨s⟩ ∧
    Iterator.zip.trait_default I c s u = (do let t ← c.into_iter u; ok ⟨s, t⟩) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  unfold Iterator.step_by.trait_default Iterator.step_by.default
  split <;> simp [Does]

/-- The implementation keeps the provided step_by, enumerate and take. -/
def Provided (I : Iterator σ α) : Prop :=
  I.step_by = Iterator.step_by.trait_default I ∧ I.enumerate = Iterator.enumerate.trait_default I ∧
  I.take = Iterator.take.trait_default I

theorem provided :
    Provided (IteratorRange st) ∧
    Provided (RangeInclusive.Insts.CoreIterTraitsIteratorIterator st) ∧
    Provided (IteratorSliceIter α) ∧
    Provided (IteratorChunksExact α) ∧
    Provided (IteratorVecIntoIter α) ∧
    Provided (IteratorTake I) ∧
    Provided (IteratorEnumerate I) ∧
    Provided (IteratorStepBy I) ∧
    (Range.Insts.DoubleEndedIterator st).iteratorInst = IteratorRange st :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩

theorem rev_iterates {d : traits.double_ended.DoubleEndedIterator σ α} (h : Iterates d.next_back rd rest good) :
    Iterates (adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next d) rd (rest ·.iter) (good ·.iter) := by
  intro s hs
  obtain ⟨o, s', e, h⟩ := h s.iter hs
  exact ⟨o, ⟨s'⟩, by simp [adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next, e], h⟩

theorem take_iterates (h : Iterates I.next rd rest good) :
    Iterates (adapters.take.IteratorTake.next I) rd (fun t => (rest t.iter).take t.n.val) (good ·.iter) ∧
    (IteratorTake I).next = adapters.take.IteratorTake.next I := by
  refine ⟨fun t ht => ?_, rfl⟩
  unfold adapters.take.IteratorTake.next
  split
  · next hn => exact ⟨_, _, rfl, by simp [hn], by simp [hn], ht⟩
  · next hn =>
    obtain ⟨o, s', e, h1, h2, h3⟩ := h t.iter ht
    obtain ⟨m, hm, hv⟩ := WP.spec_imp_exists (Usize.sub_spec (x := t.n) (y := 1#usize) (by simp; omega))
    obtain ⟨k, hk⟩ : ∃ k, t.n.val = k + 1 := ⟨t.n.val - 1, by omega⟩
    have hv : m.val = k := by simp at hv; omega
    refine ⟨o, ⟨s', m⟩, by simp [hm, e], ?_, ?_, h3⟩ <;> simp only [h1, h2, hk, hv] <;> cases rest t.iter <;> simp

/-- Stated for iterators whose count stays within usize::MAX. -/
theorem enumerate_iterates (h : Iterates I.next rd rest good) :
    Iterates (adapters.enumerate.IteratorEnumerate.next I) (fun p => (p.1.val, rd p.2))
      (fun e => Rust.enumFrom e.count.val (rest e.iter))
      (fun e => good e.iter ∧ e.count.val + (rest e.iter).length ≤ Usize.max) ∧
    (IteratorEnumerate I).next = adapters.enumerate.IteratorEnumerate.next I := by
  refine ⟨fun t ⟨ht, hl⟩ => ?_, rfl⟩
  unfold adapters.enumerate.IteratorEnumerate.next
  obtain ⟨o, s', e, h1, h2, h3⟩ := h t.iter ht
  cases hr : rest t.iter with
  | nil =>
    rw [hr] at h1 h2 hl
    obtain rfl : o = none := by simpa using h1
    exact ⟨none, ⟨s', t.count⟩, by simp [e], by simp [Rust.enumFrom, hr], by simp [Rust.enumFrom, h2, hr], h3, by simpa [h2] using hl⟩
  | cons x l =>
    rw [hr] at h1 h2 hl
    obtain ⟨a, rfl, ha⟩ : ∃ a, o = some a ∧ rd a = x := by simpa using h1
    simp at hl
    obtain ⟨m, hm, hv⟩ := WP.spec_imp_exists (Usize.add_spec (x := t.count) (y := 1#usize) (by simp; omega))
    simp at hv h2
    exact ⟨some (t.count, a), ⟨s', m⟩, by simp [e, hm], by simp [Rust.enumFrom, ha, hr], by simp [Rust.enumFrom, h2, hv, hr], h3,
      by simp [h2, hv]; omega⟩

theorem zip_iterates (h : Iterates I.next rd rest good) (h' : Iterates J.next rd' rest' good') :
    Iterates (adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next I J) (Prod.map rd rd')
      (fun z => (rest z.fst).zip (rest' z.snd)) fun z => good z.fst ∧ good' z.snd := by
  intro z ⟨hz, hz'⟩
  unfold adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  obtain ⟨o, s, e, h1, h2, h3⟩ := h z.fst hz
  obtain ⟨o', s', e', h1', h2', h3'⟩ := h' z.snd hz'
  cases o with
  | none =>
    have : rest z.fst = [] := by simpa using h1.symm
    exact ⟨none, ⟨s, z.snd⟩, by simp [e], by simp [this], by simp [this, h2], h3, hz'⟩
  | some a =>
    cases o' with
    | none =>
      have : rest' z.snd = [] := by simpa using h1'.symm
      exact ⟨none, ⟨s, s'⟩, by simp [e, e'], by simp [this], by simp [this, h2'], h3, h3'⟩
    | some b =>
      refine ⟨some (a, b), ⟨s, s'⟩, by simp [e, e'], ?_, ?_, h3, h3'⟩ <;> simp only [h2, h2'] <;>
        cases hr : rest z.fst <;> cases hr' : rest' z.snd <;> simp_all

private theorem skip (h : Iterates I.next rd rest good) (n : Nat) (s : σ) (hs : good s) :
    ∃ s', adapters.step_by.skipN I s n = ok s' ∧ rest s' = (rest s).drop n ∧ good s' := by
  induction n generalizing s with
  | zero => exact ⟨s, rfl, rfl, hs⟩
  | succ n ih =>
    obtain ⟨o, s', e, h1, h2, h3⟩ := h s hs
    unfold adapters.step_by.skipN
    cases o with
    | none =>
      have : rest s = [] := by simpa using h1.symm
      exact ⟨s', by simp [e], by simp [h2, this], h3⟩
    | some a =>
      obtain ⟨s'', e', h4, h5⟩ := ih s' h3
      exact ⟨s'', by simp [e, e'], by simp [h4, h2], h5⟩

theorem step_by_iterates (h : Iterates I.next rd rest good) :
    Iterates (adapters.step_by.IteratorStepBy.next I) rd (fun t => Rust.stepBy t.step_by.val (rest t.iter)) (good ·.iter) ∧
    (IteratorStepBy I).next = adapters.step_by.IteratorStepBy.next I := by
  refine ⟨fun t ht => ?_, rfl⟩
  unfold adapters.step_by.IteratorStepBy.next
  obtain ⟨o, s, e, h1, h2, h3⟩ := h t.iter ht
  cases hr : rest t.iter with
  | nil =>
    rw [hr] at h1 h2
    obtain rfl : o = none := by simpa using h1
    exact ⟨none, ⟨s, t.step_by⟩, by simp [e], by simp [Rust.stepBy, hr], by simp [Rust.stepBy, h2, hr], h3⟩
  | cons x l =>
    rw [hr] at h1 h2
    obtain ⟨a, rfl, ha⟩ : ∃ a, o = some a ∧ rd a = x := by simpa using h1
    obtain ⟨s', e', h4, h5⟩ := skip h (t.step_by.val - 1) s h3
    exact ⟨some a, ⟨s', t.step_by⟩, by simp [e, e'], by simp [Rust.stepBy, ha, hr], by simp [Rust.stepBy, h4, h2, hr], h5⟩

end Lib
