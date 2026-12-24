import Refine.ChainLocked.Proof.Base
import Refine.Freshet.Proof.Parts
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Maps
open Refine.RangeKeys (Wide)
open alloc.collections.btree.map (BTreeMap)
/-! # The count for a retirement -/

namespace Reads

instance : PCmp chain_locked.core.time.Duration.Insts.CoreCmpPartialOrdDuration := ⟨time_partial_cmp⟩
theorem opened_clone (o) : freshet.notarization.Opened.Insts.CoreCloneClone.clone o = ok o :=
  Refine.Freshet.constants.2.2.2.2.2.2.2.2.2.2.2.2.2 o
theorem known_clone (k) : notes.Known.Insts.CoreCloneClone.clone k = ok k := by
  simp [notes.Known.Insts.CoreCloneClone.clone, vec_clone, opened_clone]
theorem sat_sub (a b : U64) : lift (core.num.U64.saturating_sub a b) ⦃ r => r.val = a.val - b.val ⦄ := by
  simp only [lift, spec_ok, core.num.U64.saturating_sub, UScalar.saturating_sub]
  have := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at *
  rw [Nat.mod_eq_of_lt] <;> omega
theorem vfull {T} (v : alloc.vec.Vec T) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) v () = ok v.slice := by
  simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index]
theorem funOf_put {ty V W} (f : V → W) (m m' : BTreeMap (UScalar ty) V Global) (k v) (h : m'.items = Maps.put m.items k v) :
    funOf f m' = Function.update (funOf f m) k.val (some (f v)) := by
  funext c
  by_cases e : c = k.val <;> simp [funOf, h, look_put, e]

/-- The view lies two or more below and was noted a set time ago. -/
abbrev Aged (view now patience : ℕ) (y : ℕ × Ended) : Prop := y.1 + 2 ≤ view ∧ y.2.time + patience ≤ now
@[step] theorem aged_spec (e : notes.Ended) (h view : U64) (now patience) (hh : h.val < 2 ^ 61) (he : Soon e.at) (hp : Soon patience) :
    e.aged h view now patience ⦃ b => b = true ↔ Aged view.val now.nanos patience.nanos (h.val, endedOf e) ⦄ := by
  unfold notes.Ended.aged Aged endedOf
  unfold Soon at he hp
  step as ⟨i, hi⟩
  split
  · simp; scalar_tac
  · step with time_add_assign_spec as ⟨t, ht⟩
    · rw [most_eq]; omega
    step as ⟨b, hb⟩
    simp [hb, ht]; scalar_tac

theorem top_append (l : List ℕ) (a : ℕ) (h : ∀ b ∈ l, b ≤ a) : (l ++ [a]).foldr max 0 = a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.cons_append, List.foldr_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    exact max_eq_right (h x List.mem_cons_self)

variable {n : ℕ}
theorem low_append (l : List ℕ) (a b : ℕ) : (l ++ [a]).foldr min b = min (l.foldr min b) a := by
  induction l with
  | nil => simp [min_comm]
  | cons x l ih => rw [List.cons_append, List.foldr_cons, ih, List.foldr_cons, min_assoc]
/-- The newest aged view, and the lowest view that is not aged. -/
def Marks (view now patience : ℕ) (l : List (ℕ × Ended)) (a b : ℕ) : Prop :=
  a = ((l.filter (Aged view now patience ·)).map (·.1)).foldr max 0 ∧
    b = ((l.filter (¬ Aged view now patience ·)).map (·.1)).foldr min (2 ^ 64 - 1)
theorem lowest_end_spec (x : notes.Notes) (view now patience) (hr : Rises x.ended.items)
    (ht : ∀ y ∈ x.ended.items, y.1.val < 2 ^ 61 ∧ Soon y.2.at) (hp : Soon patience) : x.lowest_end view now patience ⦃ r =>
      ∃ a b, Marks view.val now.nanos patience.nanos (listOf endedOf x.ended) a b ∧ r.val = min a b ⦄ := by
  unfold notes.Notes.lowest_end notes.Notes.lowest_end_loop
  step as ⟨it, hit⟩
  refine spec_bind (Pₘ := fun r : U64 × U64 => Marks view.val now.nanos patience.nanos (listOf endedOf x.ended) r.1.val r.2.val) ?_ ?_
  swap
  · rintro ⟨a, b⟩ h
    simp only [uncurry_apply_pair]
    step as ⟨r, e⟩
    exact ⟨_, _, h, by rw [e]; simp [core.cmp.impls.OrdU64.min]; split <;> scalar_tac⟩
  refine yields_loop _ it.items (fun pre (r : U64 × U64) => Marks view.val now.nanos patience.nanos (entries endedOf pre) r.1.val r.2.val)
    _ ?_ ?_ (yields_iter it) [] _ rfl ⟨rfl, rfl⟩
  · rintro s s' ⟨a, b⟩ e hI
    simp only [notes.Notes.lowest_end_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hit] at hI; exact hI⟩
  · rintro pre ⟨k, v⟩ rest s s' ⟨a, c⟩ hall e ⟨ha, hc⟩
    rw [hit] at hall
    have hk := ht (k, v) (by simp [hall])
    simp only [notes.Notes.lowest_end_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with aged_spec v k view now patience hk.1 hk.2 hp as ⟨b, hb⟩
    have he : entries endedOf (pre ++ [(k, v)]) = entries endedOf pre ++ [(k.val, endedOf v)] := by simp [entries]
    dsimp only at ha hc
    split
    · have yes := hb.1 ‹_›
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_, ?_⟩) <;> rw [he, List.filter_append, List.filter_singleton]
      · rw [decide_eq_true yes, cond_true, List.map_append, List.map_singleton, top_append]
        intro d hd
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hy).1
        rw [hall] at hr
        exact le_of_lt ((List.pairwise_append.1 hr).2.2 z hz (k, v) List.mem_cons_self)
      · rw [decide_eq_false (not_not.2 yes), cond_false, List.append_nil]; exact hc
    · have no : ¬ Aged view.val now.nanos patience.nanos (k.val, endedOf v) := fun c => ‹¬ b = true› (hb.2 c)
      have next (w : U64) (hw : w.val = min c.val k.val) :
          Marks view.val now.nanos patience.nanos (entries endedOf (pre ++ [(k, v)])) a.val w.val := by
        refine ⟨?_, ?_⟩ <;> rw [he, List.filter_append, List.filter_singleton]
        · rw [decide_eq_false no, cond_false, List.append_nil]; exact ha
        · rw [decide_eq_true no, cond_true, List.map_append, List.map_singleton, low_append, ← hc, hw]
      split <;> exact (spec_ok _).2 (.inl ⟨_, rfl, next _ (by scalar_tac)⟩)

/-- The view has failed. -/
abbrev Failed (view now patience : ℕ) (y : ℕ × Ended) : Prop := 3 ≤ y.1 ∧ y.2.done = false ∧ Aged view now patience y
theorem failed_spec (hw : Wide) (x : notes.Notes) (least stop : U64) (view now patience) (hs : least.val ≤ stop.val)
    (hb : stop.val < 2 ^ 61) (hr : Rises x.ended.items) (ht : ∀ y ∈ x.ended.items, y.1.val < 2 ^ 61 ∧ Soon y.2.at)
    (hp : Soon patience) : x.failed least stop view now patience ⦃ a b =>
      let l := ((listOf endedOf x.ended).filter fun y => least.val ≤ y.1 ∧ y.1 ≤ stop.val).filter
        (Failed view.val now.nanos patience.nanos ·)
      a.val = l.length ∧ b.val = l.countP (·.2.skipped) ⦄ := by
  have hl : x.ended.items.length ≤ 2 ^ 61 := Rises.length_le hr fun y hy => (ht y hy).1
  unfold Wide at hw
  unfold notes.Notes.failed notes.Notes.failed_loop
  step as ⟨past, hpast⟩
  step with range_between_spec core.core.clone.CloneGlobal core.cmp.OrdU64 (chain_locked.core.borrow.Borrow.Blanket U64) core.cmp.OrdU64
    x.ended hr ⟨least, past⟩ (by simp only [key_scalar]; omega) as ⟨it, hit⟩
  have inside : it.items.Sublist x.ended.items := hit ▸ List.filter_sublist
  have row : entries endedOf it.items = (listOf endedOf x.ended).filter fun y => least.val ≤ y.1 ∧ y.1 ≤ stop.val := by
    rw [hit, listOf_eq, ← entries_filter endedOf _ fun k => decide (least.val ≤ k ∧ k ≤ stop.val)]
    exact congrArg _ (List.filter_congr fun y _ => by simp [hpast, Nat.lt_succ_iff])
  refine yields_loop _ it.items (fun pre (r : Usize × Usize) =>
    let l := (entries endedOf pre).filter (Failed view.val now.nanos patience.nanos ·)
    r.1.val = l.length ∧ r.2.val = l.countP (·.2.skipped)) _ ?_ ?_ (yields_mapRange it) [] _ rfl ⟨rfl, rfl⟩
  · rintro s s' ⟨a, b⟩ e hI
    simp only [notes.Notes.failed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [row] at hI; exact hI⟩
  · rintro pre ⟨k, v⟩ rest s s' ⟨a, b⟩ hall e ⟨ha, hb⟩
    have hk := ht (k, v) (inside.subset (by simp [hall]))
    have hpre : pre.length < 2 ^ 61 := by have := congrArg List.length hall; have := inside.length_le; simp at *; omega
    have h1 := List.length_filter_le (Failed view.val now.nanos patience.nanos ·) (entries endedOf pre)
    have h2 := List.countP_le_length (p := (·.2.skipped))
      (l := (entries endedOf pre).filter (Failed view.val now.nanos patience.nanos ·))
    rw [entries_length] at h1
    dsimp only at ha hb
    have he : entries endedOf (pre ++ [(k, v)]) = entries endedOf pre ++ [(k.val, endedOf v)] := by simp [entries]
    have no (h : ¬ Failed view.val now.nanos patience.nanos (k.val, endedOf v)) :
        (entries endedOf (pre ++ [(k, v)])).filter (Failed view.val now.nanos patience.nanos ·) =
          (entries endedOf pre).filter (Failed view.val now.nanos patience.nanos ·) := by
      rw [he, List.filter_append, List.filter_singleton, decide_eq_false h, cond_false, List.append_nil]
    simp only [notes.Notes.failed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · split
      · refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
        dsimp only; rw [no fun c => by simp_all [Failed, endedOf]]; exact ⟨ha, hb⟩
      · step with aged_spec v k view now patience hk.1 hk.2 hp as ⟨c, hc⟩
        split
        · have yes : Failed view.val now.nanos patience.nanos (k.val, endedOf v) :=
            ⟨by scalar_tac, by simp_all [endedOf], hc.1 ‹_›⟩
          step as ⟨a', ha'⟩
          simp only [lift, bind_tc_ok]
          generalize hi : core.convert.num.FromUsizeBool.from v.skipped = i
          have hi' : i.val = if v.skipped then 1 else 0 := by rw [← hi]; cases v.skipped <;> rfl
          step as ⟨b', hb'⟩
          · split at hi' <;> scalar_tac
          refine .inl ⟨_, rfl, ?_⟩
          dsimp only
          rw [he, List.filter_append, List.filter_singleton, decide_eq_true yes, cond_true, List.length_append, List.countP_append,
            ha', hb', ha, hb, hi']
          cases h : v.skipped <;> simp [endedOf, h]
        · refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
          dsimp only; rw [no fun d => ‹¬ c = true› (hc.2 d.2.2)]; exact ⟨ha, hb⟩
    · refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      dsimp only; rw [no fun c => by have := c.1; scalar_tac]; exact ⟨ha, hb⟩

theorem too_many_spec (hw : Wide) (f a b : Usize) (hf : f.val < 2 ^ 32) : notes.too_many f a b ⦃ r =>
    r = decide (f.val < a.val ∨ f.val + min (f.val + 1) (max 4 ((f.val + 1) / 2)) ≤ b.val) ⦄ := by
  unfold Wide at hw
  unfold notes.too_many
  split
  · simp; scalar_tac
  · step*

/-- The view is aged, and the row of m views that ends there holds too many failed views. -/
def Ends (m f view now patience : ℕ) (l : List (ℕ × Ended)) (z : ℕ × Ended) : Prop :=
  let failed := l.filter fun y => 3 ≤ y.1 ∧ z.1 < y.1 + m ∧ y.1 ≤ z.1 ∧ y.2.done = false ∧ Aged view now patience y
  Aged view now patience z ∧ (f < failed.countP (·.2.skipped) ∨ f + min (f + 1) (max 4 ((f + 1) / 2)) ≤ failed.length)
theorem stalled_spec (hw : Wide) (x : notes.Notes) (m f : Usize) (view now patience) (hm : 1 ≤ m.val) (hf : f.val < 2 ^ 32)
    (hr : Rises x.ended.items) (ht : ∀ y ∈ x.ended.items, y.1.val < 2 ^ 61 ∧ Soon y.2.at) (hp : Soon patience) :
    x.stalled m f view now patience ⦃ r => r = true ↔
      ∃ y ∈ listOf endedOf x.ended, Ends m.val f.val view.val now.nanos patience.nanos (listOf endedOf x.ended) y ⦄ := by
  unfold notes.Notes.stalled notes.Notes.stalled_loop
  step as ⟨it, hit⟩
  refine yields_loop _ it.items (fun pre (r : Bool) => r = true ↔ ∃ y ∈ entries endedOf pre,
    Ends m.val f.val view.val now.nanos patience.nanos (listOf endedOf x.ended) y) _ ?_ ?_ (yields_iter it) [] _ rfl (by simp [entries])
  · intro s s' st e hI
    simp only [notes.Notes.stalled_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hI, hit, listOf_eq]⟩
  · rintro pre ⟨k, v⟩ rest s s' st hall e hI
    rw [hit] at hall
    have hk := ht (k, v) (by simp [hall])
    have he : entries endedOf (pre ++ [(k, v)]) = entries endedOf pre ++ [(k.val, endedOf v)] := by simp [entries]
    simp only [notes.Notes.stalled_loop.body, e, bind_tc_ok]
    step with aged_spec v k view now patience hk.1 hk.2 hp as ⟨b, hb⟩
    simp only [he, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← hI]
    split
    · step as ⟨i, hi⟩
      have hi' : i.val = m.val := by rw [hi, usize_cast_u64]
      step as ⟨i1, hi1⟩
      step with sat_sub k i1 as ⟨i2, hi2⟩
      step with failed_spec hw x i2 k view now patience (by omega) hk.1 hr ht hp as ⟨a, c, ha, hc⟩
      split
      · exact (spec_ok _).2 (.inl ⟨_, rfl, iff_of_true rfl (.inl ‹_›)⟩)
      step with too_many_spec hw f c a hf as ⟨d, hd⟩
      refine .inl ⟨_, rfl, ?_⟩
      rw [List.filter_filter, List.filter_congr (q := fun y => 3 ≤ y.1 ∧ k.val < y.1 + m.val ∧ y.1 ≤ k.val ∧ y.2.done = false ∧
        Aged view.val now.nanos patience.nanos y) fun y _ => by
          rw [← Bool.decide_and, decide_eq_decide]
          exact ⟨fun ⟨⟨p, q⟩, r, s⟩ => ⟨p, by omega, s, q⟩, fun ⟨p, q, r, s⟩ => ⟨⟨p, s⟩, by omega, r⟩⟩] at ha hc
      rw [hd, ha, hc, decide_eq_true_iff, or_iff_right ‹¬ st = true›]
      exact (and_iff_right (hb.1 ‹_›)).symm
    · exact (spec_ok _).2 (.inl ⟨_, rfl, (or_iff_left fun c => ‹¬ b = true› (hb.2 c.1)).symm⟩)

end Reads
end Refine.ChainLocked
