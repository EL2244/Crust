import Refine.ChainLocked.Proof.Notes.Count
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Maps
open Refine.RangeKeys (Wide)
open alloc.collections.btree.map (BTreeMap)
/-! # What the voter reads -/

namespace Reads
variable {n : ℕ}
theorem entry_spec' (x : notes.Notes) (view now) (h : NotesGood n x) (hn : Soon now) :
    x.entry view now ⦃ e => endedOf e = (notesOf x).entry view.val now.nanos ∧ Soon e.at ⦄ := by
  unfold notes.Notes.entry
  have := h.ended
  step as ⟨o, ho⟩
  simp only [Notes.entry, notesOf, listOf_eq, look_entries]
  cases o with
  | none => simp at ho; simp [← ho, endedOf, hn]
  | some e => simp at ho; simp [← ho]; exact (h.times _ (mem_of_look (k := view) ho.symm)).2

theorem put_good {x : notes.Notes} (h : NotesGood n x) {view : U64} (hv : view.val < 2 ^ 61) {e : notes.Ended} (he : Soon e.at) :
    Rises (Maps.put x.ended.items view e) ∧ ∀ y ∈ Maps.put x.ended.items view e, y.1.val < 2 ^ 61 ∧ Soon y.2.at :=
  ⟨h.ended.put _ _, fun y hy => (mem_put.1 hy).elim (fun c => c ▸ ⟨hv, he⟩) fun c => h.times y c.1⟩

/-- The count after the entry of the view is written. -/
theorem counts_spec (hw : Wide) (x : notes.Notes) (h : NotesGood n x) (m f : Usize) (view : U64) (now patience) (e : notes.Ended)
    (hm : 1 ≤ m.val) (hf : f.val < 2 ^ 32) (hv : view.val < 2 ^ 61) (hp : Soon patience) (he : Soon e.at) (skips : Bool)
    (hx : endedOf e = { (notesOf x).entry view.val now.nanos with
      skipped := ((notesOf x).entry view.val now.nanos).skipped || skips }) :
    (do let (_, bm) ← BTreeMap.insert core.core.clone.CloneGlobal core.cmp.OrdU64 x.ended view e
        let c ← notes.Notes.stalled { x with ended := bm } m f view now patience
        let newest ← notes.Notes.lowest_end { x with ended := bm } view now patience
        let i ← lift (UScalar.cast .U64 m)
        let i1 ← i - 1#u64
        let i2 ← lift (core.num.U64.saturating_sub newest i1)
        let bm1 ← maps.keep bm i2 none
        ok (c, { x with ended := bm1 })) ⦃ b y =>
      (b, notesOf y) = (notesOf x).votesIn m.val f.val view.val skips now.nanos patience.nanos ∧ NotesGood n y ⦄ := by
  have := h.ended
  have hg := put_good h hv he
  step as ⟨_, bm, _, hbm⟩
  rw [← hbm] at hg
  have hl : bm.items.length ≤ Usize.max := (Rises.length_le hg.1 fun y hy => (hg.2 y hy).1).trans (by unfold Wide at hw; omega)
  step with stalled_spec hw { x with ended := bm } m f view now patience hm hf hg.1 hg.2 hp as ⟨c, hc⟩
  step with lowest_end_spec { x with ended := bm } view now patience hg.1 hg.2 hp as ⟨a, b, w, hm', hw'⟩
  rw [hm'.1, hm'.2] at hw'
  step as ⟨i, hi⟩
  have hi' : i.val = m.val := by rw [hi, usize_cast_u64]
  step as ⟨i1, hi1⟩
  step with sat_sub w i1 as ⟨i2, hi2⟩
  have hi2' : i2.val = w.val - (m.val - 1) := by rw [hi2, ← hi', hi1]
  step with keep_spec bm i2 none hg.1 hl as ⟨bm1, h1⟩
  have g1 : Rises bm1.items ∧ ∀ y ∈ bm1.items, y.1.val < 2 ^ 61 ∧ Soon y.2.at :=
    h1 ▸ ⟨hg.1.filter _, fun y hy => hg.2 y (List.mem_of_mem_filter hy)⟩
  refine ⟨?_, h.opened, h.known, g1.1, g1.2⟩
  have e0 : listOf endedOf bm = Maps.put (notesOf x).ended view.val (endedOf e) := by rw [listOf_eq, hbm, entries_put]; rfl
  have e1 : listOf endedOf bm1 = (listOf endedOf bm).filter fun y => w.val < y.1 + m.val := by
    rw [listOf_eq, listOf_eq, h1, ← entries_filter endedOf bm.items fun k => decide (w.val < k + m.val)]
    congr 1
    refine List.filter_congr fun y _ => ?_
    simp [Inside, hi2']; omega
  rw [e0, hx] at hw' e1 hc
  rw [hw'] at e1
  simp only [Notes.votesIn, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hc
  · simp only [notesOf, Notes.mk.injEq, true_and] at e1 ⊢
    rw [e1]
end Reads
open Reads

theorem reads : Reads := fun hw n => ⟨by
  unfold notes.Notes.new
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [notesOf, listOf, ha, hb]
  funext k; simp [funOf, ha], fun x view h => by
  have ho := h.opened
  refine ⟨?_, fun M => ?_, fun hv => ⟨fun k hk => ?_, fun now hn => ⟨?_, fun m f skips patience hm hf hp => ?_⟩⟩⟩
  · unfold notes.Notes.impl.opened
    step as ⟨o, e⟩
    cases o with
    | none => simp at e; simp [notesOf, funOf, ← e]
    | some k =>
      simp at e
      simp [known_clone, notesOf, funOf, ← e]
      exact (h.known _ (mem_of_look (k := view) e.symm)).2
  · unfold notes.Notes.opened_on
    step as ⟨o, e⟩
    cases o with
    | none => simp at e; simp [notesOf, Notes.openedOn, funOf, ← e]
    | some k =>
      simp at e
      have := (h.known _ (mem_of_look (k := view) e.symm)).2
      simp only [branch_some, bind_tc_ok]
      simp only [vfull, slice_eq, bind_tc_ok]
      rw [show k.message.slice.val = k.message.val from rfl]
      by_cases c : k.message.val = M.val <;>
        simp_all [vec_clone, opened_clone, notesOf, Notes.openedOn, funOf, ← e, knownOf, pairOf, Option.filter]
  · unfold notes.Notes.open
    step as ⟨e, back, he, hb, _⟩
    step as ⟨r, back', hr, hb'⟩
    have : (back (back' r)).items = Maps.put x.opened.items view r := by rw [hb', he, hb]
    refine ⟨?_, this ▸ ho.put _ _, fun y hy => ?_, h.ended, h.times⟩
    · simp only [notesOf, Notes.open]
      rw [funOf_put knownOf _ _ _ _ this, hr, he]
      simp only [funOf, key_scalar]
      cases look x.opened.items view.val <;> rfl
    · rcases mem_put.1 (this ▸ hy) with c | c
      · subst c
        refine ⟨hv, ?_⟩
        rw [hr, he]
        cases c : look x.opened.items (key view) with
        | none => exact hk
        | some k' => exact (h.known _ (mem_of_look c)).2
      · exact h.known y c.1
  · unfold notes.Notes.settle
    have := h.ended
    step with entry_spec' x view now h hn as ⟨e, he, hs⟩
    have hg := put_good h hv (e := { e with done := true }) hs
    step as ⟨_, bm, _, hbm⟩
    step with keep_spec x.opened view none ho as ⟨bm1, h1⟩
    · exact (Rises.length_le ho fun y hy => (h.known y hy).1).trans (by unfold Wide at hw; omega)
    refine ⟨?_, h1 ▸ ho.filter _, fun y hy => h.known y (List.mem_of_mem_filter (h1 ▸ hy)), hbm ▸ hg.1, hbm ▸ hg.2⟩
    simp only [notesOf, Notes.settle, Notes.mk.injEq] at he ⊢
    refine ⟨funext fun k => ?_, by rw [listOf_eq, hbm, entries_put, ← he]; rfl⟩
    have := look_filter (Inside view none) x.opened.items k
    simp only [key_scalar] at this
    rw [funOf, h1, this]
    by_cases c : k < view.val <;> simp [Inside, c, funOf, not_le.2, not_lt.1]
  · unfold notes.Notes.votes_in
    step with entry_spec' x view now h hn as ⟨e, he, hs⟩
    split
    · exact counts_spec hw x h m f view now patience e hm hf hv hp hs skips (by rw [← he]; simp [endedOf, ‹e.skipped = true›])
    · exact counts_spec hw x h m f view now patience { e with skipped := skips } hm hf hv hp hs skips
        (by rw [← he]; simp [endedOf, Bool.eq_false_iff.2 ‹¬ e.skipped = true›])⟩

end Refine.ChainLocked
