import Refine.Frazil.Proof.Chained.At
import Refine.Frazil.Proof.Chained.Counts
/-! # The lists that start writes -/
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
variable [X : seed_engine.Ext] {w : ℕ}
/-- Entry w is the largest word. -/
structure Top (w : ℕ) (l : List Usize) : Prop where
  top : ∃ x ∈ l[w]?, Usize.max ≤ x.val
theorem raise_if (s : Slice Usize) (i t : Usize) : If (run.raise s i t) fun r =>
    (∀ w, Top w s.val → Top w r.val) ∧ ∃ x ∈ r.val[i.val]?, t.val ≤ x.val := by
  unfold run.raise
  by_cases h : i.val < s.val.length
  swap
  · exact If.intro fun _ e => by simp [Slice.index_usize, List.getElem?_eq_none (Nat.le_of_not_lt h)] at e
  refine If.next (If.of (Slice.index_usize_spec s i h)) ?_
  rintro _ rfl
  split
  · rename_i c
    refine (If.of (Slice.update_spec s i t h)).mono ?_
    rintro _ rfl
    refine ⟨fun w ⟨x, a, b⟩ => ?_, t, by simp [h], le_rfl⟩
    by_cases e : i.val = w
    · subst e
      obtain rfl : s.val[i.val] = x := by simpa [h] using a
      exfalso; scalar_tac
    · exact ⟨x, by simpa [List.getElem?_set_ne e] using a, b⟩
  · exact If.done ⟨fun _ => id, s.val[i.val], by simp [h], by scalar_tac⟩
theorem lent {v : alloc.vec.Vec Usize} (h : Top w v.val) : If (lift (alloc.vec.Vec.deref_mut v)) fun r =>
    Top w r.1.val ∧ ∀ u, Top w u.val → Top w (r.2 u).val := If.done ⟨h, fun _ => id⟩
theorem raised {s : Slice Usize} (h : Top w s.val) (i t) : If (run.raise s i t) fun r => Top w r.val := (raise_if s i t).mono fun _ e => e.1 w h
theorem top0_loop0 {x : alloc.vec.Vec Usize} (h : Top w x.val) (it a b c) : If (run.last_reads_loop0_loop0 it a x b c) fun r => Top w r.val := by
  unfold run.last_reads_loop0_loop0
  refine If.loop _ (fun s => Top w s.2.val) _ (fun s h => ?_) _ h
  unfold run.last_reads_loop0_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (with_reducible refine If.next (lent (w := w) (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption))) fun _ hh => ?_; obtain ⟨_, _⟩ := hh)
    | with_reducible refine If.next (raised (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (refine If.done ?_; apply_assumption -exfalso -symm; assumption)
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem top1_loop0 {x : alloc.vec.Vec Usize} (h : Top w x.val) (it a b) : If (run.last_reads_loop1_loop0 it x a b) fun r => Top w r.val := by
  unfold run.last_reads_loop1_loop0
  refine If.loop _ (fun s => Top w s.2.val) _ (fun s h => ?_) _ h
  unfold run.last_reads_loop1_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (with_reducible refine If.next (lent (w := w) (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption))) fun _ hh => ?_; obtain ⟨_, _⟩ := hh)
    | with_reducible refine If.next (raised (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (refine If.done ?_; apply_assumption -exfalso -symm; assumption)
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem top1_loop1 {x : alloc.vec.Vec Usize} (h : Top w x.val) (it a b) : If (run.last_reads_loop1_loop1 it a x b) fun r => Top w r.val := by
  unfold run.last_reads_loop1_loop1
  refine If.loop _ (fun s => Top w s.2.val) _ (fun s h => ?_) _ h
  unfold run.last_reads_loop1_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (with_reducible refine If.next (lent (w := w) (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption))) fun _ hh => ?_; obtain ⟨_, _⟩ := hh)
    | with_reducible refine If.next (raised (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (refine If.done ?_; apply_assumption -exfalso -symm; assumption)
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem top1 {x : alloc.vec.Vec Usize} (h : Top w x.val) (it a b c) : If (run.last_reads_loop1 it a b x c) fun r => Top w r.val := by
  unfold run.last_reads_loop1
  refine If.loop _ (fun s => Top w s.2.val) _ (fun s h => ?_) _ h
  unfold run.last_reads_loop1.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact top1_loop0 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) .. | with_reducible refine If.next (top1_loop0 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | with_reducible exact top1_loop1 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) .. | with_reducible refine If.next (top1_loop1 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (with_reducible refine If.next (lent (w := w) (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption))) fun _ hh => ?_; obtain ⟨_, _⟩ := hh)
    | with_reducible refine If.next (raised (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (refine If.done ?_; apply_assumption -exfalso -symm; assumption)
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem top2_loop0 {x : alloc.vec.Vec Usize} (h : Top w x.val) (it a b) : If (run.last_reads_loop2_loop0 it a x b) fun r => Top w r.val := by
  unfold run.last_reads_loop2_loop0
  refine If.loop _ (fun s => Top w s.2.val) _ (fun s h => ?_) _ h
  unfold run.last_reads_loop2_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (with_reducible refine If.next (lent (w := w) (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption))) fun _ hh => ?_; obtain ⟨_, _⟩ := hh)
    | with_reducible refine If.next (raised (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (refine If.done ?_; apply_assumption -exfalso -symm; assumption)
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem top2 {x : alloc.vec.Vec Usize} (h : Top w x.val) (it a) : If (run.last_reads_loop2 it a x) fun r => Top w r.val := by
  unfold run.last_reads_loop2
  refine If.loop _ (fun s => Top w s.2.val) _ (fun s h => ?_) _ h
  unfold run.last_reads_loop2.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact top2_loop0 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) .. | with_reducible refine If.next (top2_loop0 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (with_reducible refine If.next (lent (w := w) (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption))) fun _ hh => ?_; obtain ⟨_, _⟩ := hh)
    | with_reducible refine If.next (raised (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (refine If.done ?_; apply_assumption -exfalso -symm; assumption)
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem top3_loop0 {x : alloc.vec.Vec Usize} (h : Top w x.val) (it a b c) : If (run.last_reads_loop3_loop0 it a x b c) fun r => Top w r.1.val := by
  unfold run.last_reads_loop3_loop0
  refine If.loop _ (fun s => Top w s.2.val) _ (fun s h => ?_) _ h
  unfold run.last_reads_loop3_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (with_reducible refine If.next (lent (w := w) (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption))) fun _ hh => ?_; obtain ⟨_, _⟩ := hh)
    | with_reducible refine If.next (raised (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (refine If.done ?_; apply_assumption -exfalso -symm; assumption)
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem top3 {x : alloc.vec.Vec Usize} (h : Top w x.val) (it a b) : If (run.last_reads_loop3 it a x b) fun r => Top w r.1.val := by
  unfold run.last_reads_loop3
  refine If.loop _ (fun s => Top w s.2.1.val) _ (fun s h => ?_) _ h
  unfold run.last_reads_loop3.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact top3_loop0 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) .. | with_reducible refine If.next (top3_loop0 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (with_reducible refine If.next (lent (w := w) (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption))) fun _ hh => ?_; obtain ⟨_, _⟩ := hh)
    | with_reducible refine If.next (raised (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (refine If.done ?_; apply_assumption -exfalso -symm; assumption)
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem top4_loop0 {x : alloc.vec.Vec Usize} (h : Top w x.val) (it a b c) : If (run.last_reads_loop4_loop0 it x a b c) fun r => Top w r.val := by
  unfold run.last_reads_loop4_loop0
  refine If.loop _ (fun s => Top w s.2.val) _ (fun s h => ?_) _ h
  unfold run.last_reads_loop4_loop0.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | (with_reducible refine If.next (lent (w := w) (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption))) fun _ hh => ?_; obtain ⟨_, _⟩ := hh)
    | with_reducible refine If.next (raised (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (refine If.done ?_; apply_assumption -exfalso -symm; assumption)
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
theorem top4 {x : alloc.vec.Vec Usize} (h : Top w x.val) (it a b) : If (run.last_reads_loop4 it x a b) fun r => Top w r.val := by
  unfold run.last_reads_loop4
  refine If.loop _ (fun s => Top w s.2.val) _ (fun s h => ?_) _ h
  unfold run.last_reads_loop4.body
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact top4_loop0 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) .. | with_reducible refine If.next (top4_loop0 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (with_reducible refine If.next (lent (w := w) (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption))) fun _ hh => ?_; obtain ⟨_, _⟩ := hh)
    | with_reducible refine If.next (raised (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (refine If.done ?_; apply_assumption -exfalso -symm; assumption)
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
/-- A wire that is no bit, or an output. -/
def Lasts (v : alloc.vec.Vec program.Node) (w : ℕ) : Prop := ∃ x ∈ v.val[w]?, x.ring ≠ .Bit ∨ x.output = true
theorem ring_eq (a : program.Ring) : If (program.Ring.Insts.CoreCmpPartialEqRing.eq a .Bit) fun b => b = true → a = .Bit := by
  cases a <;> exact If.intro fun _ e => by
    simp_all [program.Ring.Insts.CoreCmpPartialEqRing.eq, read_discriminant, program.Ring.read_discriminant]
theorem top0 {v} (l : Lasts v w) (x : alloc.vec.Vec Usize) : If (run.last_reads_loop0 ⟨0#usize, alloc.vec.Vec.len v⟩ v x) fun r => Top w r.val := by
  obtain ⟨y, hy, l⟩ := l
  have lt : w < v.val.length := (List.getElem?_eq_some_iff.1 hy).1
  unfold run.last_reads_loop0
  refine If.loop _ (fun s => s.1.end.val = v.val.length ∧ (w < s.1.start.val → Top w s.2.val)) _ (fun ⟨it, x⟩ h => ?_) _ ⟨by simp, by simp⟩
  unfold run.last_reads_loop0.body
  dsimp only at h ⊢
  refine If.next (range_if _) ?_
  rintro ⟨o, it'⟩ ⟨t, e⟩
  dsimp only at t e
  split at t <;> obtain ⟨rfl, t⟩ := t
  swap
  · exact If.done (h.2 (by omega))
  refine If.skip fun _ => If.skip fun _ => If.next (P := fun u => w < it.start.val → Top w u.val)
    (If.intro fun _ q c => (top0_loop0 (h.2 c) ..).out q) fun u hu => If.next (idx ..) fun n hn => If.next (ring_eq _) fun b hb =>
    If.next (P := fun o => it.start.val = w → Usize.max ≤ o.val) ?_ fun o ho => If.first (If.next (raise_if ..) fun s hs => If.done ⟨e ▸ h.1, fun c => ?_⟩)
  · have top : If (ok core.num.Usize.MAX) fun o => it.start.val = w → Usize.max ≤ o.val := If.done fun _ => by simp
    split
    swap
    · exact top
    refine If.next (idx ..) fun n2 h2 => ?_
    split
    · exact top
    · refine If.skip fun _ => If.done fun c => ?_
      rw [c] at hn h2
      cases hn.symm.trans hy; cases h2.symm.trans hy
      exact (l.elim (· (hb ‹_›)) ‹_›).elim
  · by_cases q : it.start.val = w
    · obtain ⟨z, a, d⟩ := hs.2
      exact ⟨z, q ▸ a, (ho q).trans d⟩
    · exact hs.1 w (hu (by dsimp only at c; omega))
theorem last_if {G : program.Plan} (l : Lasts G.nodes w) : If (run.last_reads G) fun r => Top w r.val := by
  unfold run.last_reads
  refine If.skip fun _ => If.next (top0 l _) fun _ _ => ?_
  repeat' first
    | exact If.done (by assumption) | exact If.done trivial | exact If.fails
    | with_reducible refine If.first ?_ | with_reducible refine If.assoc ?_
    | with_reducible exact top1 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) .. | with_reducible refine If.next (top1 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | with_reducible exact top2 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) .. | with_reducible refine If.next (top2 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | with_reducible exact top3 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) .. | with_reducible refine If.next (top3 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | with_reducible exact top4 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) .. | with_reducible refine If.next (top4 (by with_unfolding_all first | assumption | (apply_assumption -exfalso -symm; assumption)) ..) fun _ _ => ?_
    | (refine If.pair fun _ _ e => ?_; cases e) | with_reducible refine If.pair fun _ _ _ => ?_
    | (with_reducible refine If.pairs fun _ _ e => ?_; cases e) | with_reducible refine If.branch (fun _ => ?_) fun _ => ?_
    | (refine If.cases fun K e => ?_; (split <;> subst e)) | dsimp only | refine If.skip fun _ => ?_ | split
/-- All numbers in the lists meet p. -/
def Each (p : Usize → Prop) (v : alloc.vec.Vec (alloc.vec.Vec Usize)) : Prop := ∀ l ∈ v.val, ∀ w ∈ l.val, p w
theorem pushed {a l : alloc.vec.Vec Usize} {i} (e : alloc.vec.Vec.push a i = ok l) : l.val = a.val ++ [i] := by
  unfold alloc.vec.Vec.push at e
  dsimp only at e
  split at e
  · cases ok_eq e; simp
  · simp at e
theorem push_each {p} {v : alloc.vec.Vec (alloc.vec.Vec Usize)} (h : Each p v) {i : Usize} (hi : p i) (t : Usize) :
    If (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Usize)) v t) fun r =>
      If (alloc.vec.Vec.push r.1 i) fun b => Each p (r.2 b) := (idx_mut ..).mono fun ⟨a, back⟩ ⟨e, hb⟩ => If.intro fun b eb l hl w hw => by
  erw [hb] at hl
  rcases List.mem_or_eq_of_mem_set hl with hl | rfl
  · exact h l hl w hw
  · rw [pushed eb] at hw
    exact (List.mem_append.1 hw).elim (h a (List.mem_of_getElem? e) w) fun q => List.eq_of_mem_singleton q ▸ hi
def Summed (v : alloc.vec.Vec program.Node) (w : Usize) : Prop := ∀ x ∈ v.val[w.val]?, x.op ≠ .Given ∧ x.op ≠ .Shown
def Early (last : alloc.vec.Vec Usize) (rounds w : Usize) : Prop := ∃ x ∈ last.val[w.val]?, x.val ≤ rounds.val
theorem lists_if {v last rounds a b} (h : Each (Summed v) a ∧ Each (Early last rounds) b) (it g) :
    If (run.Run.begin_loop1 it v last rounds a b g) fun r => Each (Summed v) r.1 ∧ Each (Early last rounds) r.2.1 := by
  unfold run.Run.begin_loop1
  refine If.loop _ (fun s => Each (Summed v) s.2.1 ∧ Each (Early last rounds) s.2.2.1) _ (fun ⟨_, a, b, _⟩ h => ?_) _ h
  unfold run.Run.begin_loop1.body
  dsimp only at h ⊢
  refine If.skip fun ⟨o, _⟩ => ?_
  rcases o with _ | i
  · exact If.done h
  refine If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => If.next (P := Each (Summed v)) ?_ fun a' ha => If.next (idx ..) fun x hx => ?_
  · split
    swap
    · exact If.done h.1
    refine If.next (idx ..) fun n hn => If.next (P := fun c => c = false → n.op ≠ .Given ∧ n.op ≠ .Shown) ?_ fun c hc => ?_
    · split <;> exact If.done (by simp_all)
    · split
      · exact If.done h.1
      · exact If.next (push_each h.1 (fun y hy => by cases hn.symm.trans hy; exact hc (by simpa using ‹¬ c = true›)) _) fun ⟨_, _⟩ t =>
          If.next t fun _ => If.done
  · split
    · exact If.skip fun _ => If.next (push_each h.2 ⟨x, hx, by scalar_tac⟩ _) fun ⟨_, _⟩ t => If.next t fun _ t => If.done ⟨ha, t⟩
    · exact If.done ⟨ha, h.2⟩
theorem none_each {p} (n : Usize) : If (alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize) (alloc.vec.Vec.new Usize) n) (Each p) := by
  refine (If.of (alloc.vec.from_elem_spec _ _ n (by
    obtain ⟨u, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := (alloc.vec.Vec.new Usize).slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]))).mono fun v e l hl w hw => ?_
  rw [e.1] at hl
  rw [List.eq_of_mem_replicate hl] at hw
  simp at hw
theorem start_tabled (k s q b G) : If (run.Run.start k s q b G) fun y => ∀ r out, y = .Ok (r, out) → Tabled r := by
  have empty (i st kept w) : If (run.Run.empty k i G st kept w) fun r => r.plan = G := by
    unfold run.Run.empty
    exact If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => If.done rfl
  unfold run.Run.start run.Run.begin
  refine If.skip fun _ => If.skip fun _ => ?_
  split
  all_goals
    refine If.skip fun _ => If.skip fun _ => ?_
    split
    swap
    · exact (passed_on _).mono (by rintro _ ⟨_, rfl⟩ _ _ e; cases e)
    iterate 3 refine If.skip fun _ => ?_
    split
    · exact If.done fun _ _ e => by cases e
    refine If.skip fun _ => ?_
    split
    swap
    · exact If.done fun _ _ e => by cases e
    split
    swap
    · exact If.done fun _ _ e => by cases e
    iterate 7 refine If.skip fun _ => ?_
    refine If.skip fun ⟨_, _⟩ => If.skip fun _ => If.bind fun last el => If.skip fun rounds => If.bind fun i ei => ?_
    have lt : rounds.val < Usize.max := by
      have := @UScalar.add_equiv _ rounds 1#usize
      rw [ei] at this
      have := this.2.1; scalar_tac
    refine If.next (none_each (p := Summed G.nodes) _) fun _ h1 => If.skip fun _ => If.next (none_each (p := Early last rounds) _) fun _ h2 =>
      If.next (lists_if ⟨h1, h2⟩ ..) fun ⟨_, _, _⟩ t => ?_
    iterate 4 refine If.skip fun _ => ?_
    refine If.next (empty ..) fun _ e => If.done ?_
    rintro _ _ ⟨⟩
    refine ⟨e ▸ t.1, fun l hl w hw x hx => ?_⟩
    by_contra c
    obtain ⟨y, a, d⟩ := t.2 l hl w hw
    obtain ⟨z, a', d'⟩ := ((last_if ⟨x, e ▸ hx, by by_contra n; push Not at n; exact c ⟨n.1, by simpa using n.2⟩⟩).out el).top
    cases a.symm.trans a'
    omega

end Refine.Frazil.Chained
