import Rust.RimeEarnedHost.Funs
import Rust.Std.Spec
/-! # Searches, and passes that drop items -/
noncomputable section
namespace Refine.RimeEarned.Hosting
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned ControlFlow
open List (Forall₂)
open Aeneas.Std.alloc.vec (Vec)
set_option linter.unusedSectionVars false
variable {T U β : Type} {R : T → U → Prop} {l : List T} {L : List U}
theorem rel_get (h : Forall₂ R l L) {i : ℕ} (hi : i < l.length) : R l[i] (L[i]'(h.length_eq ▸ hi)) := h.get hi _
theorem rel_get! [Inhabited U] (h : Forall₂ R l L) {i : ℕ} (hi : i < l.length) : R l[i] L[i]! := by
  rw [getElem!_pos L i (h.length_eq ▸ hi)]; exact rel_get h hi
theorem rel_set (h : Forall₂ R l L) (i : ℕ) {x X} (hx : R x X) : Forall₂ R (l.set i x) (L.set i X) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons a b ih => cases i; exacts [.cons hx b, .cons a (ih _)]
theorem rel_erase (h : Forall₂ R l L) (i : ℕ) : Forall₂ R (l.eraseIdx i) (L.eraseIdx i) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons a b ih => cases i; exacts [b, .cons a (ih _)]
theorem rel_concat (h : Forall₂ R l L) {x X} (hx : R x X) : Forall₂ R (l ++ [x]) (L ++ [X]) := List.rel_append h (.cons hx .nil)
theorem modify_eq [Inhabited U] (L : List U) (i : ℕ) (f : U → U) : L.modify i f = L.set i (f L[i]!) := by
  rw [List.modify_eq_set, List.getElem!_eq_getElem?_getD]
theorem find_get {Q : U → Bool} {i : ℕ} (h : L.findIdx? Q = some i) : ∃ hi : i < L.length, L.find? Q = some L[i] ∧ Q L[i] := by
  obtain ⟨hi, h1, h2⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨hi, List.find?_eq_some_iff_getElem.2 ⟨h1, i, hi, rfl, fun j hj => by simpa using h2 j hj⟩, h1⟩
theorem find_some [Inhabited U] {Q : U → Bool} {i : ℕ} (h : L.findIdx? Q = some i) : Q L[i]! ∧ i < L.length := by
  obtain ⟨hi, -, h1⟩ := find_get h
  exact ⟨getElem!_pos L i hi ▸ h1, hi⟩
theorem find_none {Q : U → Bool} (h : L.findIdx? Q = none) : L.find? Q = none :=
  List.find?_eq_none.2 fun x hx => by simp [List.findIdx?_eq_none_iff.1 h x hx]

/-- A loop that stops at the first item that passes Q, or at the end. -/
theorem find_loop (h : Forall₂ R l L) (Q : U → Bool) (out : Usize → β) (body : Usize → Result (ControlFlow Usize β))
    (hs : ∀ (a : Usize) (ha : a.val < l.length) X, R l[a.val] X →
      body a ⦃ r => if Q X then r = done (out a) else ∃ a', r = cont a' ∧ a'.val = a.val + 1 ⦄)
    (hd : ∀ a : Usize, a.val = l.length → body a = ok (done (out a))) :
    loop body 0#usize ⦃ r => ∃ a : Usize, r = out a ∧ a.val = L.findIdx Q ⦄ := by
  have e := h.length_eq
  refine loop.spec_decr_nat (fun a => l.length - a.val) (fun a => a.val ≤ L.findIdx Q) _ _ _ (fun a ha => ?_) (Nat.zero_le _)
  have := List.findIdx_le_length (p := Q) (xs := L)
  by_cases c : a.val < l.length
  · refine spec_mono (hs a c _ (rel_get h c)) fun r hr => ?_
    split at hr
    · next q =>
      subst hr
      refine ⟨a, rfl, le_antisymm ha (not_lt.1 fun k => ?_)⟩
      rw [List.not_of_lt_findIdx k] at q; cases q
    · next q =>
      obtain ⟨a', rfl, e'⟩ := hr
      refine ⟨?_, by omega⟩
      rw [e']
      refine lt_of_le_of_ne ha fun k => q ?_
      simpa [← k] using List.findIdx_getElem (p := Q) (xs := L) (w := by omega)
  · rw [hd a (by omega), spec_ok]
    exact ⟨a, rfl, by omega⟩
/-- The form in which the loop stops when the test passes. -/
theorem find_pos (h : Forall₂ R l L) (hl : l.length ≤ Usize.max) (Q : U → Bool) (out : Usize → β) (n : Usize) (hn : n.val = l.length)
    (idx : Usize → Result T) (hi : ∀ (a : Usize) (ha : a.val < l.length), idx a ⦃ x => x = l[a.val] ⦄) (test : T → Result Bool)
    (ht : ∀ x X, R x X → test x ⦃ b => b = Q X ⦄) : loop (fun a => if a < n then (do
      let x ← idx a; let b ← test x
      if b then ok (done (out a)) else do let a1 ← a + 1#usize; ok (cont a1)) else ok (done (out a))) 0#usize
      ⦃ r => ∃ a : Usize, r = out a ∧ a.val = L.findIdx Q ⦄ := by
  refine find_loop h Q out _ (fun a ha X hx => ?_) fun a ha => if_neg (by scalar_tac)
  rw [if_pos (by scalar_tac)]
  refine spec_bind (hi a ha) fun x e => spec_bind (ht _ _ (e ▸ hx)) fun b e' => ?_
  subst e'
  split
  · exact (spec_ok _).2 rfl
  · step as ⟨a1, e1⟩
    exact ⟨a1, rfl, by scalar_tac⟩
/-- The form in which the loop goes on while the test passes. -/
theorem find_neg (h : Forall₂ R l L) (hl : l.length ≤ Usize.max) (Q : U → Bool) (out : Usize → β) (n : Usize) (hn : n.val = l.length)
    (idx : Usize → Result T) (hi : ∀ (a : Usize) (ha : a.val < l.length), idx a ⦃ x => x = l[a.val] ⦄) (test : T → Result Bool)
    (ht : ∀ x X, R x X → test x ⦃ b => b = !Q X ⦄) : loop (fun a => if a < n then (do
      let x ← idx a; let b ← test x
      if b then do let a1 ← a + 1#usize; ok (cont a1) else ok (done (out a))) else ok (done (out a))) 0#usize
      ⦃ r => ∃ a : Usize, r = out a ∧ a.val = L.findIdx Q ⦄ := by
  refine find_loop h Q out _ (fun a ha X hx => ?_) fun a ha => if_neg (by scalar_tac)
  rw [if_pos (by scalar_tac)]
  refine spec_bind (hi a ha) fun x e => spec_bind (ht _ _ (e ▸ hx)) fun b e' => ?_
  subst e'
  cases Q X
  · rw [if_pos (by rfl)]
    step as ⟨a1, e1⟩
    exact ⟨a1, rfl, by scalar_tac⟩
  · exact (spec_ok _).2 rfl
theorem slice_at (s : Slice T) (a : Usize) (ha : a.val < s.val.length) : s.index_usize a ⦃ x => x = s.val[a.val] ⦄ := by step*
theorem vec_at (v : Vec T) (a : Usize) (ha : a.val < v.val.length) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice T) v a ⦃ x => x = v.val[a.val] ⦄ := by step*
theorem vec_mut (v : Vec T) (a : Usize) (ha : a.val < v.val.length) : ∃ back : T → Vec T,
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v a = ok (v.val[a.val], back) ∧ ∀ x, (back x).val = v.val.set a.val x := by
  obtain ⟨⟨x, back⟩, e, rfl, rfl⟩ := spec_imp_exists (Vec.index_mut_usize_spec v a ha)
  exact ⟨_, (Vec.index_mut_slice_index v a).trans e, fun x => by simp⟩
theorem vec_is (v : Vec T) (a : Usize) (ha : a.val < v.val.length) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice T) v a = ok v.val[a.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (vec_at v a ha); exact e

/-- The result of a search: the first place that passes Q, or a refusal. -/
def Found (L : List U) (Q : U → Bool) (r : core.result.Result Usize Abort) : Prop :=
  (∃ a : Usize, r = .Ok a ∧ L.findIdx? Q = some a.val) ∨ r = .Err .Refused ∧ L.findIdx? Q = none
variable [rime_earned.Ext]
theorem found_spec {Q : U → Bool} {a n : Usize} (ha : a.val = L.findIdx Q) (hn : n.val = L.length) : host.found a n ⦃ Found L Q ⦄ := by
  unfold host.found Found
  rw [List.findIdx?_eq_guard_findIdx_lt, ← ha, ← hn]
  split
  · exact (spec_ok _).2 (.inl ⟨a, rfl, by simp; scalar_tac⟩)
  · exact (spec_ok _).2 (.inr ⟨rfl, by simp; scalar_tac⟩)
theorem pass_spec (s : Slice T) (k a : Usize) (stays : Bool) (hk : k.val ≤ a.val) (ha : a.val < s.val.length) :
    host.pass s k a stays ⦃ k' s' => s'.val.length = s.val.length ∧ s'.val.drop (a.val + 1) = s.val.drop (a.val + 1) ∧ k'.val ≤ a.val + 1 ∧
      s'.val.take k'.val = s.val.take k.val ++ if stays then [s.val[a.val]] else [] ⦄ := by
  unfold host.pass
  have := s.property
  cases stays
  · exact (spec_ok _).2 ⟨rfl, rfl, by omega, by simp⟩
  rw [if_pos rfl, if_pos rfl]
  split
  · next c =>
    have c : k.val < a.val := by scalar_tac
    unfold core.slice.Slice.swap
    step*
    subst_vars
    refine ⟨by simp [*], ?_, by omega, ?_⟩
    · simp only [*, Slice.set_val_eq]
      rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
    · simp only [*, Slice.set_val_eq]
      rw [List.take_set_of_le (by omega), List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega)]
      rfl
  · next c =>
    have c : k.val = a.val := by scalar_tac
    step*
    refine ⟨by omega, ?_⟩
    simp only [*]
    rw [List.take_add_one, List.getElem?_eq_getElem ha]; rfl
/-- A pass that keeps the items which pass Q. -/
theorem keep_loop (v : Vec T) (h : Forall₂ R v.val L) (Q : U → Bool) (test : T → Result Bool) (ht : ∀ x X, R x X → test x ⦃ b => b = Q X ⦄)
    (body : Span × Vec T × Usize → Result (ControlFlow (Span × Vec T × Usize) (Vec T × Usize)))
    (hs : ∀ i it it' w k, nextOf it = ok (some i, it') → body (it, w, k) = do
      let x ← Vec.index (core.slice.index.SliceIndexUsizeSlice T) w i; let b ← test x
      let y ← host.pass w.slice k i b; ok (cont (it', ⟨y.2⟩, y.1)))
    (hd : ∀ it it' w k, nextOf it = ok (none, it') → body (it, w, k) = ok (done (w, k))) :
    loop body (⟨0#usize, v.len⟩, v, 0#usize) ⦃ w k => Forall₂ R (w.val.take k.val) (L.filter Q) ⦄ := by
  have e := h.length_eq
  refine index_loop body (fun n y => y.1.val.length = v.val.length ∧ y.1.val.drop n = v.val.drop n ∧ y.2.val ≤ n ∧
    Forall₂ R (y.1.val.take y.2.val) ((L.take n).filter Q)) _ _ _ _ (by simp) ⟨rfl, rfl, le_rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨w, k⟩ hi e' ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hi : i.val < v.val.length := by simpa using hi
    have hw : w.val[i.val] = v.val[i.val] := by
      have := congrArg (·[0]?) h2
      simpa [List.getElem?_eq_getElem, hi, h1] using this
    rw [hs i it it' w k e', vec_is w i (by omega), bind_tc_ok, hw]
    refine spec_bind (ht _ _ (rel_get h hi)) fun b hb => ?_
    refine spec_bind (pass_spec w.slice k i b h3 (h1 ▸ hi)) fun ⟨k', s'⟩ ⟨g1, g2, g3, g4⟩ => (spec_ok _).2 ⟨_, rfl, g1.trans h1, ?_, g3, ?_⟩
    · refine g2.trans ?_
      rw [← List.drop_drop, ← List.drop_drop]; exact congrArg _ h2
    · refine g4 ▸ ?_
      rw [List.take_add_one, List.getElem?_eq_getElem (e ▸ hi), List.filter_append]
      refine List.rel_append h4 ?_
      subst hb
      simp only [Option.toList_some, List.filter_cons, List.filter_nil]
      split
      exacts [.cons (hw ▸ rel_get h hi) .nil, .nil]
  · rintro it it' ⟨w, k⟩ e' ⟨-, -, -, h4⟩
    rw [hd it it' w k e', spec_ok]
    exact ⟨_, rfl, by simpa [e] using h4⟩
end Refine.RimeEarned.Hosting
