import Mathlib
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
/-! # Loops on ranges -/
namespace Refine.Moulin.Steer
open Rust
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow
variable {σ β T : Type}

abbrev Span := core.ops.range.Range Usize
theorem span_exit (body : Span × σ → Result (ControlFlow (Span × σ) β)) (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop)
    (it : Span) (s : σ) (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : I it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n → (core.iter.range.IteratorRange.next core.iter.range.StepUsize) it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => (∃ s', r = cont (it', s') ∧ I (i.val + 1) s') ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it s, (core.iter.range.IteratorRange.next core.iter.range.StepUsize) it = ok (none, it) → I n s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (it, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val)
    (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨hn, hle, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' s hi e h3) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨by rw [← h1, ← e2], by dsimp only; omega, by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
    · exact h
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ s e (by rwa [show n = it'.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h
theorem span_all (body : Span × σ → Result (ControlFlow (Span × σ) β)) (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop)
    (it : Span) (s : σ) (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : I it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n → (core.iter.range.IteratorRange.next core.iter.range.StepUsize) it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it s, (core.iter.range.IteratorRange.next core.iter.range.StepUsize) it = ok (none, it) → I n s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (it, s) ⦃ post ⦄ :=
  span_exit body n I post it s hn hle h0 (fun i it it' s h e hI => spec_mono (hs i it it' s h e hI) fun _ => .inl) hd
theorem span_scan (body : Span → Result (ControlFlow Span β)) (n : ℕ) (I : ℕ → Prop) (post : β → Prop)
    (it : Span) (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : I it.start.val)
    (hs : ∀ (i : Usize) it it', i.val < n → (core.iter.range.IteratorRange.next core.iter.range.StepUsize) it = ok (some i, it') → I i.val →
      body it ⦃ r => (r = cont it' ∧ I (i.val + 1)) ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it, (core.iter.range.IteratorRange.next core.iter.range.StepUsize) it = ok (none, it) → I n → body it ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body it ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.start.val)
    (fun x => x.end.val = n ∧ x.start.val ≤ n ∧ I x.start.val) _ _ _ ?_ ⟨hn, hle, h0⟩
  rintro it ⟨h1, h2, h3⟩
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' hi e h3) ?_
    rintro _ (⟨rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨by rw [← h1, ← e2], by omega, by rw [← e1] at h; exact h⟩, by omega⟩
    · exact h
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ e (by rwa [show n = it'.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

variable [Inhabited T]
theorem array_get {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun x hx => by
    rw [hx, getElem!_pos a.val i.val (by simpa using h)]
theorem slice_get (a : Slice T) (i : Usize) (h : i.val < a.val.length) :
    Slice.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec a i (by simpa using h)) fun x hx => by
    rw [hx, getElem!_pos a.val i.val (by simpa using h)]
theorem set_get (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with e
  · subst e; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem push_get (l : List T) (j : ℕ) (x : T) : (l ++ [x])[j]! = if j = l.length then x else l[j]! := by
  rcases lt_trichotomy j l.length with h | h | h
  · rw [if_neg h.ne]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
  · subst h; simp
  · rw [if_neg h.ne']; simp [show l.length ≤ j by omega, h]
theorem map_ofFn {γ : Type} {n : ℕ} (g : T → γ) (l : List T) (f : Fin n → γ) :
    l.map g = List.ofFn f ↔ l.length = n ∧ ∀ i : Fin n, g l[i.val]! = f i := by
  constructor
  · intro h
    have hl : l.length = n := by simpa using congrArg List.length h
    refine ⟨hl, fun i => ?_⟩
    have := congrArg (·[i.val]?) h
    simpa [hl, getElem!_pos l i.val (by omega)] using this
  · rintro ⟨rfl, h⟩
    exact List.ext_getElem (by simp) fun i h1 h2 => by
      rw [List.getElem_map, List.getElem_ofFn, ← h, getElem!_pos]
omit [Inhabited T] in
theorem clone_new (inst : core.clone.Clone T) :
    (core.clone.CloneallocvecVec inst).clone (alloc.vec.Vec.new T) = ok (alloc.vec.Vec.new T) := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := (alloc.vec.Vec.new T).slice)
    fun _ h => absurd h List.not_mem_nil)
  simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok]
end Refine.Moulin.Steer
