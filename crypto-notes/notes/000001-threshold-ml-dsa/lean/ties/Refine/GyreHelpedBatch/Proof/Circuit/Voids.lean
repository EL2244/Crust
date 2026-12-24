import Refine.GyreHelpedBatch.Proof.Circuit.Stays
/-! # Void lanes stay void, false results void lanes, and outputs leave once -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
open Aeneas.Std.WP

/-- Each lane that is void in `u` is void in `v`. -/
def Rises (u v : alloc.vec.Vec Bool) : Prop := ∀ s : ℕ, u.val[s]? = some true → v.val[s]? = some true
variable {u v : alloc.vec.Vec Bool} {a x : circuit.Attempts}
theorem mark (v : alloc.vec.Vec Bool) (i : Usize) : If (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v i)
    fun r => Rises v (r.2 true) ∧ (r.2 true).val[i.val]? = some true := by
  by_cases h : i.val < v.val.length
  · refine (If.of (vset v i h)).mono fun ⟨_, back⟩ e => ⟨fun s hs => ?_, ?_⟩
    · rw [show (back true).val = _ from e true, List.getElem?_set]
      split_ifs <;> simp_all
    · rw [show (back true).val = _ from e true, List.getElem?_set_self h]
  · have : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v i = fail .arrayOutOfBounds := by
      rw [alloc.vec.Vec.index_mut_slice_index]
      simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, List.getElem?_eq_none (not_lt.1 h)]
    rw [this]; exact If.fails
theorem marks (h : Rises u v) (i : Usize) : If (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v i)
    fun r => Rises u (r.2 true) := (mark v i).mono fun _ e s hs => e.1 s (h s hs)
theorem maybe (h : Rises u v) (c : Prop) [Decidable c] (i : Usize) : If (if c then do
    let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v i
    ok (back true) else ok v) (Rises u) := by
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (marks (by assumption) _) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem maybe' (h : Rises u v) (c : Prop) [Decidable c] (m : Result Usize) : If (if c then do
    let i ← m
    let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v i
    ok (back true) else ok v) (Rises u) := by
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (marks (by assumption) _) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem ro0 (h : Rises u v) (it k o w) : If (circuit.Attempts.roots_loop0 it k o v w) fun r => Rises u r.1 := by
  unfold circuit.Attempts.roots_loop0
  refine If.loop _ (fun s => Rises u s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.roots_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (marks (by assumption) _) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem cr0 (h : Rises u v) (it k o w) : If (circuit.Attempts.cube_roots_loop0 it k o v w) fun r => Rises u r.1 := by
  unfold circuit.Attempts.cube_roots_loop0
  refine If.loop _ (fun s => Rises u s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.cube_roots_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (marks (by assumption) _) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem ch0 (h : Rises u v) (it k o w) : If (circuit.Attempts.choose_loop0 it k o v w) fun r => Rises u r.1 := by
  unfold circuit.Attempts.choose_loop0
  refine If.loop _ (fun s => Rises u s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.choose_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next (maybe' (by assumption) _ _) fun _ _ => ?_
    | refine If.next2 (marks (by assumption) _) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem ch1 (h : Rises u v) (it k p p' w) : If (circuit.Attempts.choose_loop1 it k p p' v w) fun r => Rises u r.2.2 := by
  unfold circuit.Attempts.choose_loop1
  refine If.loop _ (fun s => Rises u s.2.2.2) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.choose_loop1.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (marks (by assumption) _) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem ca1 (h : Rises u v) (it k o d ρ g j b) : If (circuit.Attempts.characters_loop0_loop0 it k o d ρ v g j b) fun r => Rises u r.2 := by
  unfold circuit.Attempts.characters_loop0_loop0
  refine If.loop _ (fun s => Rises u s.2.2) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.characters_loop0_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next (maybe (by assumption) _ _) fun _ _ => ?_
    | refine If.next2 (marks (by assumption) _) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem ca0 (h : Rises u v) (it w k o d e ρ g) : If (circuit.Attempts.characters_loop0 it w k o d e ρ v g) fun r => Rises u r.2.2 := by
  unfold circuit.Attempts.characters_loop0
  refine If.loop _ (fun s => Rises u s.2.2.2) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.characters_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (ca1 (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (marks (by assumption) _) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem voided (h : Stays a x) {v} (h' : Rises a.void v) : Stays a { x with void := v } := ⟨h.1, h.2.1, h'⟩
theorem stays_roots (h : Stays a x) : If x.roots (Stays a) := by
  unfold circuit.Attempts.roots
  refine .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .next2 (ro0 h.2.2 ..) fun _ _ e => ?_
  have := voided h e
  repeat' first
    | exact If.done (by assumption)
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_cube_roots (h : Stays a x) : If x.cube_roots (Stays a) := by
  unfold circuit.Attempts.cube_roots
  refine .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .next2 (cr0 h.2.2 ..) fun _ _ e => ?_
  have := voided h e
  repeat' first
    | exact If.done (by assumption)
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_choose (h : Stays a x) : If x.choose (Stays a) := by
  unfold circuit.Attempts.choose
  refine .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .next2 (ch0 h.2.2 ..) fun _ _ e =>
    .next (ch1 e ..) fun ⟨_, _, _⟩ e => ?_
  have := voided h e
  repeat' first
    | exact If.done (by assumption)
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_characters (h : Stays a x) (g) : If (x.characters g) (Stays a) := by
  unfold circuit.Attempts.characters
  exact .next (ca0 h.2.2 ..) fun ⟨_, _, _⟩ e => .done (voided h e)
theorem stays_settle (h : Stays a x) : If x.settle (Stays a) := by
  unfold circuit.Attempts.settle
  split
  · exact .next (stays_roots h) fun _ h => .skip fun _ => .done h
  split
  · exact .next (stays_cube_roots h) fun _ h => .skip fun _ => .done h
  split
  · exact .next (stays_choose h) fun _ h => .skip fun _ => .done h
  split
  · exact .skip fun _ => .skip fun _ => .skip fun _ => .done h
  refine .next (P := Stays a) ?_ fun _ h => .skip fun _ => .done h
  repeat' first
    | exact If.done h
    | exact stays_characters h _
    | refine If.skip fun _ => ?_
    | split
theorem stays_ask (h : Stays a x) (f) : If (attempts.ask x f) fun r => Stays a r.2.1 := by
  show If (circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop x f _) _
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop
  refine If.loop _ (fun s => Stays a s.1) _ ?_ _ h
  rintro ⟨y, f, v⟩ h
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next (stays_build (a := a) (by assumption) _) fun ⟨_, _, _⟩ _ => ?_
    | refine If.next (stays_settle (a := a) (by assumption)) fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split

/-! ## Results in -/
/-- A loop on the range from 0 to `n`, with `I k` before the turn `k`. -/
theorem If.range {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop) (n : Usize) (s : σ)
    (h0 : I 0 s) (hs : ∀ (i : Usize) it it' s, nextOf it = ok (some i, it') → I i.val s →
      If (body (it, s)) fun r => ∃ s', r = .cont (it', s') ∧ I (i.val + 1) s')
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I n.val s → If (body (it, s)) fun r => ∃ y, r = .done y ∧ post y) :
    If (Std.loop body (⟨0#usize, n⟩, s)) post := by
  refine If.loop _ (fun z => z.1.end = n ∧ z.1.start.val ≤ n.val ∧ I z.1.start.val z.2) _ ?_ _ ⟨rfl, by simp, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h3, h4⟩
  dsimp only at h1 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine (hs _ it it' s e h4).mono ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨e2, by dsimp only; omega, e1 ▸ h⟩
  · obtain ⟨rfl, -⟩ := e1
    refine (hd it it' s e (by rwa [show n.val = it.start.val by omega])).mono ?_
    rintro _ ⟨y, rfl, h⟩
    exact h
/-- All of the first `n` lanes are void. -/
def AllVoid (n : ℕ) (v : alloc.vec.Vec Bool) : Prop := ∀ s < n, v.val[s]? = some true
theorem AllVoid.next {n : ℕ} {w} (h : AllVoid n v) (e : Rises v w ∧ w.val[n]? = some true) : AllVoid (n + 1) w := fun s hs => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hs with c | rfl
  exacts [e.1 s (h s c), e.2]
theorem all0 (h : Rises u v) (n : Usize) : If (circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop0 ⟨0#usize, n⟩ v) fun r => Rises u r ∧ AllVoid n r := by
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop0
  refine If.range _ (fun k w => Rises u w ∧ AllVoid k w) _ _ _ ⟨h, by simp [AllVoid]⟩ (fun i it it' w e h => ?_) fun it it' w e h => ?_
  · simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact .next2 (mark w i) fun _ _ c => .done ⟨_, rfl, fun s hs => c.1 s (h.1 s hs), h.2.next c⟩
  · simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact .done ⟨_, rfl, h⟩
theorem all1 (h : Rises u v) (n : Usize) : If (circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1_loop0 ⟨0#usize, n⟩ v) fun r => Rises u r ∧ AllVoid n r := by
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1_loop0
  refine If.range _ (fun k w => Rises u w ∧ AllVoid k w) _ _ _ ⟨h, by simp [AllVoid]⟩ (fun i it it' w e h => ?_) fun it it' w e h => ?_
  · simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact .next2 (mark w i) fun _ _ c => .done ⟨_, rfl, fun s hs => c.1 s (h.1 s hs), h.2.next c⟩
  · simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact .done ⟨_, rfl, h⟩
theorem all2 (h : Rises u v) (n : Usize) : If (circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2_loop0 ⟨0#usize, n⟩ v) fun r => Rises u r ∧ AllVoid n r := by
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2_loop0
  refine If.range _ (fun k w => Rises u w ∧ AllVoid k w) _ _ _ ⟨h, by simp [AllVoid]⟩ (fun i it it' w e h => ?_) fun it it' w e h => ?_
  · simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact .next2 (mark w i) fun _ _ c => .done ⟨_, rfl, fun s hs => c.1 s (h.1 s hs), h.2.next c⟩
  · simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact .done ⟨_, rfl, h⟩
theorem open_voids (h : Stays a x) (d) (w : Slice U32) : If (x.open d w) fun y => Stays a y ∧ y.dests = x.dests ∧
    (circuit.Attempts.opened_index d ≠ ok none → ∀ s < a.lanes.val, (∀ v ∈ w.val[s]?, q ≤ v.val) → y.void.val[s]? = some true) := by
  unfold circuit.Attempts.open
  refine .bind fun o e => ?_
  cases o with
  | none => exact .done ⟨h, rfl, fun c => absurd e c⟩
  | some i =>
    refine .next2 (P := fun r => Rises a.void r.2 ∧ ∀ s < x.lanes.val, (∀ v ∈ w.val[s]?, q ≤ v.val) → r.2.val[s]? = some true) ?_
      fun _ _ c => .done ⟨voided h c.1, rfl, fun _ s hs => c.2 s (h.2.1 ▸ hs)⟩
    unfold circuit.Attempts.open_loop
    refine If.range _ (fun k (z : alloc.vec.Vec U32 × alloc.vec.Vec Bool) => Rises a.void z.2 ∧
      ∀ s < k, (∀ v ∈ w.val[s]?, q ≤ v.val) → z.2.val[s]? = some true) _ _ _ ⟨h.2.2, by simp⟩ ?_ ?_
    · rintro s it it' ⟨o, v⟩ e c
      simp only [circuit.Attempts.open_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine .next (P := fun z => (∀ v ∈ w.val[s.val]?, q ≤ v.val) → z ≥ mldsa.ring.Q) ?_ fun z hz => ?_
      · split
        · rename_i lt
          have lt : s.val < w.val.length := by scalar_tac
          refine .next (.of (slice_get w s lt)) fun z hz => .done fun c => ?_
          have := c z (by rw [hz, getElem!_pos w.val s.val lt]; exact List.getElem?_eq_getElem lt)
          simp only [mldsa.ring.Q, q] at *; scalar_tac
        · exact .done fun _ => le_refl _
      split
      · refine .next2 (mark v s) fun _ _ m => .skip fun _ => .skip fun _ => .skip2 fun _ _ => .done ⟨_, rfl, fun t ht => m.1 t (c.1 t ht), fun t ht b => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with l | rfl
        exacts [m.1 t (c.2 t l b), m.2]
      · refine .skip fun _ => .skip fun _ => .skip2 fun _ _ => .done ⟨_, rfl, c.1, fun t ht b => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with l | rfl
        exacts [c.2 t l b, absurd (hz b) (by assumption)]
    · rintro it it' ⟨o, v⟩ e c
      simp only [circuit.Attempts.open_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact .done ⟨_, rfl, c⟩
theorem store_dests (x : circuit.Attempts) (d p) : If (x.store d p) fun y => y.dests = x.dests := by
  unfold circuit.Attempts.store
  repeat' first
    | exact If.done rfl
    | refine If.skip2 fun _ _ => ?_
    | split
theorem If.cell {T : Type} (v : alloc.vec.Vec T) (i : Usize) :
    If (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i) fun z => v.val[i.val]? = some z := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  cases e : v.val[i.val]? with
  | none => simp only [alloc.vec.Vec.getElem?_Usize_eq, e]; exact If.fails
  | some z => simp only [alloc.vec.Vec.getElem?_Usize_eq, e]; exact .done rfl
theorem If.item {T : Type} (v : Slice T) (i : Usize) : If (v.index_usize i) fun z => v.val[i.val]? = some z := by
  rw [Slice.index_usize]
  cases e : v.val[i.val]? with
  | none => simp only [Slice.getElem?_Usize_eq, e]; exact If.fails
  | some z => simp only [Slice.getElem?_Usize_eq, e]; exact .done rfl
/-- The state after `k` results. -/
def Read (a : circuit.Attempts) (outs : Slice shows.Out) (k : ℕ) (y : circuit.Attempts) : Prop := Stays a y ∧ y.dests = a.dests ∧
  ∀ s < a.lanes.val, ∀ i < k, ∀ d ∈ a.dests.val[i]?, ∀ o ∈ outs.val[i]?, Misfits d s o → y.void.val[s]? = some true
theorem read1 (outs : Slice shows.Out) (n : Usize) : If (circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1 ⟨0#usize, n⟩ a outs) (Read a outs n) := by
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1
  refine If.range _ (Read a outs) _ _ _ ⟨⟨rfl, rfl, fun _ h => h⟩, rfl, by simp⟩ (fun i it it' y e h => ?_) fun it it' y e h => ?_
  swap
  · simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact .done ⟨_, rfl, h⟩
  simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  refine .next (If.cell _ i) fun d hd => .bind fun p hp => .next (If.item outs i) fun o ho => ?_
  rw [h.2.1] at hd
  refine .next (P := fun z => Stays y z ∧ z.dests = y.dests ∧ ∀ w c, o = .Opened w c → p ≠ none → ∀ s < y.lanes.val,
    (∀ v ∈ w.val[s]?, q ≤ v.val) → z.void.val[s]? = some true) ?_ fun z hz => .next (If.item outs i) fun o' ho' => ?_
  · cases o with
    | Kept c => exact ((stays_store ⟨rfl, rfl, fun _ h => h⟩ d c).both (store_dests y d c)).mono fun z c => ⟨c.1, c.2, by simp⟩
    | Opened w c =>
      refine (open_voids ⟨rfl, rfl, fun _ h => h⟩ d w.deref).mono fun z c => ⟨c.1, c.2.1, fun _ _ e np s hs b => ?_⟩
      cases e
      exact c.2.2 (fun e => np (ok_eq (hp.symm.trans e))) s hs (by rwa [deref_val])
  obtain rfl : o = o' := Option.some.inj (ho.symm.trans ho')
  have st : Stays a z := ⟨hz.1.1.trans h.1.1, hz.1.2.1.trans h.1.2.1, fun s c => hz.1.2.2 s (h.1.2.2 s c)⟩
  have go (v) (r : Rises z.void v) (now : ∀ s < a.lanes.val, Misfits d s o → v.val[s]? = some true) :
      Read a outs (i.val + 1) { z with void := v } := by
    refine ⟨voided st fun s c => r s (st.2.2 s c), hz.2.1.trans h.2.1, fun s hs j hj d' hd' o' ho' m => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
    · exact r s (hz.1.2.2 s (h.2.2 s hs j l d' hd' o' ho' m))
    · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
      obtain rfl : o = o' := Option.some.inj (ho.symm.trans ho')
      exact now s hs m
  refine .next (P := fun b : Bool => b = true ↔ ∃ w c, o = .Opened w c) (by cases o <;> exact .done (by simp)) fun b hb => ?_
  split
  · exact .next (all1 (fun _ h => h) _) fun v c => .done ⟨_, rfl, go v c.1 fun s hs _ => c.2 s (st.2.1 ▸ hs)⟩
  · rename_i same
    refine .done ⟨_, rfl, go z.void (fun _ h => h) fun s hs m => ?_⟩
    cases o with
    | Kept c => cases p <;> simp_all [Misfits, core.option.Option.is_some]
    | Opened w c =>
      have np : p ≠ none := by rintro rfl; simp_all [core.option.Option.is_some]
      exact hz.2.2 w c rfl np s (h.1.2.1 ▸ hs) (m.resolve_left fun e => np (ok_eq (hp.symm.trans e)))
theorem read2 (outs : Slice shows.Out) (n : Usize) : If (circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2 ⟨0#usize, n⟩ a outs) (Read a outs n) := by
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2
  refine If.range _ (Read a outs) _ _ _ ⟨⟨rfl, rfl, fun _ h => h⟩, rfl, by simp⟩ (fun i it it' y e h => ?_) fun it it' y e h => ?_
  swap
  · simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact .done ⟨_, rfl, h⟩
  simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  refine .next (If.cell _ i) fun d hd => .bind fun p hp => .next (If.item outs i) fun o ho => ?_
  rw [h.2.1] at hd
  refine .next (P := fun z => Stays y z ∧ z.dests = y.dests ∧ ∀ w c, o = .Opened w c → p ≠ none → ∀ s < y.lanes.val,
    (∀ v ∈ w.val[s]?, q ≤ v.val) → z.void.val[s]? = some true) ?_ fun z hz => .next (If.item outs i) fun o' ho' => ?_
  · cases o with
    | Kept c => exact ((stays_store ⟨rfl, rfl, fun _ h => h⟩ d c).both (store_dests y d c)).mono fun z c => ⟨c.1, c.2, by simp⟩
    | Opened w c =>
      refine (open_voids ⟨rfl, rfl, fun _ h => h⟩ d w.deref).mono fun z c => ⟨c.1, c.2.1, fun _ _ e np s hs b => ?_⟩
      cases e
      exact c.2.2 (fun e => np (ok_eq (hp.symm.trans e))) s hs (by rwa [deref_val])
  obtain rfl : o = o' := Option.some.inj (ho.symm.trans ho')
  have st : Stays a z := ⟨hz.1.1.trans h.1.1, hz.1.2.1.trans h.1.2.1, fun s c => hz.1.2.2 s (h.1.2.2 s c)⟩
  have go (v) (r : Rises z.void v) (now : ∀ s < a.lanes.val, Misfits d s o → v.val[s]? = some true) :
      Read a outs (i.val + 1) { z with void := v } := by
    refine ⟨voided st fun s c => r s (st.2.2 s c), hz.2.1.trans h.2.1, fun s hs j hj d' hd' o' ho' m => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
    · exact r s (hz.1.2.2 s (h.2.2 s hs j l d' hd' o' ho' m))
    · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
      obtain rfl : o = o' := Option.some.inj (ho.symm.trans ho')
      exact now s hs m
  refine .next (P := fun b : Bool => b = true ↔ ∃ w c, o = .Opened w c) (by cases o <;> exact .done (by simp)) fun b hb => ?_
  split
  · exact .next (all2 (fun _ h => h) _) fun v c => .done ⟨_, rfl, go v c.1 fun s hs _ => c.2 s (st.2.1 ▸ hs)⟩
  · rename_i same
    refine .done ⟨_, rfl, go z.void (fun _ h => h) fun s hs m => ?_⟩
    cases o with
    | Kept c => cases p <;> simp_all [Misfits, core.option.Option.is_some]
    | Opened w c =>
      have np : p ≠ none := by rintro rfl; simp_all [core.option.Option.is_some]
      exact hz.2.2 w c rfl np s (h.1.2.1 ▸ hs) (m.resolve_left fun e => np (ok_eq (hp.symm.trans e)))

theorem voids_hold : Voids := by
  refine fun a => ⟨fun f v a' f' e => (stays_ask ⟨rfl, rfl, fun _ h => h⟩ f).out e, fun outs a' e => ?_⟩
  refine If.out (P := fun a' => Stays a a' ∧ (a.round.val < 13 → ∀ s < a.lanes.val, (outs.val.length ≠ a.dests.val.length ∨
    ∃ i : ℕ, ∃ d ∈ a.dests.val[i]?, ∃ o ∈ outs.val[i]?, Misfits d s o) → a'.void.val[s]? = some true)) ?_ e
  show If (circuit.Attempts.Insts.Gyre_helpedShowsProgram.take a outs) _
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.take
  split
  · rename_i c
    exact .done ⟨⟨rfl, rfl, fun _ h => h⟩, fun h => absurd c (by simp only [circuit.DONE]; scalar_tac)⟩
  dsimp only
  split
  · refine .next (all0 (fun _ h => h) _) fun v c => .skip fun n => .next (read1 outs n) fun y hy =>
      (stays_settle ⟨rfl, rfl, fun _ h => h⟩).mono fun z hz => ⟨⟨hz.1.trans hy.1.1, hz.2.1.trans hy.1.2.1, fun s b => ?_⟩, fun _ s hs _ => ?_⟩
    exacts [hz.2.2 s (hy.1.2.2 s (c.1 s b)), hz.2.2 s (hy.1.2.2 s (c.2 s hs))]
  · rename_i same
    have len : outs.val.length = a.dests.val.length := by simp at same; scalar_tac
    refine .next (P := fun n => n.val = a.dests.val.length) (by split <;> exact .done (by simp [len])) fun n hn =>
      .next (read2 outs n) fun y hy => (stays_settle ⟨rfl, rfl, fun _ h => h⟩).mono fun z hz =>
        ⟨⟨hz.1.trans hy.1.1, hz.2.1.trans hy.1.2.1, fun s b => hz.2.2 s (hy.1.2.2 s b)⟩, fun _ s hs bad => ?_⟩
    obtain ⟨i, d, hd, o, ho, m⟩ := bad.resolve_left (not_not.2 len)
    exact hz.2.2 s (hy.2.2 s hs i (hn ▸ (List.getElem?_eq_some_iff.1 hd).1) d hd o ho m)

theorem bool_clone (v : alloc.vec.Vec Bool) : alloc.vec.CloneVec.clone core.clone.CloneBool v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneBool.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem once_holds : Once := by
  intro a
  have dn : a.round ≥ circuit.DONE ↔ 13 ≤ a.round.val := by simp only [circuit.DONE]; scalar_tac
  refine ⟨(spec_ok _).2 (by simpa using dn), fun h => ?_, fun r a' h1 h2 e => ?_, fun h => ⟨fun f => ?_, fun outs => ?_⟩⟩
  · unfold circuit.Attempts.ready
    by_cases c : a.handed = true
    · rw [if_pos c]
      exact spec_bind (alloc.vec.from_elem_spec core.clone.CloneBool true a.lanes rfl) fun _ _ => (spec_ok _).2 ⟨⟨rfl, rfl⟩, rfl⟩
    · have : ¬ a.round ≥ circuit.DONE := fun d => by have := dn.1 d; have := h.resolve_left c; omega
      simp only [c, circuit.Attempts.done, this, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, bool_clone]
      exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, rfl⟩
  · refine If.out (P := fun y => y.2 = { a with handed := true } ∧ y.1.void = a.void) ?_ e
    unfold circuit.Attempts.ready
    simp only [h1, circuit.Attempts.done, dn.2 h2, decide_true, bind_tc_ok, Bool.false_eq_true, if_false, if_true, bool_clone]
    exact .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .done ⟨rfl, rfl⟩
  · show circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop a f _ ⦃ _ ⦄
    unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop
    rw [loop.eq_def]
    have : ¬ a.round < circuit.DONE := not_lt.2 (dn.2 h)
    simp [circuit.Attempts.Insts.Gyre_helpedShowsProgram.ask_loop.body, alloc.vec.Vec.is_empty, alloc.vec.Vec.new, this]
  · show circuit.Attempts.Insts.Gyre_helpedShowsProgram.take a outs = _
    rw [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take, if_pos (dn.2 h)]
end Refine.GyreHelpedBatch.Attempt
