import Refine.SeedEngineFirm.Proof.Prove.Told.Base
/-! # The rows after the levels -/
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

/-- The first entry of a list of slot s, the slots with an inner form, and the part of slot s after n places of Open. -/
def entry (cs : List (Parts R)) (f : Parts R → List R) (s : ℕ) : R := cs[s]?.elim 0 fun p => (f p).getD 0 0
def formed (wanted : Prop) (cs : List (Parts R)) : List (Parts R × ℕ) := if wanted then cs.zipIdx.filter (·.1.xw ≠ []) else []
def part (cs : List (Parts R)) (lasts : List (Last × ℕ)) (o : ℕ → R) (s : ℕ) : R :=
  ((lasts.filter (·.1.slot.val = s)).map fun a => o a.2 * entry cs (·.yw) s).sum - cs[s]?.elim 0 (·.z)

theorem find_place {α : Type} (l : List α) (p : α × ℕ → Bool) {n : ℕ} (hn : n < l.length) :
    (l.zipIdx.filter p).findIdx? (·.2 = n) = if p (l[n], n) then some ((l.zipIdx.take n).filter p).length else none := by
  have h : n < l.zipIdx.length := by simpa using hn
  have e : l.zipIdx = l.zipIdx.take n ++ (l[n], n) :: l.zipIdx.drop (n + 1) := by
    have := List.take_append_drop n l.zipIdx
    rw [List.drop_eq_getElem_cons h] at this
    simpa using this.symm
  have a : ((l.zipIdx.take n).filter p).findIdx? (·.2 = n) = none := List.findIdx?_eq_none_iff.2 fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 (List.mem_filter.1 hx).1
    simp; omega
  have b : ((l.zipIdx.drop (n + 1)).filter p).findIdx? (·.2 = n) = none := List.findIdx?_eq_none_iff.2 fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 (List.mem_filter.1 hx).1
    simp; omega
  conv_lhs => rw [e, List.filter_append, List.findIdx?_append, a, List.filter_cons]
  split
  · simp [List.findIdx?_cons]
  · simp only [b]; rfl
theorem lin_products (l : List (R × R)) (y : Rows R) : (l.foldl (fun r p => r.product p.1 p.2) y).lin = y.lin := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih => exact ih _
theorem lin_rows {γ : Type} (l : List γ) (f : γ → List (R × R) × R) (p : γ → Bool) (y : Rows R) :
    (l.foldl (fun r a => if p a then r.append (f a) else r) y).lin.length = y.lin.length + (l.filter p).length := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.filter_cons]
    split
    · simp [Rows.append, Rows.row, lin_products]; omega
    · rfl

variable (W : Words64) (L : Levels C B) {r : check.prove.Rows T} {y : Rows R} {k : ℕ}
include W L
theorem form_spec (h : Has C r y k) (hk : k < 2 ^ 54) {c p} (hc : Flat C c p) {a z} (ha : Is C.good C.el a z) :
    check.prove.form B r c a ⦃ n r' => n.val = y.lin.length ∧ Has C r' (y.append (p.xw.zip p.yw, z)) (k + 2 ^ 34) ⦄ := by
  unfold check.prove.form check.prove.form_loop
  have := hc.len
  have lx := hc.x.length
  have ly := hc.y.length
  have lz : (p.xw.zip p.yw).length = p.xw.length := by simp; omega
  refine spec_bind (rows_loop (p.xw.zip p.yw) (fun r p => r.product p.1 p.2) id (fun _ _ => True) _ _ _ (by simp; omega) 1 h trivial ?_ ?_)
    fun r1 h1 => spec_mono (h1.1.row W L (by omega) ha) ?_
  · intro i it it' s j hj y' k' ei e hk' _ hs _
    have ei : i.val = j := by simpa using ei
    subst ei
    simp only [check.prove.form_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at hc.x i (by omega)) fun t ht => spec_bind (vec_at hc.y i (by omega)) fun t1 ht1 => ?_
    refine spec_bind (hs.product W L (by omega) ht ht1) ?_
    rintro ⟨_, r1⟩ ⟨-, h1⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, trivial⟩
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
    simpa only [List.getElem_zip, id] using h1
  · intro it it' s e
    simp only [check.prove.form_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro ⟨n, r2⟩ ⟨e, h2⟩
    exact ⟨by rw [e, lin_products], h2.mono (by omega)⟩

variable {sides : Slice (check.Side T)} {cs : List (Parts R)} (hc : List.Forall₂ (Flat C) sides.val cs) (hn : cs.length ≤ 32)
include hc hn
theorem forms_spec (h : Has C r y k) (hk : k < 2 ^ 53) (wanted : Bool) : check.prove.forms B r sides wanted ⦃ u r' =>
    Has C r' (((formed (wanted = true) cs).map fun p => (p.1.xw.zip p.1.yw, -p.1.z)).foldl Rows.append y) (k + 2 ^ 39) ∧
    Are C.good C.el u.1.val (cs.map fun p => -p.z) ∧ u.2.val.length = cs.length ∧ ∀ s (hs : s < u.2.val.length),
      u.2.val[s].map (·.val) = ((formed (wanted = true) cs).findIdx? (·.2 = s)).map (y.lin.length + ·) ⦄ := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  have um := umax W
  have ls := hc.length_eq
  let p : Parts R × ℕ → Bool := fun a => wanted && decide (a.1.xw ≠ [])
  have ef : formed (wanted = true) cs = cs.zipIdx.filter p := by cases wanted <;> simp [formed, p]
  unfold check.prove.forms check.prove.forms_loop
  refine spec_bind (fromElem_spec _ none rfl _) fun inner ei => ?_
  refine spec_bind (rows_loop cs.zipIdx (fun r a => if p a then r.append (a.1.xw.zip a.1.yw, -a.1.z) else r) (·.1)
    (fun n s => Are C.good C.el s.2.1.val ((cs.take n).map fun p => -p.z) ∧ s.2.2.val.length = cs.length ∧ ∀ i (hi : i < s.2.2.val.length),
      (s.2.2.val[i]'hi).map (·.val) = if i < n then ((cs.zipIdx.filter p).findIdx? (·.2 = i)).map (y.lin.length + ·) else none) _ _ _
    (by simp [ls]) (2 ^ 34) h ⟨by simpa using are_nil, by simp [ei, ls], by simp [ei]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨s, parts, inner⟩ j hj y' k' ej e hk' ey hs ⟨a1, l1, v1⟩
    have ej : i.val = j := by simpa using ej
    rw [List.length_zipIdx] at hj hk'
    dsimp only at hs a1 l1 v1
    have lp : parts.val.length = j := by rw [a1.length]; simp; omega
    simp only [check.prove.forms_loop.body, e, hz, bind_tc_ok]
    refine spec_bind (rel_at hc i ej hj) fun c h1 => spec_bind (L.whole.minus' zero h1.z) fun t ht => ?_
    rw [zero_sub] at ht
    refine spec_bind (alloc.vec.Vec.push_spec parts t (by omega)) fun parts1 e1 => ?_
    have a2 : Are C.good C.el parts1.val ((cs.take (j + 1)).map fun p => -p.z) := by
      rw [e1, List.take_succ_eq_append_getElem hj, List.map_append]; exact a1.push ht
    refine spec_bind (rel_at hc i ej hj) fun c2 h2 => spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b eb => ?_
    have pb : (wanted && decide (¬ b = true)) = p (cs[j], j) := by
      have := h2.x.length
      simp only [p, eb, List.isEmpty_iff, ← List.length_eq_zero_iff, this, ne_eq]
    rw [pb, List.getElem_zipIdx, Nat.zero_add]
    split
    · next c0 =>
      refine spec_bind (rel_at hc i ej hj) fun c3 h3 => spec_bind (vec_cell parts1 i ej (by simp [e1, lp])) fun t2 e2 => ?_
      have e2 : t2 = t := by simp [e2, e1, ← lp]
      refine spec_bind (form_spec W L hs (by omega) h3 (e2 ▸ ht)) ?_
      rintro ⟨n, r1⟩ ⟨en, h4⟩
      refine write_ok inner i (by omega) fun _ back hback => (spec_ok _).2 ⟨_, rfl, h4, a2, by simp [hback, l1], fun m hm => ?_⟩
      simp only [hback, List.getElem_set]
      split
      · next d =>
        rw [← d, ej, if_pos (by omega), find_place _ _ hj, if_pos c0, Option.map_some, Option.map_some, en, ey, lin_rows]
      · next d => rw [v1]; exact if_congr (by omega) rfl rfl
    · next c0 =>
      refine (spec_ok _).2 ⟨_, rfl, hs.mono (by omega), a2, l1, fun m hm => ?_⟩
      rw [v1]
      by_cases d : m = j
      · rw [d, if_neg (by omega), if_pos (by omega), find_place _ _ hj, if_neg c0]; rfl
      · exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨s, parts, inner⟩ e
    simp only [check.prove.forms_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rintro ⟨r1, parts, inner⟩ ⟨h1, a1, l1, v1⟩
  rw [List.length_zipIdx] at h1 a1 v1
  refine (spec_ok _).2 ⟨?_, by simpa using a1, l1, fun s hs => by rw [v1, if_pos (l1 ▸ hs), ef]⟩
  rw [ef, List.foldl_map, List.foldl_filter]
  exact h1.mono (by omega)

omit W hn in
/-- The first entry of X or Y in a slot that has entries. -/
theorem first_x {β : Type} (s : Usize) (h : ∃ p ∈ cs[s.val]?, p.xw ≠ []) {f : T → Result β} {post}
    (hf : ∀ a, Is C.good C.el a (entry cs (·.xw) s.val) → f a ⦃ post ⦄) : (do
      let c ← Slice.index_usize sides s
      let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) c.x 0#usize
      f a) ⦃ post ⦄ := by
  obtain ⟨p, e, h0⟩ := h
  obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.1 e
  refine spec_bind (rel_at hc s rfl hs) fun c h1 => spec_bind (vec_at h1.x 0#usize (by rw [h1.x.length]; exact List.length_pos_iff.2 h0))
    fun a ha => hf a (by rwa [entry, List.getElem?_eq_getElem hs])
omit W hn in
theorem first_y {β : Type} (s : Usize) (h : ∃ p ∈ cs[s.val]?, p.xw ≠ []) {f : T → Result β} {post}
    (hf : ∀ a, Is C.good C.el a (entry cs (·.yw) s.val) → f a ⦃ post ⦄) : (do
      let c ← Slice.index_usize sides s
      let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) c.y 0#usize
      f a) ⦃ post ⦄ := by
  obtain ⟨p, e, h0⟩ := h
  obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.1 e
  refine spec_bind (rel_at hc s rfl hs) fun c h1 => spec_bind (vec_at h1.y 0#usize (by
    rw [h1.y.length, ← h1.len.1]; exact List.length_pos_iff.2 h0)) fun a ha => hf a (by rwa [entry, List.getElem?_eq_getElem hs])
omit W hc hn in
/-- The first entry of vector number i. -/
theorem first_at {β : Type} (v : Slice store.Data) (i : Usize) {z} (h : ∃ d, v.val[i.val]? = some d ∧ C.Holds d z ∧ z ≠ []) {f : T → Result β} {post}
    (hf : ∀ a, Is C.good C.el a (z.getD 0 0) → f a ⦃ post ⦄) : (do
      let d ← Slice.index_usize v i
      let s ← B.WholeInst.of d
      let a ← Slice.index_usize s 0#usize
      f a) ⦃ post ⦄ := by
  obtain ⟨d, e, h1, h0⟩ := h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact spec_bind (Slice.index_usize_spec v i hi) fun d ed => first_of L (ed ▸ h1) h0 hf

variable {w : Slice T} {a : ℕ → R} (hw : Are C.good C.el w.val ((List.range cs.length).map a)) {u : check.prove.Told} {o : ℕ → R}
  (hl : u.test.lasts.val.length ≤ 32 ∧ ∀ l ∈ u.test.lasts.val, ∃ p ∈ cs[l.slot.val]?, p.xw ≠ [])
  (ho : ∀ i < u.test.lasts.val.length, ∃ d, u.opened.val[i]? = some d ∧ C.Holds d [o i])
include hw
omit W L hc hn in
theorem weight_at (s : Usize) (h : s.val < cs.length) : Slice.index_usize w s ⦃ v => Is C.good C.el v (a s.val) ⦄ :=
  spec_mono (slice_is hw s (by rw [hw.length]; simpa using h)) fun v hv => by rwa [getD_range_map, if_pos h] at hv
include hl ho
theorem opens_spec (h : Has C r y k) (hk : k < 2 ^ 53) {rest : ℕ → List R} (hr : ∀ i ≤ u.test.levels.val.length + u.test.lasts.val.length,
      ∃ d, u.rest.val[i]? = some d ∧ C.Holds d (rest i) ∧ rest i ≠ []) {parts : Slice T} (hp : Are C.good C.el parts.val (cs.map fun p => -p.z)) :
    check.prove.opens B r sides w u parts ⦃ r' v => Has C r' ((u.test.lasts.val.zipIdx.map fun l => ([], a l.1.slot.val * entry cs (·.xw) l.1.slot.val +
      (rest (u.test.levels.val.length + l.2)).getD 0 0)).foldl Rows.append y) (k + 32) ∧
      Are C.good C.el v.val ((List.range cs.length).map (part cs u.test.lasts.val.zipIdx o)) ⦄ := by
  unfold check.prove.opens check.prove.opens_loop
  obtain ⟨d, ed, -⟩ := hr u.test.levels.val.length (by omega)
  have l0 := (List.getElem?_eq_some_iff.1 ed).1
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨u.test.levels.len⟩ u.rest (by simp; omega)) fun tail ⟨et, _⟩ => ?_
  rw [List.foldl_map]
  refine spec_mono (rows_loop u.test.lasts.val.zipIdx (fun v l => v.append ([], a l.1.slot.val * entry cs (·.xw) l.1.slot.val +
      (rest (u.test.levels.val.length + l.2)).getD 0 0)) (·.1)
    (fun n s => Are C.good C.el s.2.val ((List.range cs.length).map (part cs (u.test.lasts.val.zipIdx.take n) o))) _ _ _
    (by simp) 1 h ?_ ?_ ?_) ?_
  · refine ⟨hp.1, hp.2.trans (List.ext_getElem (by simp) fun i h1 h2 => ?_)⟩
    simp [part, List.getElem?_eq_getElem (show i < cs.length by simpa using h1)]
  · rintro i it it' ⟨s, parts⟩ j hj y' k' ej e hk' - hs a1
    have ej : i.val = j := by simpa using ej
    rw [List.length_zipIdx] at hj hk'
    dsimp only at hs a1
    have m := hl.2 _ (List.getElem_mem hj)
    have lt : u.test.lasts.val[j].slot.val < cs.length := by obtain ⟨p, e, -⟩ := m; exact (List.getElem?_eq_some_iff.1 e).1
    simp only [check.prove.opens_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_cell _ i ej hj) fun l el => ?_
    subst el
    refine spec_bind (weight_at hw _ lt) fun t ht => first_x L hc _ m fun t1 ht1 => spec_bind (L.whole.times' ht ht1) fun t2 ht2 => ?_
    refine first_at L tail i (z := rest (u.test.levels.val.length + j)) (by
      rw [et, List.getElem?_drop, ej]; exact hr _ (by simp; omega)) fun t3 ht3 => spec_bind (L.whole.plus' ht2 ht3) fun t4 ht4 => ?_
    refine spec_bind (hs.row W L (by omega) ht4) ?_
    rintro ⟨_, r1⟩ ⟨-, h1⟩
    have lp : parts.val.length = cs.length := by simpa using a1.length
    refine spec_bind (slice_is a1 _ (by omega)) fun t5 ht5 => ?_
    refine first_at L u.opened i (z := [o j]) (by obtain ⟨d, e, h⟩ := ho j hj; exact ⟨d, ej ▸ e, h, by simp⟩) fun t6 ht6 => ?_
    refine first_y L hc _ m fun t7 ht7 => spec_bind (L.whole.times' ht6 ht7) fun t8 ht8 => spec_bind (L.whole.plus' ht5 ht8) fun t9 ht9 => ?_
    refine spec_bind (Slice.update_spec parts _ t9 (by simpa [lp] using lt)) fun s5 e5 => (spec_ok _).2 ⟨_, rfl, by simpa [Rows.append] using h1, ?_⟩
    have a2 := a1.set ht9 u.test.lasts.val[j].slot.val
    have e6 : s5.val = parts.val.set u.test.lasts.val[j].slot.val t9 := by simp [e5]
    dsimp only
    rw [e6]
    refine ⟨a2.1, a2.2.trans (ext_getD (by simp) fun n hn => ?_)⟩
    have hn : n < cs.length := by simpa using hn
    rw [getD_set, getD_range_map, getD_range_map, getD_range_map, if_pos lt, if_pos hn, if_pos hn,
      List.take_succ_eq_append_getElem (by simpa using hj)]
    by_cases d : u.test.lasts.val[j].slot.val = n
    · rw [if_pos ⟨d, by simpa using lt⟩]; simp [part, d]; ring
    · rw [if_neg fun h => d h.1]; simp [part, d]
  · rintro it it' ⟨s, parts⟩ e
    simp only [check.prove.opens_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro ⟨r1, v⟩ ⟨h1, a1⟩
    rw [List.take_length] at a1
    exact ⟨h1.mono (by simp; omega), a1⟩

theorem on_lasts_spec (h : Has C r y k) (hk : k < 2 ^ 53) {P x} (hs : Stands P u.store x)
    (hb : ∀ l ∈ u.test.lasts.val, IsWire P l.blind.val C.whole 1 ∧ (x.points l.blind.val).There) :
    check.prove.on_lasts B r sides w u ⦃ r' => Has C r' (u.test.lasts.val.zipIdx.foldl (init := y) fun r l =>
      r.product (a l.1.slot.val * Slots.head C x l.1.blind) (entry cs (·.xw) l.1.slot.val - if u.shadow then o l.2 else 0)) (k + 32) ⦄ := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  unfold check.prove.on_lasts check.prove.on_lasts_loop
  refine spec_mono (rows_loop u.test.lasts.val.zipIdx _ id (fun _ _ => True) _ _ _ (by simp) 1 h trivial ?_ ?_)
    fun r1 h1 => h1.1.mono (by simp; omega)
  · rintro i it it' s j hj y' k' ej e hk' - h1 -
    have ej : i.val = j := by simpa using ej
    rw [List.length_zipIdx] at hj hk'
    have m := hl.2 _ (List.getElem_mem hj)
    have lt : u.test.lasts.val[j].slot.val < cs.length := by obtain ⟨p, e, -⟩ := m; exact (List.getElem?_eq_some_iff.1 e).1
    simp only [check.prove.on_lasts_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_cell _ i ej hj) fun l el => ?_
    subst el
    obtain ⟨d, ed, hd⟩ := ho j hj
    obtain ⟨l0, rfl⟩ := List.getElem?_eq_some_iff.1 ed
    refine spec_bind (Slice.index_usize_spec u.opened i (by simpa [ej] using l0)) fun d ed => ?_
    refine spec_bind (Pₘ := fun v => Is C.good C.el v (if u.shadow then o j else 0)) ?_ fun v hv => ?_
    · unfold check.prove.shown
      split
      · refine spec_bind (of_holds L (z := [o j]) (by simpa [ed, ej] using hd)) fun s hs => slice_is hs 0#usize (by simp [hs.length])
      · rw [hz]; exact (spec_ok _).2 zero
    refine spec_bind (weight_at hw _ lt) fun t ht => spec_bind (vec_cell _ i ej hj) fun l el => ?_
    subst el
    refine head_of L hs (hb _ (List.getElem_mem hj)).1 (hb _ (List.getElem_mem hj)).2 fun t1 ht1 => ?_
    refine spec_bind (L.whole.times' ht ht1) fun t2 ht2 => first_x L hc _ m fun t3 ht3 => spec_bind (L.whole.minus' ht3 hv) fun t4 ht4 => ?_
    refine spec_bind (h1.product W L (by omega) ht2 ht4) ?_
    rintro ⟨_, r1⟩ ⟨-, h2⟩
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h2, trivial⟩
  · rintro it it' s e
    simp only [check.prove.on_lasts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

omit hc hl ho in
theorem on_parts_spec (h : Has C r y k) (hk : k < 2 ^ 53) {P x} (hs : Stands P u.store x) (lr : u.test.rows.val.length ≤ cs.length)
    (hb : ∀ b, some b ∈ u.test.rows.val → IsWire P b.val C.whole 1 ∧ (x.points b.val).There) {parts : Slice T} {g : ℕ → R}
    (hp : Are C.good C.el parts.val ((List.range cs.length).map g)) {inner : Slice (Option Usize)} {place : ℕ → Option ℕ} {base : ℕ}
    (li : inner.val.length = cs.length) (hi : ∀ s (hs : s < inner.val.length), inner.val[s].map (·.val) = (place s).map (base + ·)) :
    check.prove.on_parts B r w u parts inner ⦃ r' => Has C r' (u.test.rows.val.zipIdx.foldl (init := y) fun v b => b.1.elim v fun c =>
      let v' := v.product (a b.2 * Slots.head C x c) (g b.2)
      (place b.2).elim v' fun n => v'.input (base + n) v.left.length) (k + 64) ⦄ := by
  unfold check.prove.on_parts check.prove.on_parts_loop
  refine spec_mono (rows_loop u.test.rows.val.zipIdx _ id (fun _ _ => True) _ _ _ (by simp) 2 h trivial ?_ ?_)
    fun r1 h1 => h1.1.mono (by simp; omega)
  · rintro i it it' s j hj y' k' ej e hk' - h1 -
    have ej : i.val = j := by simpa using ej
    rw [List.length_zipIdx] at hj hk'
    simp only [check.prove.on_parts_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_cell _ i ej hj) fun b eb => ?_
    rw [List.getElem_zipIdx, Nat.zero_add, ← eb]
    cases b with
    | none => exact (spec_ok _).2 ⟨_, rfl, h1.mono (by omega), trivial⟩
    | some b =>
      have m := hb b (eb ▸ List.getElem_mem hj)
      refine spec_bind (weight_at hw i (by omega)) fun t ht => head_of L hs m.1 m.2 fun t1 ht1 => ?_
      refine spec_bind (L.whole.times' ht ht1) fun t2 ht2 => spec_bind (weight_at hp i (by omega)) fun t3 ht3 => ?_
      refine spec_bind (h1.product W L (by omega) ht2 ht3) ?_
      rintro ⟨n, r1⟩ ⟨en, h2⟩
      refine spec_bind (Slice.index_usize_spec inner i (by simp; omega)) fun o2 e2 => ?_
      have := hi i.val (by omega)
      rw [← e2, ej] at this
      rw [ej] at h2
      cases o2 with
      | none =>
        have : place j = none := by simpa using this.symm
        simp only [check.prove.input, bind_tc_ok, this]
        exact (spec_ok _).2 ⟨_, rfl, h2.mono (by omega), trivial⟩
      | some row =>
        obtain ⟨q, eq, er⟩ := Option.map_eq_some_iff.1 this.symm
        refine spec_bind (h2.input W L (by omega) row n) fun r2 h3 => (spec_ok _).2 ⟨_, rfl, ?_, trivial⟩
        simpa only [eq, Option.elim, er, ← en, id] using h3
  · rintro it it' s e
    simp only [check.prove.on_parts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.SeedEngineFirm.Prove.Told
