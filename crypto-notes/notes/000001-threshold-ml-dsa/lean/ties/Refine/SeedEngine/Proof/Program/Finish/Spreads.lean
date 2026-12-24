import Refine.SeedEngine.Proof.Program.Finish.Folds
/-! # The check that folds on slots -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Spread (inSlot claimed opening')
variable {c d : Program} {n : ℕ} {whole : Ring}
namespace Rows
deriving instance Inhabited for Alone

theorem deref_words {l : List ℕ} (h : l.length < 2 ^ 32) : (alloc.vec.Vec.deref (vec (l.map word))).val = l.map word := by
  rw [← vec_val (l := l.map word) (by simpa using h)]; simp [alloc.vec.Vec.deref]
theorem lines_le (P : Plan) (r : Ring) : (linesIn P r).length ≤ P.lines.val.length := (List.length_filter_le ..).trans (by simp)
/-- The lines of a ring in a slot, read on a later program. -/
theorem slot_lines (h : Sound c n) (k : Kept c d) (r : Ring) (s : Usize) :
    spread.Program.in_slot d (alloc.vec.Vec.deref (vec ((linesIn c.plan r).map word))) s =
      ok (vec ((inSlot c.plan (linesIn c.plan r) s.val).map word)) := by
  have := h.lines_le
  have := h.small
  have := lines_le c.plan r
  have e0 : inSlot d.plan = inSlot c.plan := by funext l s; unfold inSlot Spread.slotAt line; rw [k.lines]
  rw [inSlot_eq d (linesIn c.plan r) (by omega) (fun i hi => k.lines ▸ List.mem_range.1 (List.mem_filter.1 hi).1) (by rw [k.lines]; omega) _
    (deref_words (by omega)), e0]
theorem claimed_lt {P : Plan} {a b : Ring} {s : ℕ} (h : s ∈ claimed P a b) : s < P.terms.slots.val := List.mem_range.1 (List.mem_filter.1 h).1
theorem claimed_le (P : Plan) (a b : Ring) : (claimed P a b).length ≤ P.terms.slots.val := (List.length_filter_le ..).trans (by simp)
theorem claimed_pos {P : Plan} (hv : Valid P.terms) (a b : Ring) {i : ℕ} (hi : i < (claimed P a b).length) : 0 < (claimed P a b)[i] ↔ 0 < i := by
  obtain ⟨k, e⟩ : ∃ k, P.terms.slots.val = k + 1 := ⟨P.terms.slots.val - 1, by unfold Valid at hv; omega⟩
  have e0 : ∃ l, claimed P a b = 0 :: l ∧ ∀ x ∈ l, 0 < x := by
    unfold claimed
    rw [e, List.range_succ_eq_map, List.filter_cons_of_pos (by simp)]
    exact ⟨_, rfl, fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hx).1; omega⟩
  obtain ⟨l, e1, e2⟩ := e0
  generalize claimed P a b = L at *
  subst e1
  cases i with
  | zero => simp
  | succ i => simpa using e2 _ (List.getElem_mem _)
theorem claimed_ne {P : Plan} (hv : Valid P.terms) (a b : Ring) : 0 < (claimed P a b).length :=
  List.length_pos_of_mem (a := 0) (List.mem_filter.2 ⟨List.mem_range.2 (by unfold Valid at hv; omega), by simp⟩)
theorem slotsWith_eq (W : Words64) (h : Sound c n) (k : Kept c d) (small : Ring) :
    spread.Program.slots_with d (alloc.vec.Vec.deref (vec ((linesIn c.plan small).map word)))
      (alloc.vec.Vec.deref (vec ((linesIn c.plan whole).map word))) = ok (vec ((claimed c.plan small whole).map word)) := by
  have hL := h.lines_le
  have hn := h.small
  have s16 : c.plan.terms.slots.val ≤ 16 := by have := h.terms; unfold Valid at this; omega
  unfold spread.Program.slots_with spread.Program.slots_with_loop
  refine range_eq _ (fun j => vec (((List.range j).filter fun s => s = 0 ∨ inSlot c.plan (linesIn c.plan small ++ linesIn c.plan whole) s ≠ []).map word))
    _ _ _ _ (by simp) (by simp [new_eq]) ?_ ?_
  · intro i it it' _ hi e
    rw [k.terms] at hi
    have ln (r) : (vec ((inSlot c.plan (linesIn c.plan r) i.val).map word)).len.val = (inSlot c.plan (linesIn c.plan r) i.val).length ∧
        (inSlot c.plan (linesIn c.plan r) i.val).length < 2 ^ 32 := by
      have := (inSlot_sub c.plan (linesIn c.plan r) i.val).length_le
      have := lines_le c.plan r
      exact ⟨by simp [vec_val (l := (inSlot c.plan (linesIn c.plan r) i.val).map word) (by simp; omega)], by omega⟩
    have le : ((List.range i.val).filter fun s => s = 0 ∨ inSlot c.plan (linesIn c.plan small ++ linesIn c.plan whole) s ≠ []).length ≤ i.val :=
      (List.length_filter_le ..).trans (by simp)
    have a1 := slot_lines h k small i
    have a2 := slot_lines h k whole i
    have t : ((i = 0#usize) || (word ((inSlot c.plan (linesIn c.plan small) i.val).length + (inSlot c.plan (linesIn c.plan whole) i.val).length) > 0#usize)) = true ↔
        i.val = 0 ∨ inSlot c.plan (linesIn c.plan small ++ linesIn c.plan whole) i.val ≠ [] := by
      have := (ln small).2
      have := (ln whole).2
      simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.eq_equiv (x := i), gt_iff_lt, UScalar.lt_equiv]
      rw [word_wide W (by omega), ← List.length_pos_iff]
      simp [inSlot, List.filter_append]
    simp only [spread.Program.slots_with_loop.body, e, bind_tc_ok, uncurry_eq, a1, a2]
    rw [add_wide W _ _ (by rw [(ln _).1, (ln _).1]; have := (ln small).2; have := (ln whole).2; omega), bind_tc_ok, (ln _).1, (ln _).1,
      List.range_succ, List.filter_append]
    split <;> rename_i x
    · rw [push_eq _ _ (by rw [vec_val (by rw [List.length_map]; omega), List.length_map]; omega), bind_tc_ok, snoc,
        vec_val (by rw [List.length_map]; omega), List.filter_cons_of_pos (by simpa using t.1 x)]
      simp
    · rw [List.filter_cons_of_neg (by simpa using mt t.2 x)]; simp
  · intro it it' e
    simp only [spread.Program.slots_with_loop.body, e, bind_tc_ok, uncurry_eq, k.terms, claimed]

theorem mapM_length {α β : Type} (f : α → Makes β) (t : List α) (d : Program) : (t.mapM f d).1.length = t.length := by
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton t x ih => rw [mapM_snoc]; simp [ih]
theorem mapM_tag {α β γ : Type} [Inhabited β] (f : α → Makes β) (g : α → β → γ) (l : List α) (c : Program) :
    l.mapM (m := Makes) (fun x d => (g x (f x d).1, (f x d).2)) c = (l.mapIdx fun i x => g x (l.mapM f c).1[i]!, (l.mapM f c).2) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton t x ih =>
    have := mapM_length f t c
    rw [mapM_snoc, mapM_snoc, ih]
    refine Prod.ext (List.ext_getElem (by simp) fun j j1 j2 => ?_) rfl
    simp only [List.getElem_mapIdx]
    by_cases a : j < t.length
    · rw [List.getElem_append_left (by simpa using a), List.getElem_append_left a, List.getElem_mapIdx, getElem!_pos _ j (by omega),
        getElem!_pos (_ ++ _) j (by simp; omega), List.getElem_append_left (by omega)]
    · obtain rfl : j = t.length := by simp at j2; omega
      rw [List.getElem_append_right (by simp), List.getElem_append_right le_rfl, getElem!_pos (_ ++ _) _ (by simp; omega),
        List.getElem_append_right (by omega)]
      simp [this]
/-- A loop that runs f on the items of l and writes each result into the item with its number. -/
theorem mapM_set {α β γ : Type} [Inhabited β] [Inhabited γ] (f : α → Makes β) (l : List α) (g : γ → β → γ) (v : List γ)
    (body : Span × Program × alloc.vec.Vec γ → Result (ControlFlow (Span × Program × alloc.vec.Vec γ) (Program × alloc.vec.Vec γ)))
    (I : ℕ → Program → Prop) (b : Usize) (c : Program) (hb : b.val = l.length) (hv : v.length = l.length) (hl : l.length < 2 ^ 32) (h0 : I 0 c)
    (hI : ∀ k (hk : k < l.length) d, I k d → I (k + 1) (f l[k] d).2)
    (hs : ∀ (i : Usize) (hk : i.val < l.length) it it' d (x : alloc.vec.Vec γ), nextOf it = ok (some i, it') → I i.val d →
      i.val < x.val.length → body (it, d, x) = ok (.cont (it', (f l[i.val] d).2, vec (x.val.set i.val (g x.val[i.val]! (f l[i.val] d).1)))))
    (hd : ∀ it it' d x, nextOf it = ok (none, it') → body (it, d, x) = ok (.done (d, x))) :
    loop body (⟨0#usize, b⟩, c, vec v) = ok ((l.mapM f c).2, vec (v.mapIdx fun i a => g a (l.mapM f c).1[i]!)) ∧ I l.length (l.mapM f c).2 := by
  have len := mapM_length f
  suffices loop body (⟨0#usize, b⟩, c, vec v) ⦃ r => r = ((l.mapM f c).2, vec (v.mapIdx fun i a => g a (l.mapM f c).1[i]!)) ∧
      I l.length (l.mapM f c).2 ⦄ by
    obtain ⟨r, e, rfl, h⟩ := spec_imp_exists this
    exact ⟨e, h⟩
  refine index_loop body (fun k x => x.1 = ((l.take k).mapM f c).2 ∧
    x.2.val = (v.mapIdx fun i a => if i < k then g a ((l.take k).mapM f c).1[i]! else a) ∧ I k x.1) _ _ b _ (by simp)
    ⟨rfl, by rw [vec_val (by omega)]; exact List.ext_getElem (by simp) (by simp), h0⟩ ?_ ?_
  · rintro i it it' ⟨d, x⟩ hi e ⟨h2, h3, h5⟩
    dsimp only at h2 h3 h5
    have hk : i.val < l.length := by omega
    have lx : x.val.length = l.length := by rw [h3]; simp [hv]
    have lt := len (l.take i.val) c
    rw [List.length_take, min_eq_left hk.le] at lt
    rw [hs i hk it it' d x e h5 (by omega)]
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, hI _ hk d h5⟩ <;> dsimp only
    · rw [List.take_succ_eq_append_getElem hk, mapM_snoc, ← h2]
    · rw [vec_val (by simp; omega), List.take_succ_eq_append_getElem hk, mapM_snoc, ← h2, h3]
      refine List.ext_getElem (by simp) fun j j1 j2 => ?_
      have j3 : j < v.length := by simpa using j2
      simp only [List.getElem_set, List.getElem_mapIdx]
      rcases lt_trichotomy j i.val with a | a | a
      · rw [if_neg (by omega), if_pos a, if_pos (by omega), getElem!_pos _ j (by omega), getElem!_pos _ j (by simp; omega),
          List.getElem_append_left (by omega)]
      · subst a
        rw [if_pos rfl, if_pos (by omega), getElem!_pos _ _ (by simpa using j3), getElem!_pos (_ ++ _) _ (by simp; omega),
          List.getElem_append_right (by omega)]
        simp [lt]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rintro it it' ⟨d, x⟩ e ⟨h2, h3, h5⟩
    dsimp only at h2 h3 h5
    rw [hb, List.take_length] at h2 h3
    rw [hd it it' d x e]
    refine (spec_ok _).2 ⟨_, rfl, Prod.ext h2 (vec_eq (h3.trans (List.ext_getElem (by simp) fun j j1 j2 => ?_))), h2 ▸ hb ▸ h5⟩
    simp only [List.getElem_mapIdx]
    rw [if_pos (by simpa [hv] using j2)]

theorem alone_eq (W : Words64) (hw : CheckRing whole) (hc : Sound c n) (k : Kept c d) {m : ℕ} (h : Sound d m) (hm : m + 400 < 2 ^ 32 - 2 ^ 20)
    (small : Ring) {s r : ℕ} (hs : s < c.plan.terms.slots.val) (hr : 0 < r ∧ r ≤ m) :
    spread.Program.alone d whole (alloc.vec.Vec.deref (vec ((linesIn c.plan small).map word)),
      alloc.vec.Vec.deref (vec ((linesIn c.plan whole).map word))) (word s) (word r) =
      ok (⟨vec ((inSlot c.plan (linesIn c.plan small) s).map word), vec ((inSlot c.plan (linesIn c.plan whole) s).map word),
        (opening' whole r s d).1.1, (opening' whole r s d).1.2, (opening' whole r s d).1.1, (opening' whole r s d).1.1⟩, (opening' whole r s d).2) ∧
      Sound (opening' whole r s d).2 (m + 400) ∧ Kept d (opening' whole r s d).2 := by
  have s16 : c.plan.terms.slots.val ≤ 16 := by have := hc.terms; unfold Valid at this; omega
  have es : (word s).val = s := word_val (by omega)
  have er : (word r).val = r := word_val (by omega)
  have rm : room whole (1#usize).val ≤ 256 := room_whole hw 1
  have a := h.apart (m := m + 300) (by omega) .Mask (plain_whole hw) (count := 1#usize) (slot := word s) (copy := none) (by omega) (by simp)
    (by rw [es, k.terms]; exact hs) nofun
  unfold opening'
  refine ⟨?_, a.told (by omega) _ (plain_whole hw) (by show _ + 1 + 2 ≤ _; omega) ⟨by show (word _).val ≤ _; omega, rfl, by simp [bare],
    by simp [bare], rfl⟩, (kept_apart h ..).trans (kept_told a _ (by show 0 < (word _).val; omega))⟩
  unfold spread.Program.alone
  simp only [uncurry_eq, slot_lines hc k, bind_tc_ok, es, apart_eq W h .Mask (plain_whole hw) 1#usize _ _ (by simp)]
  have ep : d.plan.parties = (apart .Mask whole 1#usize (word s) none d).2.plan.parties := rfl
  generalize apart .Mask whole 1#usize (word s) none d = x at *
  rw [ep]
  refine (told_code a _ _ _ _ _ fun p _ e => do
    let (s2, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Step) e.plan.steps p
    ok ((⟨_, _, x.1, p, x.1, x.1⟩ : Alone), { e with plan := { e.plan with steps := back { s2 with slot := word s } } })).trans ?_
  have l := (Sound.lens a).2.1
  dsimp only
  rw [told_steps, show (told (bare (word r) .Open whole 1#usize _) x.2).1.1 = word x.2.plan.steps.val.length from rfl,
    idxMut_last _ _ (by omega), bind_tc_ok]
  rfl

theorem spread_code (W : Words64) {small : Ring} {levels : ℕ} (hw : CheckRing whole) (h : Sound c n) (hn : n ≤ 2 ^ 31 + 2 ^ 23)
    (h1 : c.plan.weighed.val ≤ n) (h3 : levels ≤ 66) (B : List ℕ) (hB : ∀ x ∈ B, 2 ≤ x ∧ x ≤ 8) (h2 : B.length ≤ 66) (S : Bool)
    (far : B ≠ [] ∧ ∃ i ∈ linesIn c.plan small ++ linesIn c.plan whole, Spread.slotAt c.plan i ≠ 0) :
    Program.add_check c whole (vec ((linesIn c.plan small).map word), vec ((linesIn c.plan whole).map word), vec (B.map word), S)
      (word levels) = ok (Spread.spread small whole B S levels c) ∧ Sound (Spread.spread small whole B S levels c) (n + 2 ^ 20) ∧
      Kept c (Spread.spread small whole B S levels c) := by
  obtain ⟨a1, a2, a3⟩ := levels_eq W hw h hn h1 _ hB h2
  have hv := h.terms
  have s16 : c.plan.terms.slots.val ≤ 16 := by unfold Valid at hv; omega
  have x1 : c.plan.weighed + word levels = ok (word (c.plan.weighed.val + levels)) := by
    rw [add_eq _ _ (by rw [word_val (by omega)]; omega), word_val (by omega)]
  have x2 : word (c.plan.weighed.val + levels) + 1#usize = ok (word (c.plan.weighed.val + levels + 1)) := by
    rw [add_eq _ _ (by rw [word_val (by omega)]; scalar_tac), word_val (by omega)]; rfl
  have sp : spread.spreads whole = ok (decide (whole = .K ∨ whole = .F ∨ ∃ n, whole = .L n)) := by unfold spread.spreads; cases whole <;> simp
  unfold Program.add_check Spread.spread
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok, count_eq, cast_card, targets_eq, a1]
  rw [spreads_eq W h a3 small whole B h2, if_pos far]
  generalize B.zipIdx.mapM (fun b => level whole b.1 b.2) c = places at *
  have b2 := a2.need (whole = .K ∨ whole = .F ∨ ∃ n, whole = .L n)
  have b3 : Kept c (need places.2 (whole = .K ∨ whole = .F ∨ ∃ n, whole = .L n)) :=
    ⟨a3.weighed, a3.parties, a3.terms, a3.ties, a3.nodes, a3.late, a3.lines, fun e => a3.refused ((Build.need_refused ..).1 e).1, a3.steps⟩
  unfold spread.Program.spread
  simp only [x1, x2, bind_tc_ok, uncurry_eq, sp, need_eq, decide_eq_true_eq, slotsWith_eq W h b3]
  generalize need places.2 (whole = .K ∨ whole = .F ∨ ∃ n, whole = .L n) = d0 at *
  have cl := claimed_le c.plan small whole
  have c0 := claimed_ne hv small whole
  have cp := fun i hi => claimed_pos hv small whole (i := i) hi
  have ct := fun s hs => claimed_lt (P := c.plan) (a := small) (b := whole) (s := s) hs
  generalize claimed c.plan small whole = L at *
  have vL : (vec (L.map word)).val = L.map word := vec_val (by simp; omega)
  have at' (i : Usize) (hi : i.val < L.length) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) (vec (L.map word)) i = ok (word L[i.val]) := by
    rw [idx _ _ (by simp [vL, hi]), vL]; simp [hi]
  have tl : (allTargets c.plan).length ≤ 32 := listed_le _
  have et : (word (allTargets c.plan).length).val = (allTargets c.plan).length := word_val (by omega)
  have rm := room_whole hw (allTargets c.plan).length
  generalize eR : c.plan.weighed.val + levels + 1 = R
  obtain ⟨e0, i0, k0⟩ := mapM_loop (fun s d => ((⟨vec ((inSlot c.plan (linesIn c.plan small) s).map word),
      vec ((inSlot c.plan (linesIn c.plan whole) s).map word), (opening' whole R s d).1.1, (opening' whole R s d).1.2,
      (opening' whole R s d).1.1, (opening' whole R s d).1.1⟩ : Alone), (opening' whole R s d).2)) L
    (fun (iter1, self1, by_slot1) => spread.Program.spread_loop0.body whole (word R) (vec ((linesIn c.plan small).map word))
      (vec ((linesIn c.plan whole).map word)) (vec (L.map word)) iter1 self1 by_slot1)
    (fun k d => Sound d (n + 244200 + 400 * k) ∧ Kept c d) 0#usize (vec (L.map word)).len d0 (by simp [vL]) (by omega) ⟨b2, b3⟩
    (fun k hk d ⟨a, b⟩ => let y := alone_eq W hw h b a (by omega) small (ct _ (List.getElem_mem hk)) (r := R) (by omega)
      ⟨y.2.1.mono (by omega) (by omega), b.trans y.2.2⟩)
    (fun k hk i it it' d v hi e ⟨a, b⟩ hp => by
      obtain rfl : k = i.val := by simpa using hi.symm
      simp only [spread.Program.spread_loop0.body, e, bind_tc_ok, uncurry_eq, at' i hk,
        (alone_eq W hw h b a (by omega) small (ct _ (List.getElem_mem hk)) (r := R) (by omega)).1, push_eq _ _ hp])
    fun it it' d v e => by simp only [spread.Program.spread_loop0.body, e, bind_tc_ok, uncurry_eq]
  rw [mapM_tag (opening' whole R) fun s y => (⟨vec ((inSlot c.plan (linesIn c.plan small) s).map word),
    vec ((inSlot c.plan (linesIn c.plan whole) s).map word), y.1, y.2, y.1, y.1⟩ : Alone)] at e0 i0 k0
  generalize L.mapM (opening' whole R) d0 = A at *
  obtain ⟨V, eV⟩ : ∃ V, V = L.mapIdx fun i s => (⟨vec ((inSlot c.plan (linesIn c.plan small) s).map word),
    vec ((inSlot c.plan (linesIn c.plan whole) s).map word), A.1[i]!.1, A.1[i]!.2, A.1[i]!.1, A.1[i]!.1⟩ : Alone) := ⟨_, rfl⟩
  have lV : V.length = L.length := by simp [eV]
  rw [← eV] at e0
  have ln (U : List Alone) (hU : U.length = L.length) : (vec U).len.val = L.length := by simp [vec_val (l := U) (by omega), hU]
  obtain ⟨e1, i1, k1⟩ := mapM_set (fun s => apart .Blind whole (word (allTargets c.plan).length) (word s) none) L
    (fun (a : Alone) w => { a with blinds := w }) V
    (fun (iter1, self1, by_slot1) => spread.Program.spread_loop1.body whole (word (allTargets c.plan).length) (vec (L.map word)) iter1 self1 by_slot1)
    (fun k d => Sound d (n + 251000 + 8300 * k) ∧ Kept c d) _ A.2 (ln V lV) lV (by omega)
    ⟨i0.mono (by omega) (by omega), k0⟩
    (fun k hk d ⟨a, b⟩ => ⟨a.apart (by omega) _ (plain_whole hw) (by rw [et]; omega) (by omega)
      (by have := ct _ (List.getElem_mem hk); rw [b.terms, word_val (by omega)]; exact this) nofun, b.trans (kept_apart a ..)⟩)
    (fun i hk it it' d x e ⟨a, b⟩ hx => by
      simp only [spread.Program.spread_loop1.body, e, bind_tc_ok, uncurry_eq, at' i hk,
        apart_eq W a .Blind (plain_whole hw) _ _ _ (show (word (allTargets c.plan).length).val < 2 ^ 32 by omega), idxMut _ _ hx])
    fun it it' d v e => by simp only [spread.Program.spread_loop1.body, e, bind_tc_ok, uncurry_eq]
  generalize L.mapM (fun s => apart .Blind whole (word (allTargets c.plan).length) (word s) none) A.2 = D at *
  have dl := i1.regions_le
  have ef : (word D.2.plan.regions.val.length).val = D.2.plan.regions.val.length := word_val (by omega)
  obtain ⟨e2, i2, k2, -⟩ := mapM_set (fun s => apart .Blind whole (word (allTargets c.plan).length) (word s)
      (if 0 < s then some (word D.2.plan.regions.val.length) else none)) L
    (fun (a : Alone) w => { a with common := w }) (V.mapIdx fun i a => { a with blinds := D.1[i]! })
    (fun (iter1, self1, by_slot1) => spread.Program.spread_loop2.body whole (word (allTargets c.plan).length) (vec (L.map word))
      (word D.2.plan.regions.val.length) iter1 self1 by_slot1)
    (fun k d => Sound d (n + 390000 + 8300 * k) ∧ Kept c d ∧ D.2.plan.regions.val.length + k ≤ d.plan.regions.val.length)
    _ D.2 (ln (V.mapIdx fun i a => { a with blinds := D.1[i]! }) (by simp [lV])) (by simp [lV]) (by omega)
    ⟨i1.mono (by omega) (by omega), k1, le_rfl⟩
    (fun k hk d ⟨a, b, g⟩ => ⟨a.apart (by omega) _ (plain_whole hw) (by rw [et]; omega) (by omega)
      (by have := ct _ (List.getElem_mem hk); rw [b.terms, word_val (by omega)]; exact this)
      (fun i hi => by
        split at hi
        · rename_i x; rw [← Option.some.inj hi, ef]; have := (cp k hk).1 x; omega
        · cases hi), b.trans (kept_apart a ..), by
      have := a.regions_le
      rw [apart_regions, snoc_val _ (by omega)]; simp; omega⟩)
    (fun i hk it it' d x e ⟨a, b, _⟩ hx => by
      have cy : (if i > 0#usize then ok (some (word D.2.plan.regions.val.length)) else ok none : Result (Option Usize)) =
          ok (if 0 < L[i.val] then some (word D.2.plan.regions.val.length) else none) := by
        have : i > 0#usize ↔ 0 < L[i.val] := by rw [cp _ hk, gt_iff_lt, UScalar.lt_equiv]; rfl
        simp only [this]; split <;> rfl
      simp only [spread.Program.spread_loop2.body, e, bind_tc_ok, uncurry_eq, at' i hk, cy,
        apart_eq W a .Blind (plain_whole hw) _ _ _ (show (word (allTargets c.plan).length).val < 2 ^ 32 by omega), idxMut _ _ hx])
    fun it it' d v e => by simp only [spread.Program.spread_loop2.body, e, bind_tc_ok, uncurry_eq]
  generalize L.mapM (fun s => apart .Blind whole (word (allTargets c.plan).length) (word s)
    (if 0 < s then some (word D.2.plan.regions.val.length) else none)) D.2 = G at *
  have f4 := (Nat.succ_le_succ i2.lengths.2.2.2.2).trans_lt (show n + 390000 + 8300 * L.length + 1 < 2 ^ 32 by omega)
  have f5 := i2.mono (m := n + 2 ^ 20) (by omega) (by omega)
  refine ⟨?_, ⟨f5.small, f5.terms, f5.modes, f5.slot, ⟨f5.lengths.1, f5.lengths.2.1, f5.lengths.2.2.1, f5.lengths.2.2.2.1, ?_⟩, f5.sums,
    f5.nodes, f5.publics, f5.steps, f5.lines, f5.ties, f5.numbers, f5.factors, f5.regions, f5.stars, f5.wide, f5.picks, f5.kind⟩,
    k2.weighed, k2.parties, k2.terms, k2.ties, k2.nodes, k2.late, k2.lines, k2.refused, k2.steps⟩
  · unfold spread.Program.spread_loop0 spread.Program.spread_loop1 spread.Program.spread_loop2
    rw [← len_eq D.2.plan.regions] at e2
    refine Forms.bind_eq e0 (Forms.bind_eq e1 (Forms.bind_eq e2 ?_))
    simp only [uncurry_eq, eV, List.mapIdx_mapIdx, Function.comp_def]
    rw [idx _ _ (by rw [vec_val (by simp; omega)]; simpa using c0), bind_tc_ok, push_eq _ _ f4, bind_tc_ok, vec_val (by simp; omega),
      getElem!_pos _ _ (by simpa using c0), List.getElem_mapIdx, new_eq]
    rfl
  · have := i2.lengths.2.2.2.2
    show (snoc _ _).val.length ≤ _
    rw [snoc_val _ f4, List.length_append, List.length_singleton]; omega

end Rows
end Refine.SeedEngine.Batch.Build.Code
