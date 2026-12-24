import Refine.Gyre.Proof.LeadBase
/-! # coordinator.rs: objections -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

theorem cast_u32_u8 (b : U8) : (UScalar.cast .U32 b).val = b.val := by scalar_tac
theorem vec_cut (v : Str) (i j : Usize) {a n : ℕ} (hi : i.val = a) (hj : j.val = a + n) (h : a + n ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v ⟨i, j⟩ ⦃ s => bytes s.val = Party.cut (bytes v.val) a n ⦄ := by
  step as ⟨s, hs⟩
  rw [hs, hi, hj]; exact cut_slice ..
theorem first_byte (b : Str) (h : bytes b.val ≠ []) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) b 0#usize ⦃ x =>
    (bytes b.val).head? = some (byte x) ⦄ := by
  have : 0 < b.val.length := by rw [← bytes_length]; exact List.length_pos_iff.2 h
  exact spec_mono (vec_get b 0#usize this) fun x e => by
    rw [e, List.head?_eq_getElem?, bytes, List.getElem?_map, List.getElem?_eq_getElem this]; rfl
/-- The test of a bare end. -/
theorem when_ended {β : Type} (b : Str) (k : task.Kind) {X Y : Result β} {Q : β → Prop} (hx : bytes b.val = [7] ∧ kind k ≠ .keygen → X ⦃ Q ⦄)
    (hy : ¬ (bytes b.val = [7] ∧ kind k ≠ .keygen) → Y ⦃ Q ⦄) : (if alloc.vec.Vec.len b = 1#usize then do
      let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) b 0#usize
      if i = message.DONE then do
        let c ← core.cmp.PartialEq.ne.trait_default task.Kind.Insts.CoreCmpPartialEqKind k task.Kind.Keygen
        if c then X else Y
      else Y else Y) ⦃ Q ⦄ := by
  have s7 : byte message.DONE = 7 := by unfold message.DONE; rfl
  refine when_both (fun l => ?_) fun l => hy fun h => l (by have := congrArg List.length h.1; rw [bytes_length] at this; scalar_tac)
  have l : (bytes b.val).length = 1 := by rw [bytes_length]; scalar_tac
  obtain ⟨a, e⟩ := List.length_eq_one_iff.1 l
  refine spec_bind (first_byte b (by rw [e]; nofun)) fun x hq => when_both (fun q => ?_) fun q => hy fun h => q (byte_injective (by
    rw [h.1] at hq; exact (Option.some.inj hq).symm.trans s7.symm))
  rw [e, q, s7] at hq
  rw [kind_ne, bind_tc_ok]
  exact when_both (fun c => hx ⟨e.trans (congrArg (fun a => [a]) (Option.some.inj hq)), by revert c; cases k <;> simp [kind, kindIdx]⟩) fun c => hy fun h => c (by revert h; cases k <;> simp [kind, kindIdx])
theorem head_spec (s : Slice U8) (h : 2 ≤ s.val.length) : coordinator.head s ⦃ r => r.val = keyOf (bytes s.val) ⦄ := by
  unfold coordinator.head
  simp only [lift, bind_tc_ok]
  refine spec_bind (slice_get s _ (by simp; omega)) fun a ea => ?_
  have := cast_u32_u8 a; have := a.hBounds
  step as ⟨x, hx⟩
  refine spec_bind (slice_get s _ (by simp; omega)) fun b eb => ?_
  have := cast_u32_u8 b; have := b.hBounds
  step as ⟨y, hy⟩
  rw [keyOf, codeOf, pairOf, bytes_getD (by omega), bytes_getD (by omega)]
  simp only [ea, eb] at *
  scalar_tac
theorem file_at {l : List Bytes} (h : Rising l) {r : Bytes} (hr : 2 ≤ r.length) {k : ℕ} (h1 : ∀ x ∈ l.take k, keyOf x ≤ keyOf r)
    (h2 : ∀ x ∈ l.drop k, keyOf r < keyOf x) : file l r = l.take k ++ r :: l.drop k := by
  induction l generalizing k with
  | nil => simp [file]
  | cons a l ih =>
    have e := take_two_lt (x := r) (y := a) hr (by rw [h.1 a (List.mem_cons_self ..)]; omega)
    unfold file
    rw [List.orderedInsert_cons]
    cases k with
    | zero => rw [if_pos (e.2 (h2 a (List.mem_cons_self ..)))]; rfl
    | succ k =>
      rw [if_neg (by rw [e]; exact (h1 a (List.mem_cons_self ..)).not_gt)]
      exact congrArg (a :: ·) (ih ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.1 h.2).2⟩
        (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) h2)
theorem file_spec (hW : Words64) (c : Coordinator) (r : Slice U8) (h : Rising (strings c.book.objections)) (hr : r.val.length = 4629) :
    Coordinator.file c r ⦃ c' => ∃ v, c' = { c with book := { c.book with objections := v } } ∧
      strings v = file (strings c.book.objections) (bytes r.val) ⦄ := by
  unfold Coordinator.file Coordinator.file_loop
  have := links_max hW
  generalize hl : strings c.book.objections = l at h
  have ll : c.book.objections.val.length = l.length := by rw [← hl]; simp [strings]
  have := h.length
  step as ⟨v, hv⟩
  refine spec_bind (vec_push _ _ (by omega)) fun v1 e1 => ?_
  have l1 : v1.val.length = l.length + 1 := by rw [e1, List.length_append, ll]; rfl
  step as ⟨k, hk⟩
  refine spec_bind (loop.spec_decr_nat (fun s : alloc.vec.Vec Str × Usize => s.2.val)
    (fun s => s.2.val ≤ l.length ∧ strings s.1 = l.take s.2.val ++ bytes r.val :: l.drop s.2.val ∧ ∀ x ∈ l.drop s.2.val, keyOf (bytes r.val) < keyOf x)
    (fun v : alloc.vec.Vec Str => strings v = file l (bytes r.val)) _ _ ?_ ?_) fun v2 e2 => (spec_ok _).2 ⟨v2, rfl, e2⟩
  swap
  · have : k.val = l.length := by simp at hk; omega
    dsimp only
    rw [this, List.take_length, List.drop_length]
    exact ⟨le_rfl, by rw [← hl]; simp [strings, e1, hv], nofun⟩
  rintro ⟨w, j⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have rl : 2 ≤ (bytes r.val).length := by simp [hr]
  have lw : w.val.length = l.length + 1 := by have := congrArg List.length h2; simp [strings] at this; omega
  unfold Coordinator.file_loop.body
  split
  swap; · exact (spec_ok _).2 (show strings w = _ by rw [h2, file_at h rl (k := j.val) (by rw [show j.val = 0 by scalar_tac]; nofun) h3])
  have j0 : 0 < j.val := by scalar_tac
  step as ⟨i, ei⟩
  have hi : i.val < l.length := by omega
  have tk : l.take j.val = l.take i.val ++ [l[i.val]] := by rw [show j.val = i.val + 1 by omega, take_succ_getElem _ hi]
  have a1 : bytes (w.val[i.val]'(by omega)).val = l[i.val] := by
    rw [← strings_getD _ (by omega), h2, tk, List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]; simp [hi.le]
  have a2 : bytes (w.val[j.val]'(by omega)).val = bytes r.val := by
    rw [← strings_getD _ (by omega), h2, List.getD_append_right _ _ _ _ (by simp)]; simp [h1]
  have b1 := h.1 _ (List.getElem_mem hi)
  refine spec_bind (vec_get _ i (by omega)) ?_
  rintro _ rfl
  refine spec_bind (head_spec _ (by rw [deref_val, ← bytes_length, a1, b1]; omega)) fun x ex => spec_bind (vec_get _ j (by omega)) ?_
  rintro _ rfl
  refine spec_bind (head_spec _ (by rw [deref_val, ← bytes_length, a2]; exact rl)) fun y ey => ?_
  rw [deref_val, a1] at ex; rw [deref_val, a2] at ey
  split
  · simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    step as ⟨i3, e3⟩
    refine spec_bind (core.slice.Slice.swap_spec w.slice i3 j (show _ < w.val.length by omega) (show _ < w.val.length by omega)) ?_
    rintro s ⟨s1, s2, s3, s4⟩
    rw [show w.slice.val = w.val from rfl, show i3.val = i.val by omega] at s2 s3 s4
    replace s1 : s.val.length = l.length + 1 := s1.trans lw
    step as ⟨k1, ek⟩
    have e : k1.val = i.val := by omega
    have dr : l.drop i.val = l[i.val] :: l.drop j.val := by rw [show j.val = i.val + 1 by omega, List.drop_eq_getElem_cons hi]
    refine ⟨by omega, ?_, ?_, by omega⟩
    · show s.val.map (bytes ·.val) = _
      have g (v : List Str) (n) (hn : n < v.length) : (v.map (bytes ·.val))[n]? = some (bytes v[n]!.val) := by simp [hn]
      have li : (l.take i.val).length = i.val := by simp [hi.le]
      have w2 : w.val.map (bytes ·.val) = l.take i.val ++ l[i.val] :: bytes r.val :: l.drop j.val := by
        rw [show w.val.map (bytes ·.val) = _ from h2, tk, List.append_assoc]; rfl
      rw [e, dr]
      refine List.ext_getElem? fun n => ?_
      by_cases c : l.length + 1 ≤ n
      · rw [List.getElem?_eq_none (by simpa [s1] using c), List.getElem?_eq_none (by simp; omega)]
      rw [g _ n (by omega)]
      by_cases c1 : n = i.val
      · rw [c1, s2, getElem!_pos _ _ (by omega), a2, List.getElem?_append_right li.le, li, Nat.sub_self]; rfl
      by_cases c2 : n = j.val
      · rw [c2, s3, getElem!_pos _ _ (by omega), a1, List.getElem?_append_right (by omega), li, show j.val - i.val = 1 by omega]; rfl
      rw [s4 n c1 c2, ← g _ n (by omega), w2]
      rcases lt_or_ge n i.val with c3 | c3
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      · obtain ⟨m, rfl⟩ : ∃ m, n = i.val + (m + 2) := ⟨n - i.val - 2, by omega⟩
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), li, Nat.add_sub_cancel_left]; rfl
    · rw [e, dr]
      exact fun z hz => (List.mem_cons.1 hz).elim (· ▸ by scalar_tac) (h3 z)
  · refine (spec_ok _).2 (show strings w = _ by
      rw [h2, file_at h rl (k := j.val) (fun z hz => ?_) h3]
      rw [tk] at hz
      have : keyOf l[i.val] ≤ keyOf (bytes r.val) := by scalar_tac
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨n, hn, rfl⟩ := List.mem_take_iff_getElem.1 hz
        exact (List.pairwise_iff_getElem.1 h.2 n i.val (by omega) hi (by omega)).le.trans this
      · rwa [List.mem_singleton.1 hz])
theorem key_at (v : alloc.vec.Vec Str) (h : Rising (strings v)) (k : Usize) (hk : k.val < v.val.length) :
    coordinator.code_at v.deref k ⦃ r => r.val = keyOf (bytes v.val[k.val].val) ⦄ := by
  unfold coordinator.code_at
  have hl := h.1 _ (List.mem_map_of_mem (f := fun x : Str => bytes x.val) (List.getElem_mem hk))
  rw [bytes_length] at hl
  have rd : Slice.index_usize v.deref k ⦃ x => x = v.val[k.val] ⦄ := spec_mono (slice_get _ k (by simpa using hk)) fun _ e => by simpa using e
  refine when_pos (by simpa [UScalar.lt_equiv] using hk) (spec_bind rd ?_)
  rintro _ rfl
  simp only [lift, bind_tc_ok]
  refine spec_bind (vec_get _ _ (by simp; omega)) fun a ea => spec_bind rd ?_
  rintro _ rfl
  refine spec_bind (vec_get _ _ (by simp; omega)) fun b eb => ?_
  have := cast_u32_u8 a; have := a.hBounds; have := cast_u32_u8 b; have := b.hBounds
  refine spec_mono (code_spec _ _ (by scalar_tac) (by scalar_tac)) fun y ey => ?_
  rw [ey, cast_u32_u8, cast_u32_u8, keyOf, codeOf, pairOf, bytes_getD (by omega), bytes_getD (by omega), ea, eb]; rfl
theorem unfiled_spec (c : Coordinator) (h : Rising (strings c.book.objections)) (s : Slice U32) (hs : (nats s.val).Nodup) :
    Coordinator.unfiled c s ⦃ n => n.val = ((nats s.val).filter (· ∉ (strings c.book.objections).map keyOf)).length ⦄ := by
  unfold Coordinator.unfiled Coordinator.unfiled_loop
  have nd : ((strings c.book.objections).map keyOf).Nodup := (List.pairwise_map.2 h.2).imp Nat.ne_of_lt
  have ll : ((strings c.book.objections).map keyOf).length = c.book.objections.val.length := by simp [strings]
  refine index_loop _ (fun k (n : Usize) => n.val = ((nats s.val).filter (· ∉ ((strings c.book.objections).map keyOf).take k)).length) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro j it it' n hj e hn
    have hj : j.val < c.book.objections.val.length := by simpa using hj
    have nm : ((strings c.book.objections).map keyOf)[j.val]'(ll ▸ hj) ∉ ((strings c.book.objections).map keyOf).take j.val := by
      have := nd.sublist (List.take_sublist (j.val + 1) _)
      rw [take_succ_getElem _ (ll ▸ hj), List.nodup_append] at this
      exact fun m => this.2.2 _ m _ (List.mem_singleton.2 rfl) rfl
    have one := lacks_one hs nm
    rw [take_succ_getElem _ (ll ▸ hj)]
    simp only [Coordinator.unfiled_loop.body, e, bind_tc_ok]
    refine spec_bind (key_at _ h j hj) fun x ex => spec_bind (place_absent s x) fun i ⟨i1, i2⟩ => ?_
    rw [show ((strings c.book.objections).map keyOf)[j.val]'(ll ▸ hj) = x.val by simp [strings, ex]] at one ⊢
    refine when_both (fun q => ?_) fun q => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · rw [if_pos (by by_contra m; have := i1.2 m; scalar_tac)] at one
      exact spec_bind (Usize.sub_spec (by simp; omega)) fun m ⟨e1, _⟩ => (spec_ok _).2 ⟨_, rfl, by simp at e1; omega⟩
    · rw [if_neg (i1.1 (by have : ¬ i.val < s.val.length := by simpa [UScalar.lt_equiv] using q
                           omega))] at one; omega
  · rintro it it' n e h
    simp only [Coordinator.unfiled_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [strings])] at h⟩
theorem files_spec (hW : Words64) (c : Coordinator) (b : Str) (v : alloc.vec.Vec U32) (h : Rising (strings c.book.objections))
    (hr : Rising (filings (bytes b.val) v.val.length)) (hv : nats v.val = (filings (bytes b.val) v.val.length).map keyOf)
    (hl : 1 + v.val.length * 4629 ≤ b.val.length) : Coordinator.impl.objections_loop0_loop1 ⟨0#usize, alloc.vec.Vec.len v⟩ c b v ⦃ c' =>
      ∃ w, c' = { c with book := { c.book with objections := w } } ∧
        strings w = (unheld (book c.book) (bytes b.val) v.val.length).foldl file (strings c.book.objections) ⦄ := by
  unfold Coordinator.impl.objections_loop0_loop1
  have := b.property
  refine index_loop _ (fun k (c' : Coordinator) => ∃ w, c' = { c with book := { c.book with objections := w } } ∧
    strings w = (unheld (book c.book) (bytes b.val) k).foldl file (strings c.book.objections)) _ _ _ _ (by simp) ⟨_, rfl, rfl⟩ ?_ ?_
  swap
  · rintro it it' c' e h
    simp only [Coordinator.impl.objections_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro j it it' _ hj e ⟨w, rfl, hw⟩
  have hj : j.val < v.val.length := by simpa using hj
  have nx : filings (bytes b.val) (j.val + 1) = filings (bytes b.val) j.val ++ [Party.cut (bytes b.val) (1 + j.val * 4629) 4629] := by
    rw [filings, List.range_succ, List.map_append]; rfl
  have sub : (filings (bytes b.val) (j.val + 1)).Sublist (filings (bytes b.val) v.val.length) := (List.range_sublist.2 hj).map _
  rw [nx] at sub
  have up := (List.pairwise_append.1 (hr.2.sublist sub)).2.2
  have sub' := (List.sublist_append_left ..).trans sub
  obtain ⟨r1, r2⟩ := Rising.unheld (k := book c.book) ⟨fun x hx => hr.1 x (sub'.subset hx), hr.2.sublist sub'⟩ h
  rw [show List.foldl file (book c.book).objections _ = strings w from hw.symm] at r1 r2
  have ej : v.val[j.val].val = keyOf (Party.cut (bytes b.val) (1 + j.val * 4629) 4629) := by
    have := congrArg (·[j.val]?) hv
    simpa [nats, filings, hj, Party.sigBytes] using this
  have : (j.val + 1) * 4629 ≤ v.val.length * 4629 := Nat.mul_le_mul_right _ hj
  rw [unheld, nx, List.filter_append, List.foldl_append, ← unheld, ← hw]
  simp only [Coordinator.impl.objections_loop0_loop1.body, e, bind_tc_ok]
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i ei => ?_
  refine spec_bind (Pₘ := fun s : Slice U32 => s.val = [v.val[j.val]]) (by
    step as ⟨s, hs⟩
    rw [hs, ei]; simp [List.slice, List.take_one, List.head?_drop, hj]) fun s hs => ?_
  refine spec_bind (unfiled_spec _ r1 s (by simp [hs, nats])) fun n en => ?_
  have k : n = 1#usize ↔ ¬ (book c.book).Holds (pairOf (Party.cut (bytes b.val) (1 + j.val * 4629) 4629)) := by
    rw [UScalar.eq_equiv, en, hs, holds_iff_key, show nats [v.val[j.val]] = [_] from congrArg (fun x => [x]) ej, List.filter_singleton]
    have : keyOf (Party.cut (bytes b.val) (1 + j.val * 4629) 4629) ∈ (strings w).map keyOf ↔
        ∃ x ∈ (book c.book).objections, keyOf x = keyOf (Party.cut (bytes b.val) (1 + j.val * 4629) 4629) := by
      rw [List.mem_map]
      exact ⟨fun ⟨x, hx, q⟩ => ((r2 x).1 hx).elim (⟨x, ·, q⟩) fun m => absurd q (up x (List.mem_filter.1 m).1 _ (List.mem_singleton.2 rfl)).ne,
        fun ⟨x, hx, q⟩ => ⟨x, (r2 x).2 (.inl hx), q⟩⟩
    rw [← this]
    by_cases m : keyOf (Party.cut (bytes b.val) (1 + j.val * 4629) 4629) ∈ (strings w).map keyOf <;> simp [m]
  refine when_both (fun q => ?_) fun q => (spec_ok _).2 ⟨_, rfl, w, rfl, by rw [List.filter_cons_of_neg (by simpa using mt k.2 q)]; rfl⟩
  rw [List.filter_cons_of_pos (by simpa using k.1 q)]
  refine spec_bind objection_bytes_spec fun i ei => ?_
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_bind objection_bytes_spec fun i4 e4 => ?_
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  refine spec_bind (vec_cut b i2 i6 (a := 1 + j.val * 4629) (n := 4629) (by rw [e2, e1, ei]) (by rw [e6, e5, e3, e4]; omega)
    (by omega)) fun s hs => ?_
  refine spec_bind (file_spec hW _ s r1 (by rw [← bytes_length, hs]; simp [Party.cut]; omega)) ?_
  rintro _ ⟨w', rfl, hw'⟩
  exact (spec_ok _).2 ⟨_, rfl, w', rfl, by rw [hw', hs]; rfl⟩
theorem count_by_spec (v : alloc.vec.Vec Str) (p : U32) (hp : p.val < 256) (h : Rising (strings v)) :
    Coordinator.impl.objections_loop0_loop0 ⟨0#usize, alloc.vec.Vec.len v⟩ v p 0#usize ⦃ n =>
      n.val = (strings v).countP (·.head? = some (Party.byte p.val)) ⦄ := by
  unfold Coordinator.impl.objections_loop0_loop0
  have := v.property
  have ll : (strings v).length = v.val.length := by simp [strings]
  refine index_loop _ (fun k (n : Usize) => n.val = ((strings v).take k).countP (·.head? = some (Party.byte p.val))) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro j it it' n hj e hn
    have hj : j.val < v.val.length := by simpa using hj
    have le : n.val ≤ j.val := hn ▸ List.countP_le_length.trans (List.length_take_le ..)
    have hl := h.1 _ (List.mem_map_of_mem (f := fun x : Str => bytes x.val) (List.getElem_mem hj))
    simp only [Coordinator.impl.objections_loop0_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (vec_get _ j hj) ?_
    rintro _ rfl
    refine spec_bind (first_byte _ (List.length_pos_iff.1 (by omega))) fun a ha => ?_
    have c : (bytes v.val[j.val].val).head? = some (Party.byte p.val) ↔ UScalar.cast .U32 a = p := by
      rw [ha]; simp [UScalar.eq_equiv, cast_u32_u8, Fin.ext_iff, Party.byte, Nat.mod_eq_of_lt hp]
    have b : ∀ q : Bool, (UScalar.cast_fromBool .Usize q).val = if q then 1 else 0 := fun q => by
      cases q
      exacts [Nat.zero_mod _, Nat.mod_eq_of_lt (Nat.one_lt_two_pow UScalarTy.Usize.numBits_nonzero)]
    have := b (decide (UScalar.cast .U32 a = p))
    refine spec_bind (Usize.add_spec (by split at this <;> omega)) fun m hm => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hm, this, hn, take_succ_getD _ [] (ll ▸ hj), strings_getD _ hj, List.countP_append]
    simp [c]
  · rintro it it' n e h
    simp only [Coordinator.impl.objections_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at h⟩
theorem objections_of_spec (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (p : U32) (hp : p.val < 256) (b : Slice U8) :
    Coordinator.objections_of c p b ⦃ r => r.map (nats ·.val) = ((Party.objections O d.task.who d.members (bytes b.val) 1).filter fun l =>
      l ≠ [] ∧ ∀ y ∈ l, y.1 = p.val ∧ y ∉ d.batch.objections).map (·.map codeOf) ⦄ := by
  unfold Coordinator.objections_of
  refine spec_bind (objections_at_spec _ _ b 1#usize (fun j hj => hi.entry hf (hf.members.2 _ (by
    rw [← hi.members]; exact List.mem_map_of_mem (by simpa using hj)))) (hi.keyed hf) hA) fun o ho => ?_
  rw [deref_val, hi.members, ← hi.task.who, show (1#usize).val = 1 from rfl] at ho
  cases e : Party.objections O d.task.who d.members (bytes b.val) 1 with
  | none => rw [e] at ho; obtain rfl : o = none := by simpa using ho
            simp
  | some l =>
  rw [e] at ho
  obtain ⟨v, rfl, hv⟩ := Option.map_eq_some_iff.1 ho
  have small := (objections_some e).2.2
  have ll : v.val.length = l.length := by simpa using congrArg List.length hv
  simp only [branch_some, bind_tc_ok]
  step as ⟨b0, e0⟩
  unfold Coordinator.objections_of_loop
  refine spec_bind (all_loop _ (fun j => ∀ y ∈ l[j]?, y.1 = p.val ∧ y ∉ d.batch.objections) _ _ _ (by simp) ?_
    fun it it' x e => by simp [Coordinator.objections_of_loop.body, e]) fun r hr => ?_
  · rintro j it it' x - hj e
    have hj : j.val < v.val.length := by simpa using hj
    have cj : v.val[j.val].val = 256 * (l[j.val]'(ll ▸ hj)).1 + (l[j.val]'(ll ▸ hj)).2 := by
      have := congrArg (·[j.val]?) hv; simpa [nats, hj, ll ▸ hj] using this
    obtain ⟨s1, s2, -⟩ := small _ (List.getElem_mem (ll ▸ hj))
    simp only [Coordinator.objections_of_loop.body, e, bind_tc_ok, List.getElem?_eq_getElem (ll ▸ hj), Option.mem_def, Option.some.injEq,
      forall_eq']
    split
    swap; · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
    refine spec_bind (vec_get _ j hj) ?_
    rintro _ rfl
    step as ⟨i1, e1⟩
    have e1 : i1.val = (l[j.val]'(ll ▸ hj)).1 := by rw [e1, cj]; omega
    split <;> rename_i q
    swap; · exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun h => q (UScalar.eq_of_val_eq (e1.trans h.2.1))⟩
    subst q
    refine spec_bind (vec_get _ j hj) ?_
    rintro _ rfl
    step as ⟨i3, e3⟩
    have e3 : i3.val = (l[j.val]'(ll ▸ hj)).2 := by rw [e3, cj]; omega
    refine spec_bind (objected_spec _ _ hi.batch i3 i1 (by omega) hp) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e1, e3] at hy
    rw [decide_eq_true_eq, hy]
    exact ⟨fun h => ⟨‹_›, e1.symm, h⟩, fun h => h.2.2⟩
  have k : r = true ↔ l ≠ [] ∧ ∀ y ∈ l, y.1 = p.val ∧ y ∉ d.batch.objections := by
    rw [hr, e0]
    refine and_congr (by simp [← List.length_eq_zero_iff, ll]) ⟨fun h y hy => ?_, fun h j _ _ y hy => h y (List.mem_of_getElem? hy)⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    exact h j (by simp) (by simpa [ll] using hj) _ (List.getElem?_eq_getElem hj)
  split
  · exact (spec_ok _).2 (by rw [Option.filter_some, if_pos (decide_eq_true (k.1 ‹_›))]; exact congrArg some hv)
  · exact (spec_ok _).2 (by rw [Option.filter_some, if_neg (by rw [decide_eq_true_eq]; exact mt k.2 ‹_›)]; rfl)
theorem said_take (a : List (U32 × Str)) {k : ℕ} (hk : k < a.length) :
    (said a).take (k + 1) = (said a).take k ++ [(a[k].1.val, bytes a[k].2.val)] := by
  rw [take_succ_getElem _ (by simpa [said] using hk)]; simp [said]
theorem said_mem (a : List (U32 × Str)) {k : ℕ} (hk : k < a.length) : (a[k].1.val, bytes a[k].2.val) ∈ said a :=
  List.mem_map_of_mem (f := fun a : U32 × Str => (a.1.val, bytes a.2.val)) (List.getElem_mem hk)
theorem objections_spec (hW : Words64) (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (a : Slice (U32 × Str)) (ha : Ans d (said a.val))
    (h0 : d.log.length ≤ 2 → d.objections = []) : Coordinator.impl.objections c a ⦃ b c' =>
      Mirrors c' (d.object O (said a.val)) ∧ Keeps c c' ∧ (b = true ↔ (d.object O (said a.val)).Objected) ⦄ := by
  unfold Coordinator.impl.objections Coordinator.impl.objections_loop0
  have := links_max hW
  have last (c' : Coordinator) (h : Mirrors c' (d.object O (said a.val))) (k : Keeps c c') : (if alloc.vec.Vec.len c'.log = 2#usize then do
      let b ← alloc.vec.Vec.is_empty Global c'.objections
      ok (decide (¬ b), c') else ok (false, c')) ⦃ b c' =>
      Mirrors c' (d.object O (said a.val)) ∧ Keeps c c' ∧ (b = true ↔ (d.object O (said a.val)).Objected) ⦄ := by
    unfold Party.Lead.Objected
    rw [← h.length]
    split <;> rename_i q
    · step as ⟨b, hb⟩
      have := congrArg List.length h.objections
      refine ⟨h, k, ?_⟩
      simp only [nats_length, List.length_map] at this
      simp [hb, show c'.log.val.length = 2 by scalar_tac, ← List.length_eq_zero_iff, this]
    · exact (spec_ok _).2 ⟨h, k, by simp; exact fun e => absurd (by scalar_tac) q⟩
  by_cases h2 : d.log.length = 2
  swap
  · refine spec_bind (index_loop _ (fun _ c' => c' = c) (fun c' => c' = c) _ _ _ (by simp) rfl ?_ ?_) fun c' e =>
      e ▸ last c (by rw [object_eq, if_pos h2]; exact hi) (.refl c)
    · rintro k it it' _ hk e rfl
      have hk : k.val < a.val.length := by simpa using hk
      simp only [Coordinator.impl.objections_loop0.body, e, bind_tc_ok]
      exact spec_bind (slice_get a k hk) fun x _ => spec_bind (slice_get a k hk) fun y _ =>
        when_neg (by have := hi.length; scalar_tac) ((spec_ok _).2 ⟨_, rfl, rfl⟩)
    · rintro it it' _ e rfl
      simp [Coordinator.impl.objections_loop0.body, e]
  have o0 := h0 h2.le
  refine spec_bind (index_loop _ (fun k c' => Mirrors c' ((((said a.val).take k).filter (·.2.head? = some 11)).foldl (objectStep O) d) ∧ Keeps c c')
    (fun c' => Mirrors c' (d.object O (said a.val)) ∧ Keeps c c') _ _ _ (by simp) ⟨hi, .refl c⟩ ?_ ?_) fun c' h => last c' h.1 h.2
  swap
  · rintro it it' c' e h
    simp only [Coordinator.impl.objections_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [said]), ← if_neg (c := d.log.length ≠ 2) (by omega) (t := d) (e := List.foldl _ _ _), ← object_eq] at h
  rintro k it it' c' hk e ⟨m, kp⟩
  have hk : k.val < a.val.length := by simpa using hk
  have hm := said_mem a.val hk
  have rise := ha.1.1
  rw [← List.take_append_drop (k.val + 1) (said a.val), said_take _ hk, List.map_append, List.map_append] at rise
  obtain ⟨r1, -, r2⟩ := List.pairwise_append.1 (List.pairwise_append.1 rise).1
  obtain ⟨f, fl, fo⟩ := hf.objects (a := ((said a.val).take k.val).filter (·.2.head? = some 11)) (r1.sublist (List.filter_sublist.map _))
    (by rw [o0]; nofun)
  rw [said_take _ hk, List.filter_append, List.foldl_append]
  generalize List.foldl (objectStep O) d _ = d' at m f fl fo ⊢
  simp only [Coordinator.impl.objections_loop0.body, e, bind_tc_ok]
  refine spec_bind (slice_get a k hk) ?_
  rintro ⟨p, _⟩ e1
  refine spec_bind (slice_get a k hk) ?_
  rintro ⟨_, b⟩ e2
  rw [show a.val[k.val].1 = p by rw [← e1], show a.val[k.val].2 = b by rw [← e2]] at hm r2 ⊢
  have l2 : d'.log.length = 2 := fl.length.trans h2
  have pm : p.val ∈ d'.members := by rw [fl.rest]; exact ha.1.2 _ (List.mem_map_of_mem (f := (·.1)) hm)
  have pl := f.members.2 _ pm
  have p8 : p.val < 256 := by have := f.entry pl; omega
  refine when_pos (by have := m.length; scalar_tac) <| spec_bind (first_byte b (ha.2 _ hm).1) fun x hx => ?_
  have ob : x = message.OBJECT ↔ (bytes b.val).head? = some 11 := by
    rw [hx, Option.some.injEq, show (11 : Fin 256) = byte message.OBJECT by unfold message.OBJECT; rfl, byte_injective.eq_iff]
  split <;> rename_i q
  swap; · exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simpa using mt ob.2 q)]; exact ⟨m, kp⟩⟩
  rw [List.filter_cons_of_pos (by simpa using ob.1 q), List.filter_nil, List.foldl_cons, List.foldl_nil]
  have named : (do let self1 ← Coordinator.name c' p; ok (cont (it', self1)) : Result (ControlFlow (Span × Coordinator) Coordinator)) ⦃ r =>
      ∃ s', r = cont (it', s') ∧ Mirrors s' (d'.name [p.val]) ∧ Keeps c s' ⦄ :=
    spec_bind (name_spec m f p pl) fun s h => (spec_ok _).2 ⟨_, rfl, h.1, kp.trans h.2⟩
  refine spec_bind (count_by_spec _ p p8 (m.filed ▸ f.rising)) fun n en => spec_bind (objections_of_spec hA m f p p8 _) fun o ho => ?_
  rw [m.filed] at en
  rw [deref_val] at ho
  unfold objectStep
  dsimp only
  cases el : Party.objections O d'.task.who d'.members (bytes b.val) 1 with
  | none => rw [el] at ho; obtain rfl : o = none := by simpa using ho
            exact named
  | some l =>
  rw [el, Option.filter_some] at ho
  dsimp only
  split at ho <;> rename_i g
  swap
  · obtain rfl : o = none := by simpa using ho
    rw [if_neg (fun h => g (decide_eq_true ⟨h.1, h.2.1⟩))]; exact named
  obtain ⟨v, rfl, hv⟩ := Option.map_eq_some_iff.1 ho
  replace g := of_decide_eq_true g
  have lv : (alloc.vec.Vec.len v).val = l.length := by simpa using congrArg List.length hv
  obtain ⟨e1, r1, e3, -⟩ := objections_records el
  have lv' : v.val.length = l.length := lv
  have ev : nats v.val = (filings (bytes b.val) l.length).map keyOf := hv.trans ((congrArg (List.map codeOf) e1).trans List.map_map)
  refine spec_bind (unfiled_spec c' (m.filed ▸ f.rising) _ (by
    rw [deref_val, ev]; exact (List.pairwise_map.2 r1.2).imp Nat.ne_of_lt)) fun u eu => ?_
  have eu : u.val = (l.filter (¬ d'.book.Holds ·)).length := by
    rw [eu, deref_val, ev, m.filed]
    conv_rhs => rw [e1]
    simp only [List.filter_map, List.length_map]
    exact congrArg _ (List.filter_congr fun x _ => by simp [holds_iff_key])
  have := List.length_filter_le (fun y => ¬ d'.book.Holds y) l
  clear e1
  have := f.rising.length; have := List.countP_le_length (p := fun r : Bytes => decide (r.head? = some (Party.byte p.val))) (l := d'.book.objections)
  have : (bytes b.val).length < 2 ^ 40 := (ha.2 _ hm).2
  have fv := m.batch.f
  refine spec_bind (Usize.add_spec (by omega)) fun i4 e4 => ?_
  split <;> rename_i q
  swap; · rw [if_neg (fun h => q (by have := h.2.2; scalar_tac))]; exact named
  rw [if_pos ⟨g.1, g.2, by scalar_tac⟩]
  refine spec_bind (files_spec hW c' b v (m.filed ▸ f.rising) (lv' ▸ r1) (lv' ▸ ev) (by simpa [lv'] using e3)) ?_
  rintro _ ⟨w, rfl, hw⟩
  have lo : c'.objections.val.length ≤ 65536 := by
    have := (List.Nodup.subperm (f.objections.1.imp Nat.ne_of_lt) fun i hi => (List.mem_range.2 (by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
      have := f.entry (f.members.2 _ (f.objections.2 y hy).1); have := f.entry (f.members.2 _ (f.objections.2 y hy).2)
      unfold codeOf; omega) : i ∈ List.range 65536)).length_le
    rw [← m.objections] at this; simpa using this
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp at lv ⊢; omega)) fun v1 ev => ?_
  have l1 : (1#usize).val < c'.log.val.length := by rw [m.length, l2]; decide
  refine spec_bind (vec_set _ _ l1) ?_
  rintro ⟨y, back⟩ ⟨ey, hb⟩
  have he : d'.log[1]? = some (entry y) := by rw [← m.log, List.getElem?_map, ey]; exact congrArg _ (List.getElem?_eq_getElem l1)
  have rl : y.replies.val.length = d'.batch.listed.length := by simpa [entry] using (f.log _ (List.mem_of_getElem? he)).2.2
  refine spec_bind (place_listed m.batch f p) fun i ei => spec_bind (vec_set _ i (by rw [rl, ei]; exact f.place pl)) ?_
  rintro ⟨_, back1⟩ ⟨-, hb1⟩
  refine (spec_ok _).2 ⟨_, rfl, { m with book := ?_, objections := ?_, log := ?_ }, kp⟩
  · show Party.Book.mk _ _ _ _ = Party.Book.mk _ _ _ _
    rw [hw, m.lied, m.silent, m.gone, m.filed, m.book, lv']
  · show nats v1.val = _
    rw [ev, deref_val, nats_append, m.objections, hv, List.map_append]
  · show (back _).val.map entry = _
    rw [hb, List.map_set, m.log, List.modify_eq_set_getElem?, he]
    simp [entry, hb1, List.map_set, ei]
theorem ask_answers_spec (hW : Words64) (hi : Mirrors c d) (hf : Firm O d) (hl : d.log.length < 2 ^ 57) :
    Coordinator.ask_answers c ⦃ e c' => e = .Continue ∧ Mirrors c' d.askAnswers.2 ∧ core c' = core c ∧ c'.stage = .Answers ⦄ := by
  unfold Coordinator.ask_answers Coordinator.ask_answers_loop Party.Lead.askAnswers
  simp only [lift, bind_tc_ok]
  have := links_max hW
  have hr := hi.filed ▸ hf.rising
  have := hr.length
  have ll : (strings c.book.objections).length = c.book.objections.val.length := by simp [strings]
  refine spec_bind (append_loop _ (fun k => let r := (strings c.book.objections).getD k []; if pairOf r ∈ d.objections then r else []) 4629 _ _
    (fun k hk => ?_) ?_ fun it it' x e => by simp [Coordinator.ask_answers_loop.body, e]) ?_
  · dsimp only
    split
    · rw [List.getD_eq_getElem _ _ (by simpa [ll] using hk), hr.1 _ (List.getElem_mem _)]
      exact le_rfl
    · simp
  · intro k it it' x hk e hx
    have hk : k.val < c.book.objections.val.length := by simpa using hk
    have hl := hr.1 _ (List.mem_map_of_mem (f := fun x : Str => bytes x.val) (List.getElem_mem hk))
    rw [bytes_length, show 2 + Party.sigBytes = 4629 from rfl] at hl
    simp only [Coordinator.ask_answers_loop.body, e, bind_tc_ok, lift, strings_getD _ hk]
    refine spec_bind (vec_get _ k hk) ?_
    rintro _ rfl
    refine spec_bind (vec_get _ _ (by simp; omega)) fun a ea => spec_bind (vec_get _ k hk) ?_
    rintro _ rfl
    refine spec_bind (vec_get _ _ (by simp; omega)) fun b eb => ?_
    have := cast_u32_u8 a; have := a.hBounds; have := cast_u32_u8 b; have := b.hBounds
    refine spec_bind (code_spec _ _ (by scalar_tac) (by scalar_tac)) fun y ey => spec_bind (place_in _ y) fun i hi' => ?_
    have k' : y.val ∈ nats c.objections.val ↔ pairOf (bytes c.book.objections.val[k.val].val) ∈ d.objections := by
      have : y.val = keyOf (bytes c.book.objections.val[k.val].val) := by
        rw [ey, cast_u32_u8, cast_u32_u8, keyOf, codeOf, pairOf, bytes_getD (by omega), bytes_getD (by omega), ea, eb]; rfl
      rw [this, hi.objections, List.mem_map]
      refine ⟨fun ⟨z, hz, q⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
      have := hf.entry (hf.members.2 _ (hf.objections.2 z hz).2)
      have := ((bytes c.book.objections.val[k.val].val).getD 1 0).2
      rwa [show pairOf _ = z from Prod.ext (by simp only [keyOf, codeOf, pairOf] at *; omega) (by simp only [keyOf, codeOf, pairOf] at *; omega)]
    split <;> rename_i q
    · refine spec_bind (vec_get _ k hk) ?_
      rintro _ rfl
      have : k.val * 4629 ≤ 65536 * 4629 := Nat.mul_le_mul_right _ (by omega)
      refine spec_bind (Rust.extend_spec _ _ (by simp [alloc.slice.Slice.into_vec] at hx ⊢; omega)) fun o eo => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [eo, if_pos (k'.1 (hi'.1 q)), bytes_append, deref_val]
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (mt k'.2 (mt hi'.2 q)), List.append_nil]⟩
  rintro v ⟨hv, -⟩
  refine spec_mono (send_spec hi hl hW v _ _) ?_
  rintro ⟨_, c'⟩ ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, h3⟩
  rw [hv, byte_message, vec_len_val, ← ll, flatMap_getD (strings c.book.objections) [] fun r => if pairOf r ∈ d.objections then r else [], hi.filed] at h2
  have e (l : List Bytes) : (l.flatMap fun r => if pairOf r ∈ d.objections then r else []) =
      (l.filter fun r => ((r.getD 0 0).val, (r.getD 1 0).val) ∈ d.objections).flatten := by
    induction l with
    | nil => rfl
    | cons r l ih => by_cases q : pairOf r ∈ d.objections <;> simp_all [pairOf]
  rw [e, show byte message.OBJECTED = 11 by unfold message.OBJECTED; rfl] at h2
  exact h2
end Refine.Gyre
