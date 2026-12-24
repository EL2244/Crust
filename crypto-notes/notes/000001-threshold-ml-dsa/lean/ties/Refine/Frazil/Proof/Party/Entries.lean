import Refine.Frazil.Proof.Party.Base
import Refine.SeedEngine.Proof.Hash
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party)
open frazil.stock (Held Mark)
open seed_engine (Abort)

/-- The lists from place i on are still to be tested. -/
def from' (p : Profile) (hit : Opened → Prop) (m : Memory) (i : ℕ) : Memory :=
  ⟨((m.lists.drop i).filter hit).foldl (forget p 16) m.store, m.lists.take i ++ (m.lists.drop i).filter (¬ hit ·)⟩
theorem from_zero (p hit m) : from' p hit m 0 = m.closeAll p hit := by simp [from', Memory.closeAll]
theorem from_end (p hit) (m : Memory) {i} (h : m.lists.length ≤ i) : from' p hit m i = m := by
  simp [from', List.drop_of_length_le h, List.take_of_length_le h]
theorem from_hit (p hit) (m : Memory) {i o} (h : m.lists[i]? = some o) (c : hit o) : from' p hit (m.close p i 16) i = from' p hit m i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp only [from', Memory.close, h, Option.elim, List.eraseIdx_eq_take_drop_succ]
  rw [List.take_left' (by simp; omega), List.drop_left' (by simp; omega), List.drop_eq_getElem_cons hi,
    List.filter_cons_of_pos (by simpa using c), List.filter_cons_of_neg (by simpa using c), List.foldl_cons]
theorem from_miss (p hit) (m : Memory) {i o} (h : m.lists[i]? = some o) (c : ¬ hit o) : from' p hit m (i + 1) = from' p hit m i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp only [from']
  rw [List.drop_eq_getElem_cons hi, List.take_succ_eq_append_getElem hi, List.filter_cons_of_neg (by simpa using c),
    List.filter_cons_of_pos (by simpa using c), List.append_assoc, List.singleton_append]
theorem close_length (p) (m : Memory) {i} (keep) (h : i < m.lists.length) : (m.close p i keep).lists.length + 1 = m.lists.length := by
  simp only [Memory.close, List.getElem?_eq_getElem h, Option.elim, List.length_eraseIdx_of_lt h]; omega
theorem lists_length (P : Party) : (memory P).lists.length = P.lists.val.length := by simp [memory]

variable [X : Ext]
theorem most_eq : profile.MOST_POSITIONS.val = 16 := Proof.MOST_POSITIONS_val
theorem spend_loop_spec (P : Party) (first : Slice U8) (kind : U8) (n : Usize) (h : first.val.length ≤ 64) :
    let p := P.signer.share.group.profile
    Party.spend_loop P first kind n (decide (Three p)) 0#usize ⦃ r => Same P ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2⟩
      ((memory P).closeAll p (Named p (bytes first.val, n.val) kind.val)) ⦄ := by
  intro p
  unfold Party.spend_loop
  let hit := Named p (bytes first.val, n.val) kind.val
  refine loop.spec_decr_nat (fun x => x.1.lists.val.length - x.2.val) (fun x => x.2.val ≤ x.1.lists.val.length ∧ Same P x.1 (memory x.1) ∧
    from' p hit (memory x.1) x.2.val = (memory P).closeAll p hit) _ _ _ ?_ ⟨by simp, Same.refl P, from_zero ..⟩
  rintro ⟨Q, i⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  unfold Party.spend_loop.body
  by_cases c : i.val < Q.lists.val.length
  · have c' : i < alloc.vec.Vec.len Q.lists := by scalar_tac
    simp only [if_pos c', index_eq _ _ c, bind_tc_ok]
    refine spec_bind (names_spec _ p first kind n h) fun b hb => ?_
    split
    · refine spec_bind (close_spec Q i _ c) fun R hR => ?_
      rw [most_eq, h2.signer] at hR
      have := close_length p (memory Q) 16 (i := i.val) (by rwa [lists_length])
      rw [← hR.2, lists_length, lists_length] at this
      rw [spec_ok]
      refine ⟨⟨by dsimp only; omega, hR.2 ▸ h2.trans hR, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [hR.2, from_hit p hit _ (lists_at Q c) (hb.1 ‹_›), h3]
    · obtain ⟨j, e, hj⟩ := succ_eq i c Q.lists.property
      simp only [e, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, h2, ?_⟩, by omega⟩
      rw [hj, from_miss p hit _ (lists_at Q c) (fun x => ‹¬ b = true› (hb.2 x)), h3]
  · have c' : ¬ i < alloc.vec.Vec.len Q.lists := by scalar_tac
    simp only [if_neg c', spec_ok]
    rw [from_end p hit _ (by rw [lists_length]; omega)] at h3
    exact h3 ▸ h2

theorem spend_spec' (P : Party) (first : Slice U8) (kind : U8) (n : Usize) (h : first.val.length ≤ 64) :
    Party.spend P first kind n ⦃ P' => Same P P' ((memory P).spend P.signer.share.group.profile (bytes first.val, n.val) kind.val) ⦄ := by
  unfold Party.spend
  simp only [three_eq, bind_tc_ok]
  refine spec_bind (spend_loop_spec P first kind n h) ?_
  rintro ⟨s, a, dr, w, st, v, u, nm, ad⟩ hS
  simp only [uncurry_apply_pair]
  refine spec_bind (batch_spec st first h) fun o ho => ?_
  refine spec_bind (Pₘ := fun r => r.val = (Store.batch st.val (bytes first.val)).elim st.val (Store.spend st.val · kind.val n.val)) ?_ fun r hr => ?_
  · rw [← ho]
    cases o with
    | none => simp
    | some b => exact spend_spec st b kind n (batch_lt ho.symm)
  · refine spec_bind (sweep_spec r) fun r' hr' => ?_
    rw [spec_ok]
    refine ⟨by have := hS.1; simp only [Party.mk.injEq] at this ⊢; simp [this], ?_⟩
    rw [Memory.spend, ← hS.2]
    simp only [memory, hr', hr]

theorem withdraw_spec (P : Party) :
    Party.withdraw P ⦃ P' => Same P P' ((memory P).closeAll P.signer.share.group.profile fun _ => True) ⦄ := by
  unfold Party.withdraw Party.withdraw_loop
  let p := P.signer.share.group.profile
  refine spec_bind (Pₘ := fun r => Same P ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2⟩ ((memory P).closeAll p fun _ => True)) ?_
    (by rintro ⟨s, a, dr, w, st, v, u, nm, ad⟩ hS; simpa using hS)
  refine loop.spec_decr_nat (fun x => x.lists.val.length) (fun x => Same P x (memory x) ∧
    from' p (fun _ => True) (memory x) 0 = (memory P).closeAll p fun _ => True) _ _ _ ?_ ⟨Same.refl P, from_zero ..⟩
  rintro Q ⟨h2, h3⟩
  unfold Party.withdraw_loop.body
  step as ⟨b, hb⟩
  split
  · rw [spec_ok]
    rw [from_end p _ _ (by rw [lists_length]; simp_all)] at h3
    exact h3 ▸ h2
  · have c : (0#usize).val < Q.lists.val.length := List.length_pos_iff.2 (by simp_all)
    refine spec_bind (close_spec Q 0#usize _ c) fun R hR => ?_
    rw [most_eq, h2.signer, show (0#usize).val = 0 from rfl] at hR
    have := close_length p (memory Q) 16 (i := 0) (by rwa [lists_length])
    rw [← hR.2, lists_length, lists_length] at this
    rw [spec_ok]
    refine ⟨⟨(h2.trans hR).1, rfl⟩, ?_, by omega⟩
    rw [hR.2, ← h3]
    exact from_hit p _ _ (lists_at Q c) trivial

omit X in
theorem key_le (p : Profile) : keyBytes p ≤ 64 := by unfold keyBytes; split <;> omega
theorem show_spec (P : Party) (i n : Usize) (key : Slice U8) (h : i.val < P.lists.val.length) :
    let c := key.val.length = keyBytes P.signer.share.group.profile ∧ Accepts (opened P.lists.val[i.val]) n.val (bytes key.val)
    Party.show P i n key ⦃ r P' => r = (if c then .Ok () else .Err .Test) ∧
      Same P P' ((memory P).close P.signer.share.group.profile i.val (if c then n.val + 1 else 16)) ⦄ := by
  intro c
  have hk := key_le P.signer.share.group.profile
  unfold Party.show
  simp only [index_eq _ _ h, bind_tc_ok]
  refine spec_bind (Proof.key_bytes_spec _) fun whole hw => ?_
  refine spec_bind (Pₘ := fun r => (r = true ↔ c) ∧ (r = true → n.val < P.lists.val[i.val].accept.val.length)) ?_ fun good ⟨hg, hn⟩ => ?_
  · by_cases d : n.val < P.lists.val[i.val].accept.val.length
    · have d' : n < alloc.vec.Vec.len P.lists.val[i.val].accept := by scalar_tac
      simp only [if_pos d', index_eq _ _ d, bind_tc_ok]
      step as ⟨s, hs⟩
      refine spec_bind (Refine.SeedEngine.Proof.same_spec s key) fun b hb => ?_
      have : b = true ↔ c := by
        simp only [hb, c, Accepts, opened, List.getElem?_map, List.getElem?_eq_getElem d, Option.map_some, Option.mem_def, Option.some.injEq,
          exists_eq_left', List.prefix_iff_eq_take, bytes_length, ← bytes_take, bytes_inj, hs, ← hw]
        simp only [List.slice, List.drop_zero, Nat.sub_zero, Array.val_to_slice]
        refine ⟨fun e => ?_, fun e => e.1 ▸ e.2.symm⟩
        have l : key.val.length = whole.val := by rw [← e]; simp; omega
        exact ⟨l, l ▸ e.symm⟩
      rw [holds_ok Proof.rule_SHOWING]
      cases b <;> simpa [d] using this
    · have d' : ¬ n < alloc.vec.Vec.len P.lists.val[i.val].accept := by scalar_tac
      rw [if_neg d']
      simp [c, Accepts, opened, List.getElem?_eq_none (not_lt.1 d)]
  · split
    · have hc := hg.1 ‹_›
      have hn := hn ‹_›
      step as ⟨j, hj⟩
      refine spec_bind (close_spec P i j h) fun R hR => ?_
      simp only [spec_ok, if_pos hc, ← hj]
      exact ⟨rfl, hR⟩
    · have hc : ¬ c := fun x => ‹¬ good = true› (hg.2 x)
      refine spec_bind (close_spec P i _ h) fun R hR => ?_
      simp only [spec_ok, if_neg hc]
      exact ⟨rfl, most_eq ▸ hR⟩

theorem entry_spec (P : Party) (b : Slice U8) (count : Usize) (h : ¬ byteAt (bytes b.val) 0 < 2) :
    let x := (memory P).entry P.signer.share.group.profile (bytes b.val)
    Party.entry P b count ⦃ r P' => if count.val = 1024 then r = .Err .Malformed ∧ P' = P else
      Matches (fun a n => a.val = n ∧ 0 < n ∧ n ≤ b.val.length) r x.1 ∧ Same P P' x.2 ⦄ := by
  have list_is := list_val; have show_is := show_val; have spend_is := spend_val; have entries_is := entries_val
  intro x
  have hb : 0 < b.val.length := by by_contra c; exact h (by rw [byteAt_out (by simpa using c)]; omega)
  have hk := key_le P.signer.share.group.profile
  unfold Party.entry
  step as ⟨kind, hkind⟩
  step as ⟨rest, hrest, hlen⟩
  have hr : bytes rest.val = (bytes b.val).drop 1 := by rw [hrest, bytes_drop]
  have hl : rest.val.length + 1 = b.val.length := by simp [hrest]; omega
  step as ⟨key, hkey⟩
  have hkind : kind.val = byteAt (bytes b.val) 0 := hkind
  have e2 : kind = view.SHOW ↔ kind.val = 2 := by rw [UScalar.eq_equiv, show_val]
  have e4 : kind = view.SPEND ↔ kind.val = 4 := by rw [UScalar.eq_equiv, spend_val]
  refine spec_bind (Pₘ := fun r => r.val + 1 = if kind.val = 2 then 12 + keyBytes P.signer.share.group.profile else if kind.val = 4 then 12 else 11)
    ?_ fun len hlen => ?_
  · by_cases c2 : kind.val = 2
    · simp only [if_pos (e2.2 c2), if_pos c2]
      step as ⟨y, hy⟩
      omega
    · simp only [if_neg (mt e2.1 c2), if_neg c2, lift, bind_tc_ok]
      by_cases c4 : kind.val = 4
      · rw [decide_eq_true (e4.2 c4), if_pos c4]
        exact spec_mono (Usize.add_spec (by simp; scalar_tac)) fun y hy => by simp at hy; omega
      · rw [decide_eq_false (mt e4.1 c4), if_neg c4]
        exact spec_mono (Usize.add_spec (by simp; scalar_tac)) fun y hy => by simp at hy; omega
  have bad (c : 4 < kind.val ∨ rest.val.length < len.val ∨ kind.val = 4 ∧ 3 < byteAt (bytes b.val) 11) : x = (.error .Malformed, memory P) := by
    simp only [x, Memory.entry, ← hkind, ← hlen, bytes_length]
    rw [if_pos (by omega)]
  have fine (c : 4 < kind.val ∨ rest.val.length < len.val ∨ kind.val = 4 ∧ 3 < byteAt (bytes b.val) 11) :
      if count.val = 1024 then (core.result.Result.Err Abort.Malformed : core.result.Result Usize Abort) = .Err .Malformed ∧ P = P else
      Matches (fun (a : Usize) n => a.val = n ∧ 0 < n ∧ n ≤ b.val.length) (.Err .Malformed) x.1 ∧ Same P P x.2 := by
    rw [bad c]; simp [Matches, Same.refl]
  split
  · exact (spec_ok _).2 (fine (.inl (by scalar_tac)))
  split
  · exact (spec_ok _).2 (fine (.inr (.inl (by scalar_tac))))
  split
  · exact (spec_ok _).2 (by simp only [uncurry'_pair]; rw [if_pos (by scalar_tac)]; simp)
  have k4 : ¬ 4 < kind.val := by scalar_tac
  have kl : ¬ rest.val.length < len.val := by scalar_tac
  have kc : count.val ≠ 1024 := by scalar_tac
  have l10 : 10 ≤ len.val ∧ len.val < 100 := by split_ifs at hlen <;> omega
  have a10 : byteAt (bytes rest.val) 10 = byteAt (bytes b.val) 11 := by rw [hr, byteAt_drop]
  obtain ⟨n1, en, hn1⟩ := spec_imp_exists (Usize.add_spec (x := 1#usize) (y := len) (by scalar_tac))
  have hn1 : n1.val = len.val + 1 := by simp [hn1]; omega
  have good : Matches (fun (a : Usize) n => a.val = n ∧ 0 < n ∧ n ≤ b.val.length) (.Ok n1) (.ok (len.val + 1) : Except Abort ℕ) :=
    ⟨hn1, by omega, by omega⟩
  simp only [en, bind_tc_ok]
  split
  · have c4 := e4.1 ‹_›
    have l11 : len.val = 11 := by simp [c4] at hlen; omega
    step as ⟨y, hy⟩
    have hy : y.val = byteAt (bytes b.val) 11 := a10 ▸ hy
    split
    · exact (spec_ok _).2 (by simpa only [if_neg kc, uncurry'_pair] using fine (.inr (.inr ⟨c4, by scalar_tac⟩)))
    step as ⟨s, hs⟩
    step as ⟨y', hy'⟩
    step as ⟨t, ht⟩
    step as ⟨n, hn⟩
    refine spec_bind (spend_spec' P s y' n (by simp [hs, List.slice])) fun R hR => ?_
    have : (bytes s.val, n.val) = shortName ((bytes b.val).drop 1) := by
      rw [← hr, hn, hs, ht]; simp [shortName, List.slice, bytes_take, bytes_drop]
    rw [this, show y'.val = byteAt (bytes b.val) 11 from a10 ▸ hy'] at hR
    simp only [spec_ok, uncurry_apply_pair, uncurry'_pair, if_neg kc, x, Memory.entry, ← hkind, ← hlen, bytes_length]
    rw [if_neg (by scalar_tac), if_pos c4]
    exact ⟨good, hR⟩
  have c4 : kind.val ≠ 4 := mt e4.2 ‹_›
  refine spec_bind (list_spec P rest (by omega)) fun o ho => ?_
  have hx : x = ((memory P).find (shortName ((bytes b.val).drop 1))).elim (.ok (len.val + 1), memory P) fun i =>
      if (memory P).Shows P.signer.share.group.profile (bytes b.val) then
        (.ok (len.val + 1), (memory P).close P.signer.share.group.profile i (byteAt (bytes b.val) 11 + 1))
      else (if kind.val = 2 then .error .Test else .ok (len.val + 1), (memory P).close P.signer.share.group.profile i 16) := by
    simp only [x, Memory.entry, ← hkind, ← hlen, bytes_length]
    rw [if_neg (by omega), if_neg c4]
  rw [hr] at ho
  rw [hx, ← ho]
  cases o with
  | none => simp only [spec_ok, uncurry_apply_pair, uncurry'_pair, if_neg kc]; exact ⟨good, Same.refl P⟩
  | some i =>
    have hi : i.val < P.lists.val.length := find_lt ho.symm
    simp only [Option.map_some, Option.elim]
    split
    · have c2 := e2.1 ‹_›
      have l11 : len.val = 11 + keyBytes P.signer.share.group.profile := by simp [c2] at hlen; omega
      step as ⟨y, hy⟩
      have hy : y.val = byteAt (bytes b.val) 11 := a10 ▸ hy
      simp only [lift, bind_tc_ok]
      step as ⟨s, hs⟩
      have hs' : bytes s.val = ((bytes b.val).drop 12).take (keyBytes P.signer.share.group.profile) := by
        rw [hs, List.slice, bytes_take, bytes_drop, hr, List.drop_drop, l11]; simp
      have hc : (UScalar.cast .Usize y).val = y.val := by simp
      refine spec_bind (show_spec P i _ s hi) ?_
      rintro ⟨r, R⟩ ⟨hr', hR⟩
      simp only [show s.val.length = keyBytes P.signer.share.group.profile by simp [hs, List.slice]; omega, true_and] at hr' hR
      have sh : (memory P).Shows P.signer.share.group.profile (bytes b.val) ↔
          Accepts (opened P.lists.val[i.val]) (UScalar.cast .Usize y).val (bytes s.val) := by
        simp only [Memory.Shows, ← hkind, c2, ← ho, bytes_length, hc, hy, hs', Option.map_some, Option.mem_def, Option.some.injEq,
          exists_eq_left', lists_at P hi, true_and]
        exact and_iff_right (by omega)
      rw [← sh] at hr' hR
      rw [hc, hy] at hR
      by_cases z : (memory P).Shows P.signer.share.group.profile (bytes b.val) <;> simp only [z, if_true, if_false] at hr' hR ⊢ <;> subst hr'
      · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, if_neg kc]
        exact ⟨good, hR⟩
      · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_pos c2,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        simp [kc, Matches, hR]
    · have c2 : kind.val ≠ 2 := mt e2.2 ‹_›
      refine spec_bind (close_spec P i _ hi) fun R hR => ?_
      rw [if_neg fun z : Memory.Shows .. => c2 (hkind ▸ z.1), if_neg c2]
      simp only [spec_ok, uncurry_apply_pair, uncurry'_pair, if_neg kc]
      exact ⟨good, most_eq ▸ hR⟩

theorem settle_spec (P : Party) (b : Slice U8) : let x := (memory P).settle P.signer.share.group.profile 1024 (bytes b.val)
    Party.settle P b ⦃ r P' => Matches (fun a y => a.val ≤ b.val.length ∧ y = (bytes b.val).drop a.val ∧ Last y) r x.1 ∧ Same P P' x.2 ⦄ := by
  intro x
  let p := P.signer.share.group.profile
  unfold Party.settle Party.settle_loop
  simp only [settles_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => Same P r.1 x.2 ∧ match r.2.2 with
    | none => r.2.1.val ≤ b.val.length ∧ x.1 = .ok ((bytes b.val).drop r.2.1.val) ∧ Last ((bytes b.val).drop r.2.1.val)
    | some e => x.1 = .error e) ?_ ?_
  · refine loop.spec_decr_nat (fun y => if y.2.2.2.2 then Nat.sub 1026 y.2.2.1.val else 0) (fun y => Same P y.1 (memory y.1) ∧ y.2.1.val ≤ b.val.length ∧
      match y.2.2.2.1 with
      | none => y.2.2.1.val ≤ 1024 ∧ x = (memory y.1).settle p (1024 - y.2.2.1.val) ((bytes b.val).drop y.2.1.val) ∧
          (y.2.2.2.2 = true ↔ ¬ Last ((bytes b.val).drop y.2.1.val))
      | some e => x = (.error e, memory y.1) ∧ y.2.2.2.2 = false) _ _ _ ?_ ⟨Same.refl P, by simp, by simp, by simp [x, p], by simp⟩
    rintro ⟨Q, i, count, fault, more⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold Party.settle_loop.body
    cases more with
    | false =>
      simp only [Bool.false_eq_true, if_false, spec_ok]
      cases fault with
      | some e => exact ⟨by rw [h3.1]; exact h1, by rw [h3.1]⟩
      | none =>
        have hm : Last ((bytes b.val).drop i.val) := by simpa using h3.2.2
        have : x = (.ok ((bytes b.val).drop i.val), memory Q) := by
          rw [h3.2.1]; cases 1024 - count.val <;> simp [Memory.settle, hm]
        exact ⟨by rw [this]; exact h1, h2, by rw [this], hm⟩
    | true =>
      cases fault with
      | some e => simp at h3
      | none =>
        obtain ⟨hc, hx, hm⟩ := h3
        have hm := hm.1 rfl
        simp only [if_true]
        step as ⟨s, hs⟩
        have hs' : bytes s.val = (bytes b.val).drop i.val := by simp [hs, bytes_drop]
        refine spec_bind (entry_spec Q s count fun z => hm (.inl (hs' ▸ z))) ?_
        rintro ⟨r, R⟩ hr
        obtain ⟨c1, e1, h1'⟩ := succ_eq count (n := 1025) (by omega) (by have := usize_big; omega)
        simp only [uncurry_apply_pair, uncurry'_pair, e1, hs', h1.signer] at hr ⊢
        by_cases z : count.val = 1024
        · rw [if_pos z] at hr
          obtain ⟨rfl, rfl⟩ := hr
          simp only [bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, spec_ok]
          refine ⟨h1, h2, ⟨?_, trivial⟩, Nat.sub_pos_of_lt (by omega)⟩
          rw [hx, z]; simp [Memory.settle, hm]
        · rw [if_neg z] at hr
          obtain ⟨n, hn⟩ : ∃ n, 1024 - count.val = n + 1 := ⟨1024 - count.val - 1, by omega⟩
          rw [hn, Memory.settle, if_neg hm] at hx
          rcases he : (memory Q).entry p ((bytes b.val).drop i.val) with ⟨y, m'⟩
          have he' : (memory Q).entry P.signer.share.group.profile ((bytes b.val).drop i.val) = (y, m') := he
          rw [he] at hx
          rw [he'] at hr
          obtain ⟨hM, hS⟩ := hr
          have hlen : s.val.length = b.val.length - i.val := by simp [hs]
          rcases r with len | e <;> rcases y with e' | len' <;> simp only [Matches] at hM
          · obtain ⟨rfl, l0, l1⟩ := hM
            have := b.property
            step as ⟨j, hj⟩
            simp only [bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, if_true, settles_eq, spec_ok]
            refine ⟨⟨(h1.trans hS).1, rfl⟩, by omega, ⟨by omega, ?_, by simp⟩, by
              rw [h1']; split
              exacts [Nat.sub_succ_lt_self _ _ (by omega), Nat.sub_pos_of_lt (by omega)]⟩
            dsimp only at hx hS
            rw [hx, hS.2, List.drop_drop, hj, h1', show 1024 - (count.val + 1) = n by omega]
          · subst hM
            simp only [bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, spec_ok]
            exact ⟨⟨(h1.trans hS).1, rfl⟩, h2, ⟨by rw [hx, hS.2], trivial⟩, Nat.sub_pos_of_lt (by omega)⟩
  · rintro ⟨Q, i, fault⟩ ⟨h1, h2⟩
    cases fault with
    | none => simp only [uncurry_apply_pair, uncurry'_pair, spec_ok]; exact ⟨by rw [h2.2.1]; exact ⟨h2.1, rfl, h2.2.2⟩, h1⟩
    | some e => simp only [uncurry_apply_pair, uncurry'_pair, spec_ok]; exact ⟨by rw [h2]; rfl, h1⟩

end Refine.Frazil.Holder
