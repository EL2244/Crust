import Refine.FrazilLarge.Proof.Party.Base
/-! # Entries that close, spend or show -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made)
open frazil_large.list (Signer Position)
open frazil_large.party (Party Approval)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.keys (Salt Request)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Ident nameBytes)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq push_eq remove_eq succ_eq vec_ext bytes_eq findIdx_take)

theorem show_loop_spec (s : Signer) (st : stock.Stock) (i : Usize) (hi : i.val < 256) (l : list.List)
    (hl : ∀ x ∈ l.positions.val, Lent st.val (attemptName x)) :
    Party.show_loop s st i l ⦃ r => r.val = (l.positions.val.drop (i.val + 1)).reverse.foldl Memory.freed st.val ⦄ := by
  unfold Party.show_loop
  refine loop.spec_decr_nat (fun x => x.2.positions.val.length) (fun x => (∀ y ∈ x.2.positions.val, Lent x.1.val (attemptName y)) ∧
    (x.2.positions.val.drop (i.val + 1)).reverse.foldl Memory.freed x.1.val = (l.positions.val.drop (i.val + 1)).reverse.foldl Memory.freed st.val)
    _ _ _ ?_ ⟨hl, rfl⟩
  rintro ⟨q, k⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold Party.show_loop.body
  obtain ⟨r, er, -⟩ := spec_imp_exists Calls.rule.LATER_spec
  obtain ⟨j, ej, hj⟩ := succ_eq i hi (by have := usize_big; omega)
  simp only [er, holds_eq, if_true, ej, bind_tc_ok]
  split
  swap
  · rw [spec_ok, ← h2, List.drop_of_length_le (by scalar_tac)]; rfl
  have c : i.val + 1 < k.positions.val.length := by scalar_tac
  obtain ⟨l', x, e⟩ := (List.eq_nil_or_concat' k.positions.val).resolve_left (by intro z; simp [z] at c)
  obtain ⟨⟨o, v⟩, ep, h3, h4⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global k.positions)
  simp only [e, List.getLast?_concat, List.dropLast_concat] at h3 h4
  subst h3
  obtain ⟨a, b, -, ea, -, fa, -⟩ := names_at x
  obtain ⟨o, eo, ho⟩ := batch_eq q a.batch.to_slice (by simp)
  obtain ⟨t, ht, h, hh, lt⟩ := h1 x (by simp [e])
  rw [to_slice_val, show bytes a.batch.val = (attemptName x).1 by rw [ea]; rfl, show Store.batch _ _ = some t from ht] at ho
  obtain ⟨u, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨hu, rfl⟩ := List.getElem?_eq_some_iff.1 hh
  have ei : (attemptName x).2 = a.index.val := by rw [ea]; rfl
  simp only [ep, fa, lift, eo, bind_tc_ok, uncurry_apply_pair, index_mut_eq _ _ hu, index_mut_eq _ a.index (ei ▸ lt), spec_ok]
  have g : (q.set u { q.val[u.val] with attempts := q.val[u.val].attempts.set a.index (some x.attempt) }).val = Memory.freed q.val x := by
    rw [Memory.freed, show Store.batch _ _ = some u.val from ht, set_putAt q.val[u.val].attempts, ei]
    exact set_modify q u (fun h => { h with attempts := putAt h.attempts a.index.val (some x.attempt) }) hu
  rw [e] at c h1 h2
  refine ⟨⟨fun y hy => ?_, ?_⟩, by simp [h4, e]⟩
  · rw [g]
    exact (h1 y (List.mem_append_left _ (h4 ▸ hy))).of_shape (freed_shape ..)
  · rw [← h2, g, h4, List.drop_append_of_le_length (by simp at c; omega)]
    simp

variable [X : frazil.Ext]
theorem show_spec (hX : Real X) {P : Party} (hP : FitParty P) (k i : Usize) (key : Slice U8) (h : k.val < P.lists.val.length) (hi : i.val < 256) :
    Party.show P k i key ⦃ P' => Same P P' ((memory P).show k.val (opened P.lists.val[k.val]) i.val (bytes key.val)) ⦄ := by
  have mem : opened P.lists.val[k.val] ∈ (memory P).lists := List.mem_of_getElem? (lists_at P h)
  unfold Party.show
  obtain ⟨w, ew, hw⟩ := remove_eq Global P.lists k h
  simp only [ew, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind ((releases_holds hX P.signer _ key (.new U8) hP.signer (hP.memory.lists.2 _ mem) (by simp)).2.2 i) fun b hb => ?_
  split
  · refine spec_bind (show_loop_spec _ _ i hi _ (hP.memory.lent _ mem)) fun s hs => (spec_ok _).2 ⟨rfl, ?_⟩
    simp only [Memory.show, if_pos (hb.1 ‹_›), memory, Memory.close, hs, hw, List.eraseIdx_map]
    rfl
  · refine (spec_ok _).2 ⟨rfl, ?_⟩
    simp only [Memory.show, if_neg (mt hb.2 ‹_›), memory, Memory.close, hw, List.eraseIdx_map]

omit X in
theorem spend_loop_spec (P : Party) (b : Slice U8) (n : Usize) (h : n.val ≤ 10) (hb : 10 ≤ b.val.length)
    (hl : ∀ l ∈ P.lists.val, l.positions.val.length ≤ 16) : Party.spend_loop P b n 0#usize ⦃ r => ∃ v, r = (P.signer, P.salt, P.drawn, P.seen, P.work, P.stock, v, P.used) ∧
      v.val.map opened = (memory P).lists.filter (¬ Names ((bytes b.val).take n.val) ·) ⦄ := by
  unfold Party.spend_loop
  let f (l : list.List) := decide (¬ Names ((bytes b.val).take n.val) (opened l))
  refine loop.spec_decr_nat (fun x => x.1.lists.val.length - x.2.val) (fun x => x.2.val ≤ x.1.lists.val.length ∧ x.1 = { P with lists := x.1.lists } ∧
    x.1.lists.val ⊆ P.lists.val ∧ x.1.lists.val.take x.2.val ++ (x.1.lists.val.drop x.2.val).filter f = P.lists.val.filter f) _ _ _ ?_
    ⟨by simp, rfl, List.Subset.refl _, rfl⟩
  rintro ⟨Q, i⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  unfold Party.spend_loop.body
  by_cases c : i.val < Q.lists.val.length
  · have c' := (lt_len _ _).2 c
    obtain ⟨s, es, hs, ls⟩ := upto_eq b n (by omega)
    simp only [if_pos c', index_eq _ _ c, es, bind_tc_ok]
    refine spec_bind (names_spec _ s (by omega) (hl _ (h3 (List.getElem_mem c)))) fun y hy => ?_
    rw [List.drop_eq_getElem_cons c, List.filter_cons] at h4
    rw [hs] at hy
    split
    · obtain ⟨w, ew, hw⟩ := remove_eq Global Q.lists i c
      have := List.length_eraseIdx_of_lt c
      rw [if_neg (by simp only [f, decide_eq_true_eq, not_not]; exact hy.1 ‹_›)] at h4
      simp only [ew, bind_tc_ok, uncurry_apply_pair, spec_ok, hw]
      refine ⟨⟨by omega, by rw [h2], fun _ z => h3 (List.mem_of_mem_eraseIdx z), ?_⟩, by omega⟩
      rwa [List.eraseIdx_eq_take_drop_succ, List.take_left' (by simp; omega), List.drop_left' (by simp; omega)]
    · obtain ⟨j, e, hj⟩ := succ_eq i c Q.lists.property
      rw [if_pos (by simp only [f, decide_eq_true_eq]; exact mt hy.2 ‹_›)] at h4
      simp only [e, bind_tc_ok, spec_ok, hj]
      refine ⟨⟨by omega, h2, h3, ?_⟩, by omega⟩
      rwa [List.take_succ_eq_append_getElem c, List.append_assoc]
  · have c' := mt (lt_len _ _).1 c
    simp only [if_neg c', spec_ok]
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)] at h4
    refine ⟨Q.lists, by rw [h2], ?_⟩
    rw [show Q.lists.val = _ by simpa using h4, memory, List.filter_map]
    rfl

theorem spend_spec (hX : Real X) {P : Party} (hP : FitParty P) (b : Slice U8) (all : Bool) (c : Prop) (hc : all = true ↔ c) (hb : 10 ≤ b.val.length) :
    Party.spend P b all ⦃ P' => Same P P' ((memory P).spend P.signer.share.group.profile (bytes b.val) c) ⦄ := by
  unfold Party.spend
  obtain ⟨n, en, hn⟩ : ∃ n : Usize, (if all = true then ok 8#usize else ok 10#usize) = ok n ∧ n.val = if c then 8 else 10 := by
    cases all
    · exact ⟨_, rfl, by rw [if_neg (by simpa using hc)]; rfl⟩
    · exact ⟨_, rfl, by rw [if_pos (hc.1 rfl)]; rfl⟩
  rw [en, bind_tc_ok]
  refine spec_bind (spend_loop_spec P b n (by split at hn <;> omega) hb fun l hl => (hP.memory.lists.2 _ (List.mem_map_of_mem hl)).positions.2.1) ?_
  rintro _ ⟨v, rfl, hv⟩
  obtain ⟨s, es, hs, ls⟩ := upto_eq b 8#usize (by simp; omega)
  obtain ⟨t, et, ht, lt⟩ := from_eq b 8#usize (by simp; omega)
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (((signers_holds.2.2 hX).2 P.signer).1 s (by simp [ls]))
  obtain ⟨u, eu, hu⟩ := batch_eq P.stock s (by simp [ls])
  have hs : bytes s.val = (bytes b.val).take 8 := hs
  have e : (if all = true then ok P.signer.share.group.profile.absent else ok false) = ok (decide (c ∧ P.signer.share.group.profile.absent)) := by
    rw [← hc]; cases all <;> simp
  simp only [uncurry_apply_pair, es, et, eo, eu, bind_tc_ok, Party.group, e]
  rw [hs] at ho hu
  rw [hn] at hv
  refine spec_bind (Pₘ := fun r => r = { P.signer with loads := ((memory P).spend P.signer.share.group.profile (bytes b.val) c).loads }) ?_ ?_
  · simp only [Memory.spend, memory, ← ho]
    cases o with
    | none => exact (spec_ok _).2 rfl
    | some i =>
      obtain ⟨w, ew, hw⟩ := remove_eq Global P.signer.loads i (load_lt ho.symm)
      by_cases d : c ∧ P.signer.share.group.profile.absent <;> simp only [d, decide_false, ew, bind_tc_ok, uncurry_apply_pair]
      · simp only [Option.map_some, Option.filter_some, and_self, decide_true, if_true, Option.elim]
        rw [vec_ext (hw.trans (vec_val ((List.length_eraseIdx_le ..).trans P.signer.loads.property)).symm)]
        exact (spec_ok _).2 rfl
      · simp
  rintro _ rfl
  cases u with
  | none => exact (spec_ok _).2 ⟨rfl, by simp only [memory, Memory.spend, ← hu, hv]; rfl⟩
  | some i =>
    have hi : i.val < P.stock.val.length := batch_lt hu.symm
    simp only [index_mut_eq _ _ hi, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (index_spec t (by simp [lt]; omega)) fun k hk => ?_
    refine spec_bind (erase_spec _ (hP.memory.store.2 _ (List.getElem_mem hi)) k all c hc) ?_
    rintro _ rfl
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    simp only [memory, Memory.spend, ← hu, hv, set_modify _ _ _ hi, hk, ht]
    rfl

theorem entry_spec (hX : Real X) {P : Party} (hP : FitParty P) (b : Slice U8) (count : Usize) (h : ¬ byteAt (bytes b.val) 0 < 4) :
    Party.entry P b count ⦃ r P' => match (if count.val = 1024 then none else (memory P).entry P.signer.share.group.profile (bytes b.val)) with
      | none => r = none ∧ P' = P
      | some x => r.map (·.val) = some x.1 ∧ 0 < x.1 ∧ x.1 ≤ b.val.length ∧ With P P' x.2 ⦄ := by
  have := close_val; have := spend_val; have := drop_val; have := show_val; have := entries_val
  have hb : 0 < b.val.length := by by_contra c; exact h (by rw [byteAt_out (by simpa using c)]; omega)
  unfold Party.entry
  obtain ⟨kind, ek, hk⟩ := spec_imp_exists (byte_spec b 0#usize hb)
  obtain ⟨rest, er, hr, lr⟩ := from_eq b 1#usize hb
  have hk : kind.val = byteAt (bytes b.val) 0 := hk
  have hr : bytes rest.val = (bytes b.val).drop 1 := hr
  have lr : rest.val.length = b.val.length - 1 := lr
  have e4 : kind = view.CLOSE ↔ kind.val = 4 := by scalar_tac
  have e5 : kind = view.SPEND ↔ kind.val = 5 := by scalar_tac
  have e6 : kind = view.DROP ↔ kind.val = 6 := by scalar_tac
  have e7 : kind = view.SHOW ↔ kind.val = 7 := by scalar_tac
  obtain ⟨n, en, hn⟩ : ∃ n : Usize, (if kind = view.SHOW then ok 43#usize else ok 10#usize) = ok n ∧ n.val + 1 = if kind.val = 7 then 44 else 11 := by
    by_cases c : kind.val = 7
    · exact ⟨_, if_pos (e7.2 c), by rw [if_pos c]; rfl⟩
    · exact ⟨_, if_neg (mt e7.1 c), by rw [if_neg c]; rfl⟩
  have fit := fun x (e : (memory P).entry P.signer.share.group.profile (bytes b.val) = some x) => entry_keeps hP.memory e
  revert fit
  simp only [ek, er, en, bind_tc_ok, Memory.entry, ← hk, ← hn, ← hr, bytes_length]
  intro fit
  have n10 : 10 ≤ n.val ∧ n.val ≤ 43 := by split at hn <;> omega
  split
  · rw [if_pos (show 7 < kind.val ∨ _ from .inl (by scalar_tac))]; simp
  split
  · rw [if_pos (show 7 < kind.val ∨ _ from .inr (by scalar_tac))]; simp
  split
  · rw [if_pos (by scalar_tac)]; simp
  have k7 : kind.val ≤ 7 := by scalar_tac
  have kl : n.val ≤ rest.val.length := by scalar_tac
  rw [if_neg (show ¬ count.val = 1024 by scalar_tac)]
  rw [if_neg (show ¬ (7 < kind.val ∨ _) by omega)] at fit ⊢
  refine spec_bind (list_spec P rest (by omega)) fun o ho => ?_
  refine spec_bind (Pₘ := fun Q => Same P Q (if kind.val = 5 ∨ kind.val = 6 then (memory P).spend P.signer.share.group.profile (bytes rest.val) (kind.val = 6) else
    ((memory P).list (bytes rest.val)).elim (memory P) fun y => if kind.val = 7 then (memory P).show y.1 y.2 (byteAt (bytes rest.val) 10)
      (((bytes rest.val).drop 11).take 32) else (memory P).close y.1) ∧ FitMemory P.signer.share.group.profile P.signer.share.me.val (memory Q)) ?_ ?_
  · have spend (c : kind.val = 5 ∨ kind.val = 6) := spec_mono (spend_spec hX hP rest (decide (kind = view.DROP)) (kind.val = 6) (by simpa using e6) (by omega))
      fun Q hQ => And.intro hQ (hQ.2 ▸ (spend_keeps hP.memory ..).fit)
    by_cases c : kind.val = 5 ∨ kind.val = 6
    · rw [if_pos c]
      have a4 : ¬ kind = view.CLOSE := by rw [e4]; omega
      have a7 : ¬ kind = view.SHOW := by rw [e7]; omega
      have : (if kind = view.SPEND then Party.spend P rest (decide (kind = view.DROP)) else if kind = view.DROP then
          Party.spend P rest (decide (kind = view.DROP)) else ok P) = Party.spend P rest (decide (kind = view.DROP)) := by
        split_ifs with a b
        exacts [rfl, rfl, (c.elim (mt e5.2 a) (mt e6.2 b)).elim]
      cases o <;> simp only [if_neg a4, if_neg a7, this] <;> exact spend c
    rw [if_neg c]
    have a5 : ¬ kind = view.SPEND := by rw [e5]; omega
    have a6 : ¬ kind = view.DROP := by rw [e6]; omega
    cases o with
    | none => simp only [if_neg a5, if_neg a6, show Memory.list .. = none from ho]; exact (spec_ok _).2 ⟨.refl P, hP.memory⟩
    | some i =>
      obtain ⟨hi, ho⟩ := ho
      simp only [ho, Option.elim]
      by_cases d : kind.val = 7
      · have l43 : n.val = 43 := by simp [d] at hn; omega
        obtain ⟨y, ey, hy⟩ := spec_imp_exists (byte_spec rest 10#usize (by simp; omega))
        simp only [if_pos d, if_pos (e7.2 d), ey, lift, bind_tc_ok]
        step as ⟨s, hs⟩
        have hs' : bytes s.val = ((bytes rest.val).drop 11).take 32 := by rw [hs, List.slice, bytes_take, bytes_drop, l43]
        have hc : (UScalar.cast .Usize y).val = byteAt (bytes rest.val) 10 := by simpa using hy
        refine spec_mono (show_spec hX hP i _ s hi (hc ▸ byteAt_lt ..)) fun Q hQ => ?_
        rw [hs', hc] at hQ
        exact ⟨hQ, hQ.2 ▸ (show_keeps hP.memory _ (List.mem_of_getElem? (lists_at P hi)) ..).fit⟩
      · obtain ⟨w, ew, hw⟩ := remove_eq Global P.lists i hi
        have : memory { P with lists := w } = (memory P).close i.val := by simp only [memory, Memory.close, hw, List.eraseIdx_map]
        simp only [if_neg d, if_neg (mt e7.1 d), if_pos (e4.2 (by omega)), ew, bind_tc_ok, uncurry_apply_pair, core.mem.drop, spec_ok]
        exact ⟨⟨rfl, this⟩, this ▸ (close_keeps hP.memory _).fit⟩
  rintro Q ⟨hQ, fQ⟩
  refine spec_bind (sweep_fit fQ) fun R hR => ?_
  step as ⟨t, ht⟩
  rw [hQ.2] at hR
  exact ⟨by simp [ht]; omega, by omega, by omega, (hQ.trans hR).fit hP (fit _ rfl)⟩

theorem settle_spec (hX : Real X) {P : Party} (hP : FitParty P) (b : Slice U8) :
    let x := (memory P).settle P.signer.share.group.profile 1024 (bytes b.val)
    Party.settle P b ⦃ r P' => With P P' x.2 ∧ match r with
      | .Ok a => a.val ≤ b.val.length ∧ a.val ≤ 2 ^ 16 ∧ x.1 = some ((bytes b.val).drop a.val) ∧ byteAt ((bytes b.val).drop a.val) 0 < 4
      | .Err e => e = .Malformed ∧ x.1 = none ⦄ := by
  intro x
  let p := P.signer.share.group.profile
  have big := usize_big
  unfold Party.settle Party.settle_loop
  simp only [settles_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => With P r.1 x.2 ∧ if r.2.2 then r.2.1.val ≤ b.val.length ∧ r.2.1.val ≤ 2 ^ 16 ∧
    x.1 = some ((bytes b.val).drop r.2.1.val) ∧ byteAt ((bytes b.val).drop r.2.1.val) 0 < 4 else x.1 = none) ?_ ?_
  · refine loop.spec_decr_nat (fun y => if y.2.2.2.2 then Nat.sub 1026 y.2.2.1.val else 0) (fun y => With P y.1 (memory y.1) ∧
      if y.2.2.2.1 then y.2.1.val ≤ b.val.length ∧ y.2.1.val ≤ 44 * y.2.2.1.val ∧ y.2.2.1.val ≤ 1024 ∧
          x = (memory y.1).settle p (1024 - y.2.2.1.val) ((bytes b.val).drop y.2.1.val) ∧
          (y.2.2.2.2 = true ↔ ¬ byteAt ((bytes b.val).drop y.2.1.val) 0 < 4)
      else x = (none, memory y.1) ∧ y.2.2.2.2 = false) _ _ _ ?_ ⟨.refl hP, by simp [x, p]⟩
    rintro ⟨Q, i, count, good, more⟩ ⟨h1, h3⟩
    dsimp only at h1 h3
    unfold Party.settle_loop.body
    cases more with
    | false =>
      simp only [Bool.false_eq_true, if_false, spec_ok]
      cases good with
      | false => exact ⟨by rw [h3.1]; exact h1, by rw [h3.1]; rfl⟩
      | true =>
        obtain ⟨a1, a2, a3, a4, a5⟩ := h3
        have hm : byteAt ((bytes b.val).drop i.val) 0 < 4 := by simpa using a5
        have : x = (some ((bytes b.val).drop i.val), memory Q) := by
          rw [a4]; cases 1024 - count.val <;> simp [Memory.settle, hm]
        exact ⟨by rw [this]; exact h1, a1, by omega, by rw [this], hm⟩
    | true =>
      cases good with
      | false => simp at h3
      | true =>
        obtain ⟨h2, h44, hc, hx, hm⟩ := h3
        have hm := hm.1 rfl
        obtain ⟨s, es, hs, ls⟩ := from_eq b i h2
        simp only [if_true, es, bind_tc_ok]
        refine spec_bind (entry_spec hX h1.2.2 s count (hs ▸ hm)) ?_
        rintro ⟨r, R⟩ hr
        obtain ⟨c1, e1, h1'⟩ := succ_eq count (n := 1025) (by omega) (by omega)
        simp only [uncurry_apply_pair, uncurry'_pair, e1, hs, h1.same.share] at hr ⊢
        by_cases z : count.val = 1024
        · rw [if_pos z] at hr
          have := show x = (none, memory Q) by rw [hx, z]; simp [Memory.settle, hm]
          obtain ⟨rfl, rfl⟩ := hr
          simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, spec_ok]
          exact ⟨⟨h1, this, trivial⟩, Nat.sub_pos_of_lt (by omega)⟩
        rw [if_neg z] at hr
        obtain ⟨n, hn⟩ : ∃ n, 1024 - count.val = n + 1 := ⟨1024 - count.val - 1, by omega⟩
        rw [hn, Memory.settle, if_neg hm] at hx
        rcases he : (memory Q).entry p ((bytes b.val).drop i.val) with _ | y <;> rw [he] at hx hr
        · obtain ⟨rfl, rfl⟩ := hr
          simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, spec_ok]
          exact ⟨⟨h1, hx, trivial⟩, Nat.sub_pos_of_lt (by omega)⟩
        obtain ⟨hM, l0, l1, hS⟩ := hr
        obtain ⟨len, rfl, hl⟩ := Option.map_eq_some_iff.1 hM
        have l44 : y.1 ≤ 44 := by
          simp only [Memory.entry] at he
          generalize hg : (if byteAt _ 0 = 7 then 44 else 11) = g at he
          split at he <;> cases he
          split at hg <;> omega
        dsimp only
        step as ⟨j, hj⟩
        simp only [bind_tc_ok, if_true, settles_eq, spec_ok]
        refine ⟨hS.2.1 ▸ h1.after hS, ⟨by omega, by omega, by omega, ?_, by simp⟩, by
          rw [h1']; split
          exacts [Nat.sub_succ_lt_self _ _ (by omega), Nat.sub_pos_of_lt (by omega)]⟩
        rw [hx, hS.2.1, Option.elim, List.drop_drop, hj, hl, h1', show 1024 - (count.val + 1) = n by omega]
  · rintro ⟨Q, i, good⟩ ⟨h1, h2⟩
    cases good <;> exact (spec_ok _).2 ⟨h1, by simpa using h2⟩

end Refine.FrazilLarge.Holder
