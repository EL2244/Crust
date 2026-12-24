import Refine.Graupel.Proof.Replies
import Refine.Graupel.Proof.Session
import Refine.Graupel.Proof.Pick
/-! # The coordinator in preprocessing -/
noncomputable section
namespace Refine.Graupel.Coord
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
set_option maxRecDepth 20000
variable (C : Setting) {n m : ℕ} {β γ : Type}
theorem spec_forall {α ι : Type} {f : Result α} {H : ι → Prop} {P : ι → α → Prop} (h : ∃ y, H y)
    (k : ∀ y, H y → f ⦃ r => P y r ⦄) : f ⦃ r => ∀ y, H y → P y r ⦄ := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨r, e, -⟩ := spec_imp_exists (k y hy)
  refine exists_imp_spec ⟨r, e, fun y hy => ?_⟩
  obtain ⟨r', e', h⟩ := spec_imp_exists (k y hy)
  rwa [show r = r' from by simpa using e.symm.trans e']
theorem entries_flatMap {S : Finset (Fin n)} {L : Fin n → Option β} (h : On (· ∈ S) L) (f : β → List γ) :
    (entries L).flatMap f = S.sort.flatMap fun j => (L j).elim [] f := by
  have : (entries L).flatMap f = ((entries L).map some).flatMap fun o => o.elim [] f := by simp [List.flatMap_map]
  rw [this, entries_map_some h, List.flatMap_map]
theorem flatMap_msg {x : Replies} {S : Finset Party} {L : ByParty (Fin m → Fin 256)} (h : On (· ∈ S) L)
    (hx : Sent x S fun j => (L j).map List.ofFn) : S.sort.flatMap (msg x S) = row (entries L) := by
  rw [row, entries_flatMap h]
  refine List.flatMap_congr fun j hj => ?_
  have := (sent_iff.1 hx).2 j ((Finset.mem_sort _).1 hj)
  cases e : L j <;> rw [e] at this
  · exact absurd this (by simp)
  · exact (Option.some.inj this).symm
theorem sized_of_sent {x : Replies} {S : Finset Party} {L : ByParty (Fin m → Fin 256)}
    (hx : Sent x S fun j => (L j).map List.ofFn) : Sized x S m := by
  refine sized_iff.2 ⟨(sent_iff.1 hx).1, fun j hj => ?_⟩
  have := (sent_iff.1 hx).2 j hj
  cases e : L j <;> rw [e] at this
  · exact absurd this (by simp)
  · rw [← Option.some.inj this, List.length_ofFn]
theorem exists_sent {x : Replies} {S : Finset Party} (h : Sized x S m) :
    ∃ L : ByParty (Fin m → Fin 256), On (· ∈ S) L ∧ Sent x S fun j => (L j).map List.ofFn :=
  ⟨fun j => if j ∈ S then some (fix m (msg x S j)) else none, fun j => by by_cases hj : j ∈ S <;> simp [hj],
    sent_iff.2 ⟨h.1, fun j hj => by
      beta_reduce; rw [if_pos hj, Option.map_some, ofFn_fix _ _ ((sized_iff.1 h).2 j hj)]⟩⟩

theorem start_spec (g : key.GroupKey) (blocks : U8) (signers : Slice U8) (hg : C.HoldsGroup g)
    (h : signers.length + 65 ≤ Usize.max) : @coordinator.start C.X g blocks signers ⦃ out => match out with
      | .Ok (st, m) => ∃ t, C.Started st t ∧ (∀ j ∈ t.signers, j.val < C.p.N) ∧ blocks.val = t.extra + 1 ∧
          bytes signers.val = numbers t.signers ∧ bytes m.val = taskBytes C.p.handle t
      | .Err k => k = .BadTask ∧ ∀ t : Task, blocks.val = t.extra + 1 → bytes signers.val = numbers t.signers →
          ¬ (C.p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < C.p.N) ⦄ := by
  unfold coordinator.start
  refine spec_bind (task_encode_spec C g blocks signers hg h) fun y hy => ?_
  refine spec_bind (task_decode_spec C g _ hg) fun r hr => ?_
  rw [deref_val] at hr
  cases r with
  | Err k =>
    simp only [branch_err, bind_tc_ok, residual_err]
    refine (spec_ok _).2 ⟨hr.1, fun t hb hs => hr.2 t ?_⟩
    have := t.extra.2
    rw [hy, taskBytes, hs]; congr 3
    exact Fin.ext (by rw [byte_val, Fin.val_ofNat]; omega)
  | Ok v =>
    obtain ⟨t, e, ht, hN, hid⟩ := hr
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (decode_spec C _ hg.2.2.1) fun k hk => (spec_ok _).2 ⟨t, ⟨ht, hid, hk⟩, hN, ?_⟩
    have e' := hy.symm.trans e
    rw [taskBytes, List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at e'
    have := t.extra.2
    have e2 := congrArg Fin.val (List.cons.inj e').1
    rw [byte_val, Fin.val_ofNat] at e2
    exact ⟨by omega, (List.cons.inj e').2, e⟩

theorem list_commitments_spec (st : coordinator.Started) (t : Task) (x : Replies) (h : C.Started st t) :
    coordinator.Started.list_commitments st x ⦃ out =>
    (¬ Sized x t.signers 64 → out = .Err .Malformed) ∧ ∀ L : ByParty Digest, On (· ∈ t.signers) L →
      Sent x t.signers (fun j => (L j).map List.ofFn) → ∃ st' m, out = .Ok (st', m) ∧ st'.started = st ∧
        bytes m.val = row (entries L) ∧ st'.commitments = m ⦄ := by
  unfold coordinator.Started.list_commitments
  refine spec_bind (replies_of_spec x _ _ t.signers (by simpa using h.1.length)) ?_
  rintro _ rfl
  rw [show commit.COMMITMENT.val = 64 by simp [commit.COMMITMENT]]
  by_cases hs : Sized x t.signers 64
  · simp only [hs, if_true, branch_ok, bind_tc_ok]
    refine spec_bind (joined_spec x _ _ hs (by omega)) fun y hy => ?_
    simp only [vec_clone, bind_tc_ok]
    exact (spec_ok _).2 ⟨fun h => absurd trivial h, fun L hL hx => ⟨_, _, rfl, rfl, hy.trans (flatMap_msg hL hx), rfl⟩⟩
  · simp only [hs, if_false, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨fun _ => rfl, fun L _ hx => absurd (sized_of_sent hx) hs⟩

theorem list_coin_openers_spec (st : coordinator.CommitmentsListed) (t : Task) (L : ByParty Digest) (x : Replies)
    (h : C.Started st.started t) (hL : On (· ∈ t.signers) L) (hc : bytes st.commitments.val = row (entries L)) :
    @coordinator.CommitmentsListed.list_openers C.X st x ⦃ out =>
    (¬ Sized x t.signers 48 → out = .Err .Malformed) ∧ ∀ o, On (· ∈ t.signers) o →
      Sent x t.signers (fun j => (o j).map List.ofFn) →
      if ∀ j, ∀ v ∈ o j, L j = some (C.O (.coinCommit (dig st.started.task.id) j v)).1 then
        ∃ m, out = .Ok (⟨st.started⟩, m) ∧ bytes m.val = row (entries o) else out = .Err .BadOpening ⦄ := by
  unfold coordinator.CommitmentsListed.list_openers
  refine spec_bind (replies_of_spec x _ _ t.signers (by simpa using h.1.length)) ?_
  rintro _ rfl
  rw [show commit.OPENER.val = 48 by simp [commit.OPENER]]
  by_cases hs : Sized x t.signers 48
  · simp only [hs, if_true, branch_ok, bind_tc_ok]
    refine spec_bind (joined_spec x _ _ hs (by omega)) fun y hy => ?_
    refine spec_mono (spec_forall (P := fun (o : ByParty Opener) out =>
      let c := ∀ j, ∀ v ∈ o j, L j = some (C.O (.coinCommit (dig st.started.task.id) j v)).1
      (c → ∃ m, out = .Ok (⟨st.started⟩, m) ∧ bytes m.val = row (entries o)) ∧ (¬ c → out = .Err .BadOpening))
      (exists_sent hs) fun o ⟨ho, hx⟩ => ?_) fun out h => ⟨fun h => absurd trivial h, fun o ho hx => by
        split <;> rename_i hc
        exacts [(h o ⟨ho, hx⟩).1 hc, (h o ⟨ho, hx⟩).2 hc]⟩
    have e := hy.trans (flatMap_msg ho hx)
    refine spec_bind (coin_spec C _ _ _ t L o h.1 hL ho (by rwa [deref_val]) (by rwa [deref_val])) fun r hr => ?_
    split at hr <;> rename_i hc
    · obtain ⟨d, rfl, -⟩ := hr
      simp only [branch_ok, bind_tc_ok]
      exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, e⟩, fun h => absurd hc h⟩
    · subst hr
      simp only [branch_err, bind_tc_ok, residual_err]
      exact (spec_ok _).2 ⟨fun h => absurd h hc, fun _ => rfl⟩
  · simp only [hs, if_false, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨fun _ => rfl, fun L _ hx => absurd (sized_of_sent hx) hs⟩

/-! ## The reply to B4 -/
theorem collect_loop0_spec (x : Replies) (att : Usize) (id : Str 64#usize) (S : Finset Party) (c : ℕ) (hs : Sized x S c)
    (ha : att.val ≤ 56) (hc : 64 + 64 * att.val ≤ c) :
    coordinator.OpenersListed.collect_loop0 ⟨0#usize, x.len⟩ x att id (alloc.vec.Vec.new U8) true ⦃ r =>
      bytes r.1.val = S.sort.flatMap (fun j => part (msg x S j) 64 (64 * att.val)) ∧
      (r.2 ↔ ∀ j ∈ S, (msg x S j).take 64 = bytes id.val) ⦄ := by
  have hl := hs.1
  have := card_le S; have := usize_big
  unfold coordinator.OpenersListed.collect_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U8 × Bool) =>
      bytes r.1.val = (S.sort.take k).flatMap (fun j => part (msg x S j) 64 (64 * att.val)) ∧ r.1.val.length ≤ 3584 * k ∧
      (r.2 ↔ ∀ j ∈ S, place S j < k → (msg x S j).take 64 = bytes id.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨out, agree⟩ hi hn ⟨e, el, ea⟩
    dsimp only at e el ea
    have h1 : k.val < x.val.length := by scalar_tac
    obtain ⟨j, hj, hk⟩ := exists_place (S := S) (k := k.val) (by scalar_tac)
    have h2 : x.val[k.val].val.length = c := hs.2 _ (List.getElem_mem h1)
    simp only [coordinator.OpenersListed.collect_loop0.body, hn, bind_tc_ok]
    refine spec_bind (Pₘ := fun b => b ↔ agree ∧ (msg x S j).take 64 = bytes id.val) ?_ fun b hb => ?_
    · cases agree
      · simp
      · simp only [if_true, full_index, bind_tc_ok, slice_eq]
        step as ⟨v, hv⟩
        subst hv
        step as ⟨s, hs1, hs2⟩
        simp only [decide_eq_true_eq, true_and, to_slice_val]
        rw [← msg_eq hk h1, ← bytes_take, bytes_inj, hs1]; simp
    step as ⟨v, hv⟩
    subst hv
    have e64 : commit.COMMITMENT.val = 64 := by simp [commit.COMMITMENT]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨s, hs1, hs2⟩
    have : out.val.length + s.val.length ≤ Usize.max := by scalar_tac
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_, ?_, hb.trans ?_⟩
    · dsimp only
      rw [ho, bytes_append, e, ← hk, take_succ hj, List.flatMap_append, List.flatMap_singleton, ← msg_eq hk h1, hs1,
        List.slice, bytes_take, bytes_drop]
      congr 2; scalar_tac
    · dsimp only; rw [ho, List.length_append]; scalar_tac
    · rw [ea]
      refine ⟨fun ⟨p, q⟩ i hi h => ?_, fun h => ⟨fun i hi h' => h i hi (by omega), h j hj (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      exacts [p i hi h, place_inj hi hj (h.trans hk.symm) ▸ q]
  · rintro it it' ⟨out, agree⟩ hn ⟨e, -, ea⟩
    simp only [coordinator.OpenersListed.collect_loop0.body, hn, bind_tc_ok]
    have : x.len.val = #S := by scalar_tac
    rw [this] at e ea
    exact ⟨_, rfl, by rw [e, take_all], ea.trans ⟨fun h j hj => h j hj (place_lt hj), fun h j hj _ => h j hj⟩⟩

theorem size14 : (2 ^ 14 - 1 : ℕ).size = 14 := by decide +kernel
theorem collect_loop1_spec (x : Replies) (att : Usize) (base : alloc.vec.Vec U8) (S : Finset Party)
    (hs : Sized x S (64 + att.val * (64 + 2688))) (ha : att.val ≤ 56) (hb : base.length ≤ 2 ^ 20) :
    coordinator.OpenersListed.collect_loop1 ⟨0#usize, att⟩ x att base true ⦃ r =>
      ∀ w : ℕ → Party → Rounded, (∀ i < att.val, ∀ j ∈ S,
        pack (2 ^ 14) (vals (w i j)) = part (msg x S j) (64 + 64 * att.val + 2688 * i) 2688) →
      r.2 ∧ bytes r.1.val = bytes base.val ++ (List.range att.val).flatMap fun i => pack (2 ^ 14) (vals (∑ j ∈ S, w i j)) ⦄ := by
  have := usize_big
  unfold coordinator.OpenersListed.collect_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U8 × Bool) => r.1.val.length ≤ 2 ^ 20 + 2688 * k ∧
      ∀ w : ℕ → Party → Rounded, (∀ i < att.val, ∀ j ∈ S,
        pack (2 ^ 14) (vals (w i j)) = part (msg x S j) (64 + 64 * att.val + 2688 * i) 2688) →
      r.2 ∧ bytes r.1.val = bytes base.val ++ (List.range k).flatMap fun i => pack (2 ^ 14) (vals (∑ j ∈ S, w i j)))
      _ _ _ _ (by simp) ⟨by simpa using hb, by simp⟩ ?_ ?_
  · rintro k it it' ⟨out, read⟩ hi hn ⟨el, e⟩
    dsimp only at e el
    simp only [coordinator.OpenersListed.collect_loop1.body, hn, bind_tc_ok]
    have e64 : commit.COMMITMENT.val = 64 := by simp [commit.COMMITMENT]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with w_bytes_spec as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step with len_k_spec as ⟨i6, hi6⟩
    step with rounded_spec as ⟨i7, hi7⟩
    have e5 : i5.val = 64 + 64 * att.val + 2688 * k.val := by scalar_tac
    refine spec_bind (sum_spec x i5 i6 i7 S (6 * 256) (2 ^ 14) _ hi7 (by simp [Fit]) (by omega) (by omega) (by omega) hs
      (by rw [size14]; omega)) fun total ht => ?_
    simp only [hi6, e5, size14, List.take_of_length_le (le_of_eq (vals_length (n := 6 * 256) _)),
      show (1536 * 14 + 7) / 8 = 2688 by norm_num] at ht
    by_cases hg : ∀ j ∈ S, ∃ v : Rounded, pack (2 ^ 14) (vals v) = part (msg x S j) (64 + 64 * att.val + 2688 * k.val) 2688
    · choose! u hu using hg
      obtain ⟨t, rfl, et⟩ := ht.1 u hu
      refine spec_bind (Pₘ := fun b => b = read) (by cases read <;> simp [core.result.Result.is_ok]) ?_
      rintro _ rfl
      step with rounded_spec as ⟨i8, hi8⟩
      have l1 : t.val.length = 1536 := by rw [← Rust.nats_length, et, vals_length]
      refine spec_bind (write_spec _ _ _ (by omega) (fun y hy => ?_) (by simp only [Slice.length, deref_val]; scalar_tac))
        fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, fun w hw => ⟨(e w hw).1, ?_⟩⟩
      · rw [deref_val] at hy; rw [hi8]; refine vals_lt (∑ j ∈ S, u j) _ ?_
        rw [← et]; exact List.mem_map_of_mem hy
      · dsimp only
        rw [← bytes_length, ho, List.length_append, bytes_length, deref_val, et, hi8, sum_length]; omega
      · obtain ⟨t', e1, et'⟩ := ht.1 (w k.val) (hw _ hi)
        cases e1
        dsimp only
        rw [ho, (e w hw).2, deref_val, et', hi8, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    · obtain rfl := ht.2 hg
      refine spec_bind (Pₘ := fun b => b = false) (by cases read <;> simp [core.result.Result.is_ok]) ?_
      rintro _ rfl
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, fun w hw => absurd (fun j hj => ⟨_, hw _ hi j hj⟩) hg⟩
  · rintro it it' ⟨out, read⟩ hn ⟨-, e⟩
    simp only [coordinator.OpenersListed.collect_loop1.body, hn, bind_tc_ok]
    exact ⟨_, rfl, e⟩

theorem has_iff_lt {t : Task} (k : ℕ) (h : k < 7 * (t.extra + 1)) : t.Has (.ofNat 56 k) := by
  have := t.extra.2
  simp only [Task.Has, Fin.val_ofNat]; omega
theorem ofNat_val (a : Attempt) : Fin.ofNat 56 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.2)
/-- The attempts of a batch, in order. -/
theorem sort_has (t : Task) : Finset.sort {a : Attempt | t.Has a} = (List.range (7 * (t.extra + 1))).map (Fin.ofNat 56) := by
  have := t.extra.2
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < 7 * (t.extra + 1)
  · have h := has_iff_lt k hk
    have e : place {a : Attempt | t.Has a} (.ofNat 56 k) = k := by
      refine Eq.trans ?_ ((place_has h).trans (Nat.mod_eq_of_lt (by omega))); congr
    have := sort_place (S := {a : Attempt | t.Has a}) (mem_has.2 h)
    rw [e] at this
    rw [this]; simp [hk]
  · rw [List.getElem?_eq_none (by rw [Finset.length_sort, card_has]; omega), List.getElem?_eq_none (by simp; omega)]
theorem on_has {t : Task} {L : ByAttempt β} (h : On t.Has L) : On (· ∈ ({a | t.Has a} : Finset Attempt)) L :=
  fun a => (h a).trans mem_has.symm
theorem part_append (u v : Bytes) (a b c : ℕ) (h : u.length = a) : part (u ++ v) (a + b) c = part v b c := by
  subst h; rw [part, List.drop_length_add_append]
theorem commitments_parts {t : Task} {rid : Digest} {y : ByAttempt (Digest × Rounded)} (hy : On t.Has y) {z : Bytes}
    (h : reply 0 (.commitments rid y) = some z) : z.length = 64 + 7 * (t.extra + 1) * (64 + 2688) ∧
    z.take 64 = List.ofFn rid ∧ part z 64 (64 * (7 * (t.extra + 1))) = row (entries fun a => (y a).map (·.1)) ∧
    ∀ i < 7 * (t.extra.val + 1), pack (2 ^ 14) (vals ((y (.ofNat 56 i)).elim 0 (·.2))) =
      part z (64 + 64 * (7 * (t.extra + 1)) + 2688 * i) 2688 := by
  obtain rfl := Option.some.inj h
  have l1 : (entries y).length = 7 * (t.extra + 1) := by rw [entries_length (on_has hy), card_has]
  have l2 : (row ((entries y).map (·.1))).length = 64 * (7 * (t.extra + 1)) := by rw [row_length, List.length_map, l1]
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · rw [List.length_append, List.length_append, l2, flatMap_length_const _ _ 2688 fun a _ => sum_length _, l1,
      List.length_ofFn]; ring
  · rw [List.append_assoc, List.take_left' List.length_ofFn]
  · rw [List.append_assoc, part, List.drop_left' List.length_ofFn, List.take_left' l2, entries_map]
  · have ha := has_iff_lt i hi
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hy _).2 ha)
    rw [part_append _ _ _ _ _ (by rw [List.length_append, l2, List.length_ofFn]), hv, Option.elim_some, part]
    refine (flatMap_piece (entries y) (fun v : Digest × Rounded => pack (2 ^ 14) (vals v.2)) 2688
      (fun a _ => sum_length _) i v ?_).symm
    have e := entries_place (on_has hy) (mem_has.2 ha)
    have := t.extra.2
    rwa [hv, (place_has ha).trans (Nat.mod_eq_of_lt (show i < 56 by omega))] at e
theorem collected_shaped {t : Task} {y : Party → ByAttempt (Digest × Rounded)} (hy : ∀ j, On t.Has (y j)) :
    Shaped t (collected t y) := fun a => by
  refine ⟨fun j => ?_, fun h => Finset.sum_eq_zero fun j _ => ?_⟩
  · by_cases hj : j ∈ t.signers
    · simp only [collected, hj, if_true, Option.isSome_map, true_and]; exact hy j a
    · simp [collected, hj]
  · rw [Option.not_isSome_iff_eq_none.1 ((hy j a).not.2 h)]; rfl

theorem collect_spec (st : coordinator.OpenersListed) (t : Task) (x : Replies) (h : C.Started st.started t) :
    coordinator.OpenersListed.collect st x ⦃ out =>
    (¬ Sized x t.signers (64 + 7 * (t.extra + 1) * (64 + 2688)) → out = .Err .Malformed) ∧
    ∀ (rid : Party → Digest) y, (∀ j, On t.Has (y j)) → Sent x t.signers (fun j => reply 0 (.commitments (rid j) (y j))) →
      if ∀ i ∈ t.signers, ∀ j ∈ t.signers, rid i = rid j then
        ∃ b m, out = .Ok (b, m) ∧ (∀ j ∈ t.signers, dig b.id = rid j) ∧ b.reply = m ∧
          C.Collected b t (collected t y) {a | t.Has a}
      else out = .Err .Disagreement ⦄ := by
  have := t.extra.2
  have := card_le t.signers
  have := usize_big
  have hne := h.1.nonempty
  unfold coordinator.OpenersListed.collect
  refine spec_bind (attempts_spec C _ t h.1) fun att hatt => ?_
  have e64 : commit.COMMITMENT.val = 64 := by simp [commit.COMMITMENT]
  step with w_bytes_spec as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have : att.val * i2.val ≤ 56 * 2752 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  refine spec_bind (replies_of_spec x _ _ t.signers (by simpa using h.1.length)) ?_
  rintro _ rfl
  rw [show i4.val = 64 + 7 * (t.extra + 1) * (64 + 2688) by rw [hi4, hi3, hi2, hatt, hi1, e64]]
  by_cases hs : Sized x t.signers (64 + 7 * (t.extra + 1) * (64 + 2688))
  swap
  · simp only [hs, if_false, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨fun _ => rfl, fun rid y hy hx => absurd (sized_iff.2 ⟨(sent_iff.1 hx).1, fun j hj =>
      (commitments_parts (hy j) ((sent_iff.1 hx).2 j hj)).1⟩) hs⟩
  simp only [hs, if_true, branch_ok, bind_tc_ok]
  have h0 : 0 < x.val.length := by have := hs.1; have := card_pos.2 hne; scalar_tac
  obtain ⟨j0, hj0, hk0⟩ := exists_place (card_pos.2 hne)
  have h2 : x.val[0].val.length = _ := hs.2 _ (List.getElem_mem h0)
  step as ⟨s, back, hs1, hs2⟩
  step as ⟨v, hv⟩
  subst hv
  step as ⟨s1, e1, l1⟩
  step as ⟨s2, e2⟩
  have eid : bytes (back s2).val = (msg x t.signers j0).take 64 := by
    rw [← msg_eq hk0 h0, ← bytes_take, hs2, e2, Array.from_slice_val _ _ (by scalar_tac), e1]; simp
  refine spec_bind (collect_loop0_spec x att _ _ _ hs (by omega) (by omega)) ?_
  rintro ⟨rep, agree⟩ ⟨er, ea⟩
  dsimp only at er ea ⊢
  rw [eid] at ea
  have agrees (rid : Party → Digest) (y : Party → ByAttempt (Digest × Rounded)) (hy : ∀ j, On t.Has (y j))
      (hx : Sent x t.signers fun j => reply 0 (.commitments (rid j) (y j))) :
      agree = true ↔ ∀ i ∈ t.signers, ∀ j ∈ t.signers, rid i = rid j := by
    have p j hj := (commitments_parts (hy j) ((sent_iff.1 hx).2 j hj)).2.1
    rw [ea, p j0 hj0]
    refine ⟨fun h i hi j hj => List.ofFn_injective ?_, fun h j hj => by rw [p j hj, h j hj j0 hj0]⟩
    rw [← p i hi, ← p j hj, h i hi, h j hj]
  cases agree
  · refine (spec_ok _).2 ⟨fun h => absurd trivial h, fun rid y hy hx => ?_⟩
    rw [if_neg (by simpa using (agrees rid y hy hx).not.1 (by simp))]
  simp only [Std.uncurry, if_true]
  have lr : rep.length ≤ 2 ^ 20 := by
    have : (bytes rep.val).length = 64 * att.val * (t.signers.sort).length := by
      rw [er]; refine flatMap_length_const _ _ _ fun j hj => ?_
      rw [List.length_take, List.length_drop, (sized_iff.1 hs).2 j ((Finset.mem_sort _).1 hj)]; omega
    rw [bytes_length, Finset.length_sort] at this
    have : 64 * att.val * #t.signers ≤ 64 * 56 * 128 := Nat.mul_le_mul (by omega) (by omega)
    scalar_tac
  refine spec_bind (collect_loop1_spec x att rep _ (hatt ▸ hs) (by omega) lr) ?_
  rintro ⟨rep1, read⟩ e3
  dsimp only at e3 ⊢
  have reads (rid : Party → Digest) (y : Party → ByAttempt (Digest × Rounded)) (hy : ∀ j, On t.Has (y j))
      (hx : Sent x t.signers fun j => reply 0 (.commitments (rid j) (y j))) :
      read = true ∧ bytes rep1.val = bodiesBytes t (collected t y) := by
    have p j hj := (commitments_parts (hy j) ((sent_iff.1 hx).2 j hj)).2.2
    have := e3 (fun i j => (y j (.ofNat 56 i)).elim 0 (·.2)) fun i hi j hj => by rw [hatt] at hi ⊢; exact (p j hj).2 i hi
    refine ⟨this.1, ?_⟩
    rw [this.2, er, bodiesBytes, byParty_eq (shaped_on (collected_shaped hy)), filter_has, sort_has, List.flatMap_map, hatt]
    congr 1
    refine List.flatMap_congr fun j hj => ?_
    have hj := (Finset.mem_sort _).1 hj
    rw [(p j hj).1]; simp only [collected, hj, if_true]
  cases read
  · refine (spec_ok _).2 ⟨fun h => absurd trivial h, fun rid y hy hx => absurd (reads rid y hy hx).1 (by simp)⟩
  simp only [Std.uncurry, if_true]
  refine spec_bind (offsets_new_spec C _ h.2.2) fun off ho => ?_
  step as ⟨un, hu, _⟩
  simp only [vec_clone, bind_tc_ok]
  refine (spec_ok _).2 ⟨fun h => absurd trivial h, fun rid y hy hx => ?_⟩
  have all := (agrees rid y hy hx).1 rfl
  rw [if_pos all]
  refine ⟨_, _, rfl, fun j hj => ?_, rfl, h.1, h.2.2, ho, collected_shaped hy, (reads rid y hy hx).2, fun a => mem_has.1, ?_⟩
  · rw [dig, Rust.fixed, eid, (commitments_parts (hy j0) ((sent_iff.1 hx).2 j0 hj0)).2.1, fix_ofFn, all j0 hj0 j hj]
  · dsimp only
    rw [hu, hatt]
    refine List.ext_getElem (by simp) fun k _ hk => ?_
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
    exact (decide_eq_true (mem_has.2 (has_iff_lt k hk))).symm

theorem prepares : C.Prepares :=
  ⟨start_spec C, list_commitments_spec C, list_coin_openers_spec C, collect_spec C⟩
end Refine.Graupel.Coord
