import Refine.Frazil.Proof.Party.Sign
/-! # The last entry of a message -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party)
open frazil.stock (Held Mark)
open seed_engine (Abort)
open Joining (ok_then err_then matches_cases tryBranch tryBack)

variable [X : Ext]
theorem pulls_index (p : Profile) : levers.Profile.pulls p levers.INDEX = ok (decide (Pulls p 4)) := by
  have e : levers.INDEX.val = 2 ^ 4 := by simp [levers.INDEX]
  simp only [levers.Profile.pulls, lift, bind_tc_ok]
  congr 1
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and, e, Nat.and_two_pow, decide_eq_true_eq, Pulls]
  cases p.levers.val.testBit 4 <;> simp

theorem rest_spec (hR : Rests) (P : Party) (hP : FitParty P) (b : Slice U8) : party.levers.Party.rest P b ⦃ r P' =>
    Matches Sent r ((memory P).rest P.signer (bytes b.val)).1 ∧ With P P' ((memory P).rest P.signer (bytes b.val)).2 ⦄ := by
  have same : With P P (memory P) := (Same.refl P).fit hP ⟨hP.memory, le_rfl⟩
  have hk := key_le P.signer.share.group.profile
  unfold party.levers.Party.rest
  simp only [Memory.rest, bytes_length]
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, same⟩
  have c : 10 ≤ b.val.length := by scalar_tac
  rw [if_neg (by omega)]
  refine spec_bind (list_spec P b c) fun o ho => ?_
  rw [← ho]
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, same⟩
  | some i =>
  have hi : i.val < P.lists.val.length := find_lt ho.symm
  simp only [Option.map_some, Option.bind_some, lists_at P hi]
  have shut := spec_mono (close_spec P i profile.MOST_POSITIONS hi) fun R hR => (most_eq ▸ hR).fit hP (close_fit hP.memory ..)
  refine spec_bind (Proof.key_bytes_spec _) fun n hn => ?_
  step as ⟨len, hl⟩
  split
  · rw [if_pos (.inl (by scalar_tac))]
    exact spec_bind shut fun R hR => (spec_ok _).2 ⟨rfl, hR⟩
  have lb : b.val.length = 11 + keyBytes P.signer.share.group.profile := by scalar_tac
  rw [index_eq' _ _ hi, bind_tc_ok]
  split
  swap
  · rw [if_pos (.inr ‹_›)]
    exact spec_bind shut fun R hR => (spec_ok _).2 ⟨rfl, hR⟩
  rw [if_neg fun z => z.elim (· lb) (· ‹_›)]
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (byte_spec b 10#usize (by simp; omega))
  have hk : (UScalar.cast .Usize k).val = byteAt (bytes b.val) 10 := by simpa using hk
  simp only [index_mut_eq' _ _ hi, ek, lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (hR _ _) ?_
  rintro ⟨out, l⟩ ⟨h1, h2⟩
  simp only [uncurry_apply_pair]
  step as ⟨s, hs⟩
  have ls : s.val.length = keyBytes P.signer.share.group.profile := by simp [hs]; omega
  have hs : bytes s.val = (bytes b.val).drop 11 := by rw [hs, bytes_drop]
  have hi' : i.val < (P.lists.set i l).val.length := by simpa using hi
  refine spec_bind (show_spec { P with lists := P.lists.set i l } i _ s hi') ?_
  rintro ⟨r, R⟩ ⟨hr, hR⟩
  have now : opened (P.lists.set i l).val[i.val] = opened l := by simp
  have acc : Accepts (opened l) = Accepts (opened P.lists.val[i.val]) := by rw [h2]; rfl
  have cl (keep) : (memory { P with lists := P.lists.set i l }).close P.signer.share.group.profile i.val keep =
      (memory P).close P.signer.share.group.profile i.val keep := by
    rw [Memory.close, Memory.close, lists_at _ hi', lists_at P hi, now, h2]
    simp [memory, forget, List.map_set, List.eraseIdx_set_eq]
  simp only [now, acc, ls, hs, hk, true_and, cl] at hr hR h1
  have fin : With P R ((memory P).close P.signer.share.group.profile i.val _) := Same.fit ⟨by rw [hR.1], hR.2⟩ hP (close_fit hP.memory ..)
  by_cases a : Accepts (opened P.lists.val[i.val]) (byteAt (bytes b.val) 10) ((bytes b.val).drop 11) <;> simp only [a, if_true, if_false] at hr fin ⊢ <;> subst hr
  · simp only [uncurry_apply_pair, tryBranch, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Committing.take_eq]
    exact (spec_ok _).2 ⟨h1, fin⟩
  · simp only [uncurry_apply_pair, tryBranch, tryBack, bind_tc_ok]
    simpa [Matches] using fin

theorem index_list_spec (hS : Frazil.Starts) {aes} (hX : Real X aes) (P : Party) (hP : FitParty P) (A : Option party.Approval) (w) (b : Slice U8)
    (hI : Pulls P.signer.share.group.profile 4) : party.levers.Party.index_list P (A, w) b ⦃ r P' =>
      match A.elim (.error .Order) ((memory P).start aes P.signer · (bytes b.val) w true) with
      | .ok x => (∃ v, r = .Ok v ∧ Sent v x.1) ∧ With P P' x.2
      | .error e => r = .Err e ∧ With P P' ((memory P).closeNamed P.signer.share.group.profile (bytes b.val)) ⦄ := by
  have fin (e : Abort) : (do let R ← Party.close_named P b; ok ((.Err e : core.result.Result (alloc.vec.Vec U8) Abort), R)) ⦃ r P' =>
      r = .Err e ∧ With P P' ((memory P).closeNamed P.signer.share.group.profile (bytes b.val)) ⦄ :=
    spec_bind (close_named_spec P b) fun R hR => (spec_ok _).2 ⟨rfl, hR.fit hP (closeNamed_fit hP.memory _)⟩
  unfold party.levers.Party.index_list
  cases A with
  | none => simpa [core.result.Result.is_err, tryBranch, tryBack] using fin .Order
  | some A =>
    simp only [uncurry_apply_pair, bind_assoc_eq, Option.elim]
    refine spec_bind (start_spec hS hX P hP A b w true fun _ => hI) ?_
    rintro ⟨r, R, out⟩ h
    rcases hy : (memory P).start aes P.signer A (bytes b.val) w true with e | y <;> simp only [hy, uncurry'_pair] at h ⊢
    · obtain ⟨rfl, rfl⟩ := h
      simpa [core.result.Result.is_err, tryBranch, tryBack] using fin e
    · obtain ⟨rfl, h1, h2⟩ := h
      simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.is_err, Bool.false_eq_true, if_false, tryBranch]
      exact (spec_ok _).2 ⟨⟨_, rfl, h1⟩, h2⟩

omit X in
theorem settle_last {m : Memory} {p n b} (h : Last b) : m.settle p n b = (.ok b, m) := by cases n <;> simp [Memory.settle, h]
theorem answer_spec (hS : Frazil.Starts) (hR : Rests) {aes} (hX : Real X aes) (P : Party) (hP : FitParty P) (A : Option party.Approval) (w)
    (b : Slice U8) (x m) (hk : byteAt (bytes b.val) 0 = 5 ∨ byteAt (bytes b.val) 0 = 6)
    (e : (memory P).sign aes P.signer A (bytes b.val) w = some (x, m)) :
    party.levers.Party.answer P (A, w) b ⦃ r P' => Matches Sent r x ∧ With P P' m ⦄ := by
  have c : 0 < b.val.length := by by_contra c; rw [byteAt_out (by simpa using c)] at hk; omega
  obtain ⟨s, es, hs, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨1#usize⟩ b c)
  have es : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨1#usize⟩ = ok s := es
  have eb : bytes b.val = byte b.val[0] :: bytes s.val := by rw [hs, ← bytes_cons]; exact congrArg bytes (List.drop_eq_getElem_cons c)
  rw [Memory.sign, settle_last (.inr hk)] at e
  rw [byteAt_eq c] at hk
  unfold party.levers.Party.answer
  rw [eb] at e
  simp only [pulls_index, bind_tc_ok, slice_index_eq b 0#usize c, es, decide_eq_true_eq, show (0#usize).val = 0 from rfl] at e ⊢
  generalize b.val[0] = k at *
  have v (n : Fin 256) : byte k = n ↔ k.val = n.val := by rw [Fin.ext_iff, byte_val]
  rw [if_neg (by rw [v]; show _ ≠ 1; omega)] at e
  have k0 : byte k ≠ 0 := by rw [ne_eq, v]; show _ ≠ 0; omega
  split
  swap
  · rw [if_pos ⟨k0, ‹_›⟩] at e
    cases e; exact (spec_ok _).2 ⟨rfl, (Same.refl P).fit hP ⟨hP.memory, le_rfl⟩⟩
  rename_i hI
  rw [if_neg fun z => z.2 hI] at e
  split
  · have k5 : k.val = 5 := by rw [‹k = _›, index_list_val]
    rw [if_neg (by rw [v]; show _ ≠ 6; omega), decide_eq_true ((v 5).2 k5)] at e
    refine spec_bind (index_list_spec hS hX P hP A w s hI) ?_
    rintro ⟨r, R⟩ h
    split at e <;> rename_i ey <;> simp only [ey, uncurry'_pair] at h <;> cases e
    · obtain ⟨⟨v, rfl, hv⟩, h⟩ := h
      simp only [uncurry_apply_pair, tryBranch, bind_tc_ok, ct.open_slice]
      exact (spec_ok _).2 ⟨hv, h⟩
    · obtain ⟨rfl, h⟩ := h
      simp only [uncurry_apply_pair, tryBranch, tryBack, bind_tc_ok]
      simpa [Matches] using h
  · have k6 : k.val = 6 := hk.resolve_left fun z => ‹¬ k = _› (UScalar.eq_of_val_eq (z.trans index_list_val.symm))
    rw [if_pos ((v 6).2 k6)] at e
    refine spec_bind (rest_spec hR P hP s) ?_
    rintro ⟨r, R⟩ ⟨h1, h2⟩
    rw [Option.some.inj e] at h1 h2
    rcases matches_cases h1 with ⟨e', rfl, rfl⟩ | ⟨_, y, rfl, rfl, hy⟩ <;> simp only [uncurry_apply_pair, tryBranch, bind_tc_ok]
    · simp only [tryBack, bind_tc_ok]; simpa [Matches] using h2
    · simp only [ct.open_slice, bind_tc_ok]
      exact (spec_ok _).2 ⟨hy, h2⟩

theorem respond_spec (hS : Frazil.Starts) (hT : Steps) (hW : Waits) (hR : Rests) {aes} (hX : Real X aes) (P : Party) (hP : FitParty P) (A w) (b : Slice U8) (x m)
    (e : (memory P).sign aes P.signer A (bytes b.val) w = some (x, m)) : Party.respond P A w b ⦃ r P' => Matches Sent r x ∧ With P P' m ⦄ := by
  unfold Party.respond
  refine spec_bind (settle_spec P b) ?_
  rintro ⟨r, Q⟩ ⟨h1, h2⟩
  have hQ := h2.fit hP (settle_fit hP.memory ..)
  unfold Memory.sign at e
  rcases hx : (memory P).settle P.signer.share.group.profile 1024 (bytes b.val) with ⟨y, m'⟩
  rw [hx] at e h1 hQ
  obtain rfl : memory Q = m' := hQ.2.1
  have qs : P.signer = Q.signer := h2.signer.symm
  rcases matches_cases h1 with ⟨e', rfl, he⟩ | ⟨i, rest, rfl, he, hi, hrest, hk⟩ <;> dsimp only at he <;> subst he <;>
    simp only [uncurry_apply_pair, tryBranch, bind_tc_ok]
  · cases e; simp only [tryBack, bind_tc_ok]; simpa [Matches] using hQ
  rw [answers_eq, bind_tc_ok]
  split
  · rename_i z
    step as ⟨s, hs⟩
    have hs : bytes s.val = rest := by rw [hrest, hs, bytes_drop]
    refine spec_mono (answer_spec hS hR hX Q hQ.2.2 A w s x m ?_ ?_) fun _ h => ⟨h.1, hQ.after h.2⟩
    · rw [hs, hrest, byteAt_drop]; exact of_decide_eq_true z
    · rw [hs, ← qs, Memory.sign, settle_last hk]; exact e
  rename_i z
  replace hk : byteAt rest 0 < 2 := hk.resolve_right fun c => z (decide_eq_true (by rwa [hrest, byteAt_drop] at c))
  by_cases c : i.val < b.val.length
  swap
  · rw [List.drop_of_length_le (by simp; omega)] at hrest
    subst hrest
    cases e
    simp only [if_neg (show ¬ i < Slice.len b by scalar_tac)]
    step
    exact ⟨rfl, hQ⟩
  obtain ⟨k, ek, hb⟩ : ∃ k, Slice.index_usize b i = ok k ∧ (bytes b.val)[i.val]'(by simpa using c) = byte k :=
    ⟨_, slice_index_eq b i c, List.getElem_map ..⟩
  have c' : i < Slice.len b := by scalar_tac
  obtain ⟨j, ej, hj⟩ := succ_eq i c b.property
  obtain ⟨s, es, hs, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨j⟩ b (by simpa using by omega))
  have es : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨j⟩ = ok s := es
  have hs' : bytes s.val = (bytes b.val).drop (i.val + 1) := by rw [hs, bytes_drop, ← hj]
  rw [List.drop_eq_getElem_cons (by simpa using c), ← hs'] at hrest
  subst hrest
  simp only [hb, byteAt, List.getD_cons_zero, byte_val] at hk e
  simp only [if_pos c', ek, bind_tc_ok, ej, es, qs] at e ⊢
  split
  · have k0 : k.val = 0 := by rw [‹k = view.LIST›, list_val]
    have z0 : byte k = 0 := Fin.ext (by rw [byte_val, k0]; rfl)
    rw [z0, if_neg (by decide), if_neg (by simp), if_neg (by decide), decide_eq_false (by decide)] at e
    have named := close_named_spec Q s
    have fin (e' : Abort) (he : some ((.error e' : Except Abort Common.Bytes), (memory Q).closeNamed Q.signer.share.group.profile (bytes s.val)) = some (x, m)) :
        (do let R ← Party.close_named Q s; ok ((.Err e' : core.result.Result (alloc.vec.Vec U8) Abort), R)) ⦃ r P' => Matches Sent r x ∧ With P P' m ⦄ := by
      cases he
      exact spec_bind named fun R hR => (spec_ok _).2 ⟨rfl, hQ.after (hR.fit hQ.2.2 (closeNamed_fit hQ.2.2.memory _))⟩
    cases A with
    | none => simpa [core.result.Result.is_err, tryBranch, tryBack] using fin _ e
    | some A =>
      simp only [bind_assoc_eq]
      refine spec_bind (start_spec hS hX Q hQ.2.2 A s w false nofun) ?_
      rintro ⟨r, R, out⟩ h
      simp only [Option.elim] at e
      rcases hy : (memory Q).start aes Q.signer A (bytes s.val) w false with e' | y <;> simp only [hy, uncurry'_pair] at h e
      · obtain ⟨rfl, rfl⟩ := h
        simpa [core.result.Result.is_err, tryBranch, tryBack] using fin _ e
      · obtain ⟨rfl, h1, h2⟩ := h
        cases e
        simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.is_err, Bool.false_eq_true, if_false, tryBranch]
        step
        exact ⟨h1, hQ.after h2⟩
  · have k1 : byte k = 1 := by
      have : k.val ≠ 0 := fun z => ‹¬ k = view.LIST› (UScalar.eq_of_val_eq (z.trans list_val.symm))
      exact Fin.ext (by rw [byte_val]; show _ = 1; omega)
    rw [if_pos k1] at e
    refine spec_bind (advance_spec hT hW hX Q hQ.2.2 s x m e) ?_
    rintro ⟨r, R, out⟩ ⟨h1, h2⟩
    rcases matches_cases h1 with ⟨e', rfl, rfl⟩ | ⟨_, y, rfl, rfl, hy⟩ <;> simp only [uncurry_apply_pair, tryBranch, bind_tc_ok]
    · simp only [tryBack, bind_tc_ok]; simpa [Matches] using hQ.after h2
    · step
      exact ⟨hy, hQ.after h2⟩

theorem signing_of (hS : Frazil.Starts) (hT : Steps) (hW : Waits) (hR : Rests) : Signing := by
  intro aes hX P hP
  refine ⟨spec_mono (withdraw_spec P) fun R h => h.fit hP (closeAll_fit hP.memory _), ?_, fun A => respond_spec hS hT hW hR hX P hP A false⟩
  simp only [Party.discard, stock.Stock.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.clear,
    bind_tc_ok, spec_ok]
  exact ⟨rfl, rfl, hP.signer, FitMemory.empty .., nofun, by have := hP.named; dsimp only at this ⊢; split <;> simp_all⟩

end Refine.Frazil.Holder
