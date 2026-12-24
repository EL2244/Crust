import Refine.MoulinHelpedSealed.ChosenMoves.Proof.FileStart
open Common MoulinMajority MoulinHelped
/-! # The calls that sign a key file in six rounds -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
variable {G : Setup} {X : Tables} {role : Role} {pub : ℕ → ℕ → Fq} {H : Here G} {keep : OutputShares} {p : ReadyBatch} {b : sign.Batch}

/-- As file_spend, with the digest of the message. -/
theorem file_spend_mu (h : ReadyAs role pub b H keep p) (nb m : Slice U8) (ln : nb.val.length < 2 ^ 60) {kind : Slice U8} {k : Fin 256} (hk : bytes kind.val = [k]) :
    key_file.spend (X := X.ext) b nb m kind ⦃ r => let ts := nats nb.val
      (Free p ts → ∃ s, r.1 = .Ok s ∧ r.2.key = b.key ∧ ReadyAs role pub r.2 H keep (less p ts) ∧ LiveIs role keep pub (imageIn p ts) s.live.val ts ∧
        ChannelIs role false 0 s.ch (opened X H p.maskedKey ts (bytes m.val) k) ∧ r.2.ch = b.ch ∧ r.2.extra = b.extra ∧ bytes s.mu.val = muAt X p (bytes m.val)) ∧
      (¬ Free p ts → r = (.Err .Task, b)) ⦄ := by
  have mx : Usize.max = 2 ^ 64 - 1 := h.ch.group.sound.max
  unfold key_file.spend
  simp only [bind_tc_ok, h.numbered, req_true, try_ok]
  refine spec_bind (core.slice.Slice.is_empty_spec nb) fun z hz => spec_bind (file_free h nb _) ?_
  rintro ⟨b0, free⟩ ⟨e0, hf⟩
  obtain rfl : b = b0 := e0.symm
  have zn : (decide ¬ z = true) = true ↔ nats nb.val ≠ [] := by simp [hz, nats, List.length_eq_zero_iff]
  rw [zn] at hf
  cases free
  · simp only [req_false, try_err, try_back, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨fun a => absurd (hf.2 a) nofun, fun _ => rfl⟩
  have a : Free p (nats nb.val) := hf.1 rfl
  simp only [req_true, try_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (file_move h nb rfl (a.asked h) a.2.2) ?_
  rintro ⟨b', live⟩ ⟨e1, e2, e0, hb', hl⟩
  dsimp only at e1 e2 e0 hb' hl
  simp only [uncurry_apply_pair]
  refine spec_bind (counted_eq nb (by omega)) fun cv ecv => ?_
  refine spec_bind (branch_kind (X := X) hb'.ch (by have := h.past; show H.l.n ≠ 0; omega) _ m hk) fun c ⟨hc₀, _⟩ => ?_
  refine spec_bind (to_vec_spec nb) fun nv env => spec_bind (Fips.mu_spec (X := X.core) hb'.key m) fun _ eu =>
    (spec_ok _).2 ⟨fun _ => ⟨_, rfl, e2, hb', hl, hc₀.congr rfl rfl rfl rfl ?_ rfl rfl fun _ => rfl, e1, e0, eu⟩, fun u => absurd a u⟩
  rw [Gate.deref_val, ecv]; rfl
/-- The guards of the named attempts are erased, and the others stay. -/
theorem file_clear (nb : Slice U8) (n : Usize) (hn : n.val ≤ nb.val.length) (v : alloc.vec.Vec (Option moulin_helped.deposit.Guard))
    (hv : n.val ≠ 0 → ∀ τ ∈ nats nb.val, τ < v.val.length) :
    moulin_helped.long_file.Ready.filed_long_loop ⟨0#usize, n⟩ v nb ⦃ r => r.val.length = v.val.length ∧ ∀ τ ∉ nats nb.val, r.val[τ]? = v.val[τ]? ⦄ := by
  unfold moulin_helped.long_file.Ready.filed_long_loop
  refine index_loop _ (fun _ (x : alloc.vec.Vec (Option moulin_helped.deposit.Guard)) => x.val.length = v.val.length ∧ ∀ τ ∉ nats nb.val, x.val[τ]? = v.val[τ]?) _ _ _ _
    (by simp) ⟨rfl, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi en ⟨e1, e2⟩
    replace hi : i.val < n.val := by simpa using hi
    have hi' : i.val < nb.val.length := by omega
    have mem : nb.val[i.val].val ∈ nats nb.val := List.mem_map_of_mem (List.getElem_mem hi')
    have lt := hv (by omega) _ mem
    simp only [moulin_helped.long_file.Ready.filed_long_loop.body, en, bind_tc_ok]
    step as ⟨u, e4⟩
    have cn : (UScalar.cast .Usize u).val = nb.val[i.val].val := by scalar_tac
    simp only [Std.lift, bind_tc_ok]
    step as ⟨o, back, eo, eb⟩
    refine ⟨_, rfl, by simp [eb, e1], fun τ w => ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq, cn]
    rw [List.getElem?_set_ne (fun c => w (by rw [← c]; exact mem)), e2 _ w]
  · rintro it it' x en h
    simp only [moulin_helped.long_file.Ready.filed_long_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
variable {r : moulin_helped.deposit.Ready} {share : committee.Share} {y : Bytes} {x : Stored} {Gd : ℕ → moulin_helped.deposit.Guard → Prop}
/-- At a holder, on the share of the batch, the inner call starts six rounds on the string of the report. -/
theorem file_long (hG : Laid G) (h : ReadyIn .live pub Gd r H keep p) (hs : ShareIs X share H.l.party p.key y x)
    (keys : ∀ i ∈ H.l.task.parties, i ≠ H.l.party → H.keys i = x.keys (G.point i)) (mine : blockAt 64 (placeOf H.l.task H.l.party) (bytes r.batch.ch.pair_keys.val) = List.replicate 64 0) (zero : x.keys (G.point H.l.party) = List.replicate 64 0)
    (named : bytes r.named.1.val = List.ofFn (X.hashOf "cohort" [y]) ∧ bytes r.named.2.val = x.view)
    (request nb old : Slice U8) (ho : old.val.length < 2 ^ 60) (ln : nb.val.length < 2 ^ 60) (lr : request.val.length < 2 ^ 60)
    (asks : bytes request.val = encode [bytes r.batch.ch.session.val, counted (nats nb.val), 255 :: List.ofFn (X.hashOf "holds" [reportOf X y x.view p.key (bytes old.val)]), [2]]) :
    moulin_helped.long_file.Ready.own_long (X := X.ext) r request share old ⦃ z => let ts := nats nb.val
      let m := 255 :: List.ofFn (X.hashOf "holds" [reportOf X y x.view p.key (bytes old.val)])
      (Free p ts → ∃ s v, z.1 = .Ok (s, v) ∧ bytes v.val = sentAt X .live (firstSent X H p.maskedKey ts m) {} ∧ ReadyIn .live pub Gd z.2 H keep (less p ts) ∧ Same z.2 r ∧
        SignAt X .live pub H keep p ts (muAt X p m) 0 (fun _ => none) s (firstSent X H p.maskedKey ts m) (after1 H.l.task H.l.party p ts (muAt X p m))) ∧
      (¬ Free p ts → z = (.Err .Task, r)) ⦄ := by
  have hg : GroupIs r.batch.ch.group H.l.task := h.batch.ch.group
  have T := hg.sound
  obtain ⟨S, K, Z, et⟩ := h.batch.task
  have rc : H.l.task.receivers = ∅ := by rw [et]; rfl
  have cm : H.l.task.committee = p.key.committee := by rw [et]; rfl
  obtain ⟨_, ew, hw⟩ := spec_imp_exists (Own.whole_spec share (Own.ShareIs.whole X hG hs).2)
  obtain rfl := hw.2 (Own.ShareIs.whole X hG hs).1
  obtain ⟨a, ea, ha⟩ := spec_imp_exists ((hs.shared.2.1.indexed hG).admits_spec r.batch.ch.group.old.deref)
  have e : nats r.batch.ch.group.old.deref.val = _ := (congrArg nats (deref_val _)).trans hg.old
  have big : G.threshold p.key.committee ≤ H.l.task.parties.card := by
    have := T.task.2.2.1
    rw [et] at this ⊢
    exact (this.2.1.ge.trans (Finset.card_le_card this.2.2)).trans Finset.card_image_le
  obtain rfl : a = true := ha.2 ⟨e ▸ sorted_points hG.ok T.task.1, by
    have l := congrArg List.length e; rw [nats_length, List.length_map, Task.partyList, Finset.length_sort] at l; exact l ▸ big, e ▸ cm ▸ hG.points_le T.task.1⟩
  obtain ⟨ks, ek, hk₀⟩ := spec_imp_exists (placed_spec X hG hs hg cm)
  have hk := hk₀ _ (fun _ _ => rfl) (by simp [rc])
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (same_spec (alloc.vec.Vec.deref (show alloc.vec.Vec U8 from ks)) (alloc.vec.Vec.deref (show alloc.vec.Vec U8 from r.batch.ch.pair_keys)))
  rw [Gate.deref_val, Gate.deref_val] at hc
  have sized (n) : x.keys n ≠ [] := fun u => by have := hs.sized n; rw [u] at this; cases this
  obtain ⟨k₁, k₂⟩ := (if_pos rfl).mp h.batch.ch.keys
  obtain rfl : c = true := hc.2 (by
    rw [Key.flat_blocks 64 (partyList H.l.task).length (bytes (show alloc.vec.Vec U8 from ks).val) (by rw [bytes_length]; exact (hk H.l.party).1),
      Key.flat_blocks 64 (partyList H.l.task).length (bytes (show alloc.vec.Vec U8 from r.batch.ch.pair_keys).val) (by rw [bytes_length]; exact k₁)]
    refine List.flatMap_congr fun n hn => ?_
    have lt := List.mem_range.1 hn
    have mj := List.getElem_mem lt
    rw [← T.placeOf_at lt]
    generalize (partyList H.l.task)[n] = j at mj
    have mp : j ∈ H.l.task.parties := (mem_partiesOf.1 mj).resolve_right (by simp [rc])
    obtain ⟨o, -, no⟩ := Finset.exists_mem_ne (s := H.l.task.parties) (by have lo := (hs.shared.2.1.indexed hG).low; omega) j
    rw [(hk o).2 j mj no.symm (sized _)]
    by_cases u : j = H.l.party
    · rw [u]; exact zero.trans mine.symm
    · exact ((k₂ j mj u (by show H.keys j ≠ []; rw [keys j mp u]; exact sized _)).trans (keys j mp u)).symm)
  have two : byte moulin_helped.deposit.LONG = 2 := by unfold moulin_helped.deposit.LONG; rfl
  obtain ⟨_, ez, -, yes⟩ := spec_imp_exists (asked_spec hG T.wide hs.shared r request old lr ho moulin_helped.deposit.LONG)
  obtain ⟨v₀, rfl, rfl⟩ := yes nb (two ▸ asks)
  have kb : share.public.key.bytes = r.batch.key.bytes := by
    have := hs.shared.2.2.2.2.trans h.batch.key.2.2.symm
    exact Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun a b e => UScalar.eq_of_val_eq (congrArg Fin.val e)) this)
  have kt : share.public.key.t.deref.val = r.batch.key.t.deref.val := by
    rw [Gate.deref_val, Gate.deref_val]
    exact List.map_injective_iff.2 (fun a b e => UScalar.eq_of_val_eq e) (hs.shared.2.2.2.1.trans h.batch.key.2.1.symm)
  have serves : moulin_helped.deposit.Ready.serves (X := X.ext) r share.public = ok true := by
    have wide := h.batch.toLoaded.wide; have top := r.batch.ch.group.old.property
    obtain ⟨i, ei, -⟩ := spec_imp_exists (Usize.add_spec (x := r.batch.ch.group.f) (y := 1#usize) (by scalar_tac))
    obtain ⟨_, ed, rfl⟩ := spec_imp_exists ((hs.shared.2.1.indexed hG).hash_spec X)
    unfold moulin_helped.deposit.Ready.serves
    simp only [fips.PublicKey.impl.bytes, fips.PublicKey.impl.t, bind_tc_ok, kb, arrays_ne, values_ne, kt, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, ei, ed]
    split
    · rfl
    · exact (names_eq r _ _).trans (congrArg ok (decide_eq_true ⟨(bytes_arr64 _).trans named.1.symm, hs.shared.1.trans named.2.symm⟩))
  unfold moulin_helped.long_file.Ready.own_long
  simp only [ew, ea, ek, if_true, bind_tc_ok, uncurry_apply_pair, req_true, try_ok, Moulin.secret_deref]
  erw [ec]
  simp only [req_true, try_ok, bind_tc_ok, ez]
  generalize v₀.deref = nb at *
  have inner : moulin_helped.long_file.Ready.filed_long (X := X.ext) r nb share.public old ⦃ z => let ts := nats nb.val
      let m := 255 :: List.ofFn (X.hashOf "holds" [reportOf X y x.view p.key (bytes old.val)])
      (Free p ts → ∃ s v, z.1 = .Ok (s, v) ∧ bytes v.val = sentAt X .live (firstSent X H p.maskedKey ts m) {} ∧ ReadyIn .live pub Gd z.2 H keep (less p ts) ∧ Same z.2 r ∧
        SignAt X .live pub H keep p ts (muAt X p m) 0 (fun _ => none) s (firstSent X H p.maskedKey ts m) (after1 H.l.task H.l.party p ts (muAt X p m))) ∧
      (¬ Free p ts → z = (.Err .Task, r)) ⦄ := by
    unfold moulin_helped.long_file.Ready.filed_long
    refine spec_bind (enough h.batch.toLoaded.wide) fun i ei => ?_
    simp only [ei, req_true, try_ok, bind_tc_ok, serves]
    refine spec_bind (report_spec hG T.wide hs.shared old ho) fun v ev => spec_bind (message_spec (X := X) _) fun m em => ?_
    rw [Gate.deref_val, ev] at em
    rw [← em, ← Gate.deref_val m]
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (file_spend_mu (X := X) h.batch nb m.deref ln (kind_bytes moulin_helped.deposit.LONG)) ?_
    rintro ⟨z, b'⟩ ⟨yes, no⟩
    rw [two] at yes
    by_cases a : Free p (nats nb.val)
    swap
    · cases no a
      simp only [try_err, try_back, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨fun u => absurd u a, fun _ => rfl⟩
    obtain ⟨s, rfl, ek, hb', hl, hc', ec, ex, eu⟩ := yes a
    replace ex (u : Role.live = .live) : alloc.vec.Vec.val b'.extra.1 = [] ∧ alloc.vec.Vec.val b'.extra.2 = [] := (show b'.extra = _ from ex) ▸ h.extra u
    have ask := a.asked h.batch
    simp only [try_ok, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.is_empty]
    refine spec_bind (Pₘ := fun n : Usize => n.val ≤ nb.val.length ∧ (n.val ≠ 0 → r.guards.val ≠ [])) ?_ fun n hn => ?_
    · split <;> rename_i u
      · exact (spec_ok _).2 ⟨by simp, fun c => absurd rfl c⟩
      · exact (spec_ok _).2 ⟨by simp, fun _ c => u (by simp [c])⟩
    refine spec_bind (file_clear nb n hn.1 r.guards fun c τ u => ?_) fun w ⟨l1, l2⟩ => ?_
    · obtain ⟨g, eg, -⟩ := (h.guards.resolve_left (hn.2 c)).2 τ (a.2.2 τ u)
      exact (List.getElem?_eq_some_iff.1 eg).1
    have rd : ReadyIn .live pub Gd { r with batch := b', guards := w } H keep (less p (nats nb.val)) := ⟨hb', h.live, h.guards.imp
      (fun u => List.length_eq_zero_iff.1 (l1.trans (List.length_eq_zero_iff.2 u))) fun ⟨g1, g2⟩ => ⟨l1.trans g1, fun τ u => by
        have : τ ∉ nats nb.val := fun c => u (if_pos c)
        rw [show w.val[τ]? = _ from l2 τ this]; exact g2 τ fun c => u ((if_neg this).trans c)⟩, ex⟩
    have sm : Same { r with batch := b', guards := w } r := ⟨rfl, rfl, rfl, by rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff]; exact l1 ▸ .rfl, ek, ec, rfl⟩
    exact spec_bind (start_spec h.batch.toLoaded ask hl hc' eu) fun q ⟨e1, e2⟩ => (spec_ok _).2 ⟨fun _ => ⟨_, _, rfl, e1, rd, sm, e2⟩, fun u => absurd a u⟩
  refine spec_bind inner ?_
  rintro ⟨z, b'⟩ hz
  cases z
  · erw [uncurry_apply_pair, try_ok, bind_tc_ok]; exact (spec_ok _).2 hz
  · erw [uncurry_apply_pair, try_err, bind_tc_ok]; dsimp only; erw [try_back, bind_tc_ok]; exact (spec_ok _).2 hz
end Refine.Helped.Sign
