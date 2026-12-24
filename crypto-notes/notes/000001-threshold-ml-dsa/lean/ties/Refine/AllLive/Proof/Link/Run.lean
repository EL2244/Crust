import Refine.AllLive.Proof.Link.RunTools
/-! # The honest run on the public calls -/
noncomputable section
namespace AllLive.Tie.Linked
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive (Row Record Dealt Signer Committed Session Flagged rows H deal encapsulate commit reveal flag respond)
section
variable {φ : Fns} {O : Oracles} [all_live.Ext] {R : (r : Row) → Links r} {desk} (M : Claims φ O R)
  (D : CoordinatorClaims φ O R desk) (L : PartyHeads φ O R) (K : DeskHeads φ O R desk) {r : Row} (hr : r ∈ rows)
include M D L K hr

/-- From the accept bits to the end. -/
theorem last_round (v : Drawn r) {g} {s : link.Session} {x : r.Party → link.Signer} {f : r.Party → link.Flagged × alloc.vec.Vec U8}
    {a : r.Party → Signer r} {fl : r.Party → Flagged r} {d : Desk r} {lb}
    (hg : (R r).group g v.record) (hx : ∀ i, (R r).signer (x i).inner (a i)) (hs : desk r s.inner v.record d) (st : d.stage = 3)
    (sl : s.list.val = []) (hf : ∀ i, (R r).flagged (f i).1.inner (a i) (fl i) ∧ dig (f i).1.session = dig s.session ∧
      bytes (f i).2.val = replyHead (dig s.session) (i.val + 1) 2 [] ++ bitsBytes (v.bits i))
    (hp : ∀ k, pickOf φ O v.record d k = v.pick O k) (hi : ∀ i, (a i).i = i) (hk : ∀ i j, (a i).keys j = (a j).keys i)
    (ha : ∀ i, (a i).x = v.x i) (hl : ∀ i, fl i = ⟨lb, v.y i, fun k => (v.pick O k).map fun p => ⟨p.ct, p.c⟩, v.bits i⟩) (b : Bytes) :
    Sure ((gathered fun i => (f i).2) >>= fun bits => steps (s.flagged g bits) >>= fun
      | (none, _) => pure (b, none)
      | (some request, s) =>
        (parties fun i => passes ((x i).respond (f i).1 request.deref)) >>= gathered >>= fun responses =>
        steps (s.responded g responses) >>= fun (σ, _) => pure (b, σ.map fun σ => bytes σ.val))
      fun y => y = (b, v.signature O) := by
  have hN := (tame hr).sizes.2.2
  have own_group {s d} (h : desk r s v.record d) := K.tests.2.2.2 r hr s _ d g h hg
  refine (sure_gathered hN _ fun i => (hf i).2.2).then fun bits' ⟨l', e'⟩ => ?_
  have all {bits : Slice (alloc.vec.Vec U8)} (e : owned bits.val = .ofFn fun i => bitsBytes (v.bits i)) : (fun k : Fin r.K => (List.range r.N).all fun j => bitsOf r.K ((owned bits.val).getD j []) k) =
      fun k => decide (∀ i, v.bits i k) := funext fun k => by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, e]
    exact ⟨fun h i => by have := h i.val (List.mem_range.2 i.isLt); rwa [getD_ofFn, bitsOf_bitsBytes] at this,
      fun h j hj => by rw [getD_ofFn _ ⟨j, List.mem_range.1 hj⟩, bitsOf_bitsBytes]; exact h _⟩
  have asked : askedOf φ O v.record d (fun k => decide (∀ i, v.bits i k)) = v.asked O := by
    simp only [askedOf, Drawn.asked, hp, Bool.decide_and, Bool.decide_eq_true]
  have good {bits : Slice (alloc.vec.Vec U8)} (e : owned bits.val = .ofFn fun i => bitsBytes (v.bits i)) :
      firstBadBits (owned bits.val) r.K = none := List.find?_eq_none.2 fun j hj k => of_decide_eq_true k (by
    rw [e, List.length_ofFn, List.mem_range] at hj
    exact ⟨_, e ▸ getD_ofFn _ ⟨j, hj⟩⟩)
  refine (sure_turn (desk r · v.record) (K.flagged r hr s _ d g ⟨hs, .inl ⟨hg, own_group hs⟩⟩ bits') ⟨own_group hs, st, l'⟩ l'
    (by rw [sl]; exact e') (fun bits => D.flagged r hr s.inner _ d g hs hg bits) (fun bits l e y k => by
    rw [if_neg (fun c => c.elim (· st) (· l)), good e] at k
    simp only [all e, asked] at k
    exact k) (by rintro y (_ | w) s' h; exacts [⟨_, congrArg Prod.fst h⟩, ⟨_, congrArg Prod.fst h.choose_spec.1⟩])).then ?_
  rintro ⟨o, s₁⟩ ⟨_ | want', s', ho, hs, p⟩ <;> dsimp only at ho hs p ⊢ <;> split at ho <;> try cases ho
  · next c => cases p; exact ⟨_, rfl, by rw [Drawn.signature, c]; rfl⟩
  next c =>
  obtain ⟨request, p, hq⟩ := p
  cases p
  have ho : bytes want'.val = wantBytesList (v.asked O) := Option.some.inj ho
  obtain ⟨qb, qh⟩ := body_of (q := request.deref) (by rw [deref_val, hq]) (short_length _)
  have sorted : (v.asked O).Pairwise (· < ·) := ((List.pairwise_lt_finRange _).filter _).sublist (List.take_sublist ..)
  have mem (k) (h : k ∈ v.asked O) : (∀ i, v.bits i k) ∧ (v.pick O k).isSome :=
    of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_take h)).2
  have want : IsWant (bytes (body request.deref).val) (v.asked O).toFinset := ⟨by simpa [List.toFinset_nonempty_iff] using c,
    (List.toFinset_card_le _).trans (List.length_take_le ..), by rw [qb, ho, wantBytes, listOf_toFinset sorted]; rfl⟩
  let z (i : r.Party) (k : Fin r.K) : Vec 5 Fq := (answerAt O (a i) (fl i) k).getD 0
  have ez (i k p) (h : v.pick O k = some p) : answerAt O (a i) (fl i) k =
      some (modq ((v.y i k).1 + scale p.c (v.x i).1) + ∑ j, signedMask O (a i) lb k.val j) := by
    rw [answerAt, hl, ha]; simp only [h, Option.map_some]
  refine ((sure_parties (P := fun i (out : alloc.vec.Vec U8) =>
    bytes out.val = replyHead (dig s.session) (i.val + 1) 3 (bytes want'.val) ++
      (v.asked O).flatMap fun k => bitPack 23 fun m => (z i k m).val) fun i => ?_).then fun _ h =>
    sure_gathered hN _ h).then fun zs' ⟨l', e'⟩ => ?_
  · refine sure_passes (L.respond r hr _ _ _ (hx i) (.inl ⟨_, _, (hf i).1⟩) request.deref) fun y k => ?_
    rw [(hf i).2.1, if_neg (not_not.2 qh), hi, qb] at k
    refine (k.gives (Q := fun out => bytes out.val = (v.asked O).flatMap fun k => bitPack 23 fun m => (z i k m).val)
      (M.respond r hr _ _ _ _ _ (hx i) (hf i).1 _) fun y k => ?_).elim fun w k => by have := k.2; rwa [k.1] at this
    have bits : ∀ k ∈ (v.asked O).toFinset, (fl i).bits k := fun k h => by rw [hl]; exact (mem k (List.mem_toFinset.1 h)).1 i
    rw [if_neg (own _)] at k
    have k := k.2 _ want
    rw [if_neg (not_not.2 bits), run_respond _ _ ⟨want.1, want.2.1, bits⟩] at k
    obtain ⟨_, ⟨⟩, out, rfl, ko⟩ := k
    refine ⟨out, rfl, ko.trans ?_⟩
    rw [responses_listOf, listOf_toFinset sorted]
    refine List.flatMap_congr fun k h => ?_
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (mem k h).2
    simp only [answerBytes, z, ez i k p hp, Option.elim_some, Option.getD_some]
  refine (sure_turn (Q := fun out => out.map (fun v => bytes v.val) = v.signature O) (desk r · v.record)
    (d := { flaggedDesk d (v.asked O) fun k => decide (∀ i, v.bits i k) with stage := 5 })
    (K.responded r hr ⟨s', s.session, 3#u8, want'⟩ _ _ g ⟨hs, .inl ⟨hg, own_group hs⟩⟩ zs') ⟨own_group hs, rfl, l'⟩ l' e'
    (fun zs => D.responded r hr s' _ _ g hs hg zs) (fun zs l e y k => ?_) fun y w s' h => ⟨_, congrArg Prod.fst h⟩).then ?_
  swap
  · rintro ⟨σ, _⟩ ⟨w, s', h, -, p⟩
    cases p
    exact ⟨_, rfl, congrArg _ h⟩
  have fit : firstOff (owned zs.val) (3680 * (v.asked O).length) = none := by
    rw [e]; exact firstOff_none fun j => Fips204.length_flatMap_const _ _ _ fun _ => by rw [bitPack_length]
  have read (j : r.Party) (m hm i) : responseOf ((owned zs.val).getD j.val []) m i = (z j ((v.asked O)[m]'hm) i).val := by
    rw [e, getD_ofFn, responseOf_flatMap]
  have narrow : firstWideAll (owned zs.val) (v.asked O).length = none :=
    List.findSome?_eq_none_iff.2 fun m hm => List.find?_eq_none.2 fun j hj k => by
      rw [e, List.length_ofFn, List.mem_range] at hj
      obtain ⟨i, hi⟩ := of_decide_eq_true k
      rw [read ⟨j, hj⟩ m (List.mem_range.1 hm)] at hi
      exact absurd (ZMod.val_lt _) (not_lt.2 hi)
  have sig : firstSignature φ O v.record (flaggedDesk d (v.asked O) fun k => decide (∀ i, v.bits i k)) (owned zs.val) = v.signature O := by
    refine findSome_range _ (v.asked O) _ fun m hm => ?_
    obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.1 (mem _ (List.getElem_mem hm)).2
    rw [show pickOf φ O v.record (flaggedDesk ..) _ = pickOf φ O v.record d _ from rfl, hp, hp', Option.bind_some, Option.bind_some]
    refine congrArg _ ?_
    simp only [read _ m hm, ZMod.natCast_zmod_val, z, ez _ _ p hp', Option.getD_some]
    rw [sum_add_distrib, masks_cancel a hi hk, add_zero, sum_responses]; rfl
  rw [if_neg (fun c => c.elim (· rfl) (· l))] at k
  rw [show (flaggedDesk d (v.asked O) fun k => decide (∀ i, v.bits i k)).asked = v.asked O from rfl, fit, narrow, sig] at k
  exact k

theorem tracks (seeds coins fresh ask) (ctx msg : Slice U8)
    (kem : ∀ i, let ek i := φ.ek (seeds i); let c := run (κ := φ) O (encapsulate (dealt φ r (seedFor O r coins ek)) ek i)
      φ.dec (seeds i) c.1 = c.2) :
    Tracks (linked r seeds coins fresh ask ctx msg) (plainRun φ O r seeds coins fresh (bytes ctx.val) (bytes msg.val))
      fun y v => y = (recordBytes r v.record, v.signature O) := by
  have ⟨h1, h2, hN⟩ := (tame hr).sizes
  unfold linked plainRun
  obtain ⟨row, e, hrow⟩ := find_ok (Y := ⟨φ, r, ∅, 0, 0⟩) M hr
  refine Sure.bind (P := (IsRow · r)) ⟨row, e, hrow⟩ fun row hrow => ?_
  refine ((sure_parties (P := fun i (k : alloc.vec.Vec U8) => bytes k.val = bs (φ.ek (seeds i))) fun i => ?_).then fun _ h =>
    sure_gathered hN _ h).bind fun keys ⟨l, e⟩ => ?_
  · obtain ⟨k, e, h⟩ := spec_imp_exists (M.enrol (arr 64#usize (seeds i)))
    exact ⟨k, by rw [OptionT.run_lift, e]; exact bind_tc_ok .., dig_arr (seeds i) ▸ h⟩
  refine (tracks_passes (P := fun out d => bytes out.1.val = recordBytes r d.record ∧
    owned out.2.val = (List.finRange r.N).map fun i => parcelBytes (d.parcels i) ++ recordTag (d.keys i i) (i.val + 1) (gidOf φ O d.record))
    (L.deal r hr row hrow keys (arr 64#usize coins)) fun y k => k.tracks (Q := fun out (d : Dealt r φ.kem) => bytes out.1.val = recordBytes r d.record)
      (M.deal r hr row hrow keys (arr 64#usize coins)) (fun y k => ?_) fun y d hd q k => ?_).bind ?_
  · rw [if_neg (not_not.2 l), e, dig_arr] at k
    split at k
    · next j ej =>
      rw [run_deal, if_neg fun c => by rw [firstBad_none c] at ej; cases ej]
      exact ⟨_, k⟩
    · simp only [getD_ofFn, fix_ofFn] at k
      split at k <;> rename_i c <;> rw [c]
      exacts [⟨_, k⟩, let ⟨_, e, k⟩ := k; ⟨_, e, k.1⟩]
  · simp only [e, dig_arr, getD_ofFn, fix_ofFn, hd, Option.mem_def, Option.some.injEq, exists_eq_left'] at k
    obtain ⟨z, rfl, k1, k2⟩ := k
    exact ⟨z, rfl, k1 ▸ q, k2⟩
  rintro ⟨record, parcels⟩ d ⟨hrec, hpar⟩ hd
  dsimp only at hrec hpar ⊢
  have fits := dealt_fits hd
  have hb : bytes record.deref.val = recordBytes r d.record := by rw [deref_val, hrec]
  rw [run_groupOf]
  let a (i : r.Party) : Signer r := ⟨⟨gidOf φ O d.record, pkOf O d.record, tOf d.record⟩, i, d.x i, d.keys i⟩
  refine (sure_parties (P := fun i (x : link.Signer) => (R r).signer x.inner (a i)) fun i => ?_).bind fun x hx => ?_
  · have lt := i.isLt
    have iv : (u16 (i.val + 1)).val = i.val + 1 := u16_val (by omega)
    have lp : parcels.val.length = r.N := by simpa [owned] using congrArg List.length hpar
    have hp' : bytes parcels.val[i.val]!.deref.val = parcelBytes (d.parcels i) ++ recordTag (d.keys i i) (i.val + 1) (gidOf φ O d.record) := by
      rw [deref_val, ← owned_getD _ (by omega), hpar, ← List.ofFn_eq_map, getD_ofFn]
    have hp := untagged_of hp' (first_len ..)
    obtain ⟨pl, pp⟩ := parcelOf_parcelBytes (d.parcels i)
    refine sure_passes (L.load _ _ _ _) fun y k => (k.gives (Q := ((R r).signer · (a i))) (M.load _ _ _ _) fun y k => ?_).elim
      fun x k => ⟨⟨x⟩, (k.2 r hr _ k.1).trans (if_pos (hp ▸ hp')), k.1⟩
    have k := k.2 r hr d.record fits hb
    rw [dif_neg (by omega), if_neg (not_not.2 (by rw [Slice.length, ← bytes_length, hp, pl]))] at k
    simp only [iv, Nat.add_sub_cancel, Fin.eta, dig_arr, hp, pp, load_dealt hd hr i _ (kem i)] at k
    obtain ⟨x, rfl, k, -⟩ := k
    exact ⟨x, rfl, k⟩
  refine (sure_passes (P := ((R r).group · d.record)) (M.read _) fun y k => ?_).bind fun g hg => ?_
  · obtain ⟨g, rfl, k, -⟩ := k.2 r hr d.record fits hb
    exact ⟨g, rfl, k⟩
  refine (tracks_parties (P := fun i y c => (R r).committed y.1 (a i) c.1 ∧
    bytes y.2.val = replyHead (gidOf φ O d.record) (i.val + 1) 0 (bytes ask.val) ++ commitBytes (c.1.cm, c.2)) fun i =>
    tracks_passes (L.commit r hr _ _ (hx i) ask.to_slice (arr 48#usize (fresh i))) fun y k => ?_).bind fun c m hc _ => ?_
  · rw [if_neg (by simp [Slice.length]), to_slice_val] at k
    refine k.tracks (Q := fun y c => (R r).committed y.1 (a i) c.1 ∧ bytes y.2.val = commitBytes (c.1.cm, c.2))
      (M.commit r hr _ _ (hx i) (arr 48#usize (fresh i))) (fun y k => ?_) fun y c _ q ⟨z, e, k1, k2⟩ => ⟨z, e, k1 ▸ q.1, q.2 ▸ k2⟩
    rw [seed_arr] at k
    split at k <;> rename_i c <;> rw [c]
    exacts [⟨_, k⟩, k]
  refine (sure_gathered hN _ fun i => (hc i).1.2).bind fun commits' ⟨l', e'⟩ => ?_
  refine (sure_passes (P := fun s : link.Session => desk r s.inner d.record ⟨gidOf φ O d.record, 1, fun j => (m j).1.cm, ∑ j, (m j).2,
    List.replicate 64 0, 0, [], 0⟩ ∧ s.list.val = []) (K.committed r hr g _ hg ask commits') fun y k => ?_).bind fun s ⟨hs, sl⟩ => ?_
  · obtain ⟨u, st⟩ := under_of l' e'
    rw [if_neg (not_not.2 l'), if_neg (not_not.2 u)] at k
    obtain ⟨commits, w, k⟩ := k
    obtain ⟨l, e⟩ := st _ w
    obtain ⟨s, hs, z, ez, k⟩ := k.gives (D.committed r hr g _ hg commits) fun y k => by
      rw [if_neg (not_not.2 l), e, firstOff_none fun j => by rw [commitBytes, List.length_append, List.length_ofFn, wrapsBytes_length],
        committedDesk_eq] at k
      exact k
    exact ⟨z, ez, k.1 ▸ hs, k.2.2.2⟩
  have own_group {s d'} (h : desk r s d.record d') := K.tests.2.2.2 r hr s _ d' g h hg
  obtain ⟨⟨y₀, s₀⟩, e₀, res, s', ei, k₀⟩ := spec_imp_exists (K.reveal r hr s _ _ g ⟨hs, .inl ⟨hg, own_group hs⟩⟩ ctx msg)
  have k := at_ok (D.reveal r hr _ _ _ g hs hg ctx msg) ei
  by_cases long : 256 ≤ ctx.length
  · rw [if_pos (.inr long)] at k
    obtain ⟨⟨_, rfl, -⟩, -⟩ := k
    cases k₀
    have no (i) : run (κ := φ) O (reveal (a i) (m i).1 (bytes ctx.val) (bytes msg.val) (fun j => (m j).1.cm) (∑ j, (m j).2)) = none := by
      unfold reveal; rw [if_neg fun c => absurd c.1 (by rw [bytes_length]; exact not_lt.2 long)]; rfl
    refine ⟨none, then_none (by rw [steps, OptionT.run_mk, e₀, bind_tc_ok]), ?_⟩
    simp only [a] at no
    simp only [no, Option.bind_eq_bind, Option.bind_none, each_none (h1.trans h2)]
    exact .none
  rw [if_neg (fun c => c.elim (· rfl) long)] at k
  obtain ⟨⟨inner, rfl, hq⟩, hs⟩ := k
  obtain ⟨request, sid, k₀, hq', hid⟩ := k₀
  cases k₀
  refine Sure.bind (P := (· = _)) ⟨_, by rw [steps, OptionT.run_mk, e₀, bind_tc_ok], rfl⟩ ?_
  rintro _ rfl
  dsimp only at hq hs hid ⊢
  obtain ⟨qb, qh⟩ := body_of (q := request.deref) (by rw [deref_val, hq', hq]) (short_length _)
  clear hq hq'
  generalize hmu : muOf φ O d.record (bytes ctx.val) (bytes msg.val) = mu at hs hid ⊢
  generalize hcm : (fun j => (m j).1.cm) = cms at qb hs hid ⊢
  generalize hsum : ∑ j, (m j).2 = sum at qb hs hid ⊢
  let e : Session r := ⟨mu, run (κ := φ) O (H (.session (gidOf φ O d.record) mu cms sum) : AllLive.Code r φ.kem Dig), cms, sum⟩
  have he (i) : run (κ := φ) O (reveal (a i) (m i).1 (bytes ctx.val) (bytes msg.val) cms sum) = some e := by
    unfold reveal
    rw [if_pos ⟨by rw [bytes_length]; exact not_le.1 long, by rw [← hcm]⟩]
    subst hmu; rfl
  obtain ⟨ql, qq⟩ := revealOf_revealBytes cms sum
  refine (sure_parties (P := fun i y => ((R r).revealed y.1 (a i) ((m i).1, e) ∧ dig y.1.session = dig sid) ∧
    bytes y.2.val = replyHead (dig sid) (i.val + 1) 1 [] ++ bs (m i).1.sd) fun i =>
    sure_passes (L.reveal r hr _ _ _ (hx i) (.inl ⟨_, _, (hc i).1.1⟩) request.deref ctx msg) fun y k => ?_).bind fun v hv => ?_
  · rw [if_neg (not_lt.2 (by have := qh.length_le; rwa [short_length _, bytes_length] at this))] at k
    obtain ⟨w, ⟨k1, k2, k3⟩, k⟩ := k.gives (Q := fun y => (R r).revealed y.1 (a i) ((m i).1, e) ∧ dig y.1.session = dig sid ∧
      bytes y.2.val = bs (m i).1.sd) (M.reveal r hr _ _ _ _ _ (hx i) (hc i).1.1 _ ctx msg) fun y k => by
      rw [if_neg (own _), if_neg (not_not.2 (by rw [Slice.length, ← bytes_length, qb, ql]))] at k
      simp only [qb, qq, he] at k
      rw [if_neg (not_not.2 (by rw [← hcm])), if_neg long] at k
      obtain ⟨_, ⟨⟩, y, rfl, k1, k2, k3⟩ := k
      exact ⟨y, rfl, k1, k2.trans hid.symm, k3⟩
    rw [k2, if_neg (not_not.2 qh), k3] at k
    obtain ⟨z, ez, k4, k5⟩ := k
    exact ⟨z, ez, k4 ▸ ⟨k1, k2⟩, k5⟩
  generalize hsd : (fun j => (m j).1.sd) = sds
  have true_seeds : firstFalseSeed φ O (gidOf φ O d.record) sds cms = none :=
    List.find?_eq_none.2 fun j _ k => of_decide_eq_true k (by rw [← hsd, ← hcm]; exact (commit_some (hc j).2).1)
  refine (sure_gathered hN _ (b := fun i => replyHead (dig sid) (i.val + 1) 1 [] ++ bs (sds i)) fun i => by
    rw [← hsd]; exact (hv i).2).bind fun seeds₀ ⟨l₀, e₀⟩ => ?_
  refine (sure_turn (desk r · d.record) (K.revealed r hr ⟨s', sid, 1#u8, s.list⟩ _ _ g ⟨hs, .inl ⟨hg, own_group hs⟩⟩ seeds₀) ⟨own_group hs, rfl, l₀⟩ l₀
    (by rw [sl]; exact e₀) (fun w => D.revealed r hr s' _ _ g hs hg w) (fun seeds' l e' y k => by
    rw [if_neg (fun c => c.elim (· rfl) (· l)), e', firstOff_none fun _ => List.length_ofFn] at k
    simp only [getD_ofFn, show ∀ j, part (bs (sds j)) 0 48 = sds j from fun j => by rw [← List.append_nil (bs _), part_bs],
      true_seeds] at k
    exact k) fun y w s' h => ⟨_, congrArg Prod.fst h.choose_spec.1⟩).bind ?_
  rintro ⟨request, s₂⟩ ⟨inner, s', hq, hs, _, ⟨⟩, hq'⟩
  dsimp only at hq hs hq' ⊢
  obtain ⟨qb, qh⟩ := body_of (q := request.deref) (by rw [deref_val, hq', hq]) (short_length _)
  simp only [a] at he
  simp only [he, Option.bind_eq_bind, Option.bind_some]
  refine (tracks_parties (P := fun i (y : link.Flagged × alloc.vec.Vec U8) f => (R r).flagged y.1.inner (a i) f ∧
    dig y.1.session = dig sid ∧ bytes y.2.val = replyHead (dig sid) (i.val + 1) 2 [] ++ bitsBytes f.bits) fun i =>
    tracks_passes (L.flag r hr _ _ _ (hx i) (.inl ⟨_, _, (hv i).1.1⟩) request.deref) fun y k => ?_).bind fun f fl hf _ => ?_
  · rw [(hv i).1.2, if_neg (not_not.2 qh)] at k
    refine k.tracks (Q := fun y f => (R r).flagged y.1 (a i) f ∧ bytes y.2.val = bitsBytes f.bits)
      (M.flag r hr _ _ _ _ _ _ (hx i) (hv i).1.1 _) (fun y k => ?_) fun y c _ q ⟨z, e, k1, k2⟩ =>
        ⟨z, e, by rw [k1]; exact q.1, by rw [k1]; exact (hv i).1.2, q.2 ▸ k2⟩
    rw [if_neg (own _), if_neg (not_not.2 (by rw [Slice.length, ← bytes_length, qb, seedsBytes, each_length])),
      qb, seedsOf_seedsBytes, show firstFalseSeed φ O (a i).g.gid sds e.cms = none from true_seeds] at k
    dsimp only at k
    split at k <;> rename_i c <;> rw [c]
    exacts [⟨_, k⟩, k]
  let w : Drawn r := ⟨d.record, mu, d.x, fun i => (m i).1.y, fun i => (fl i).bits⟩
  have opens (k) : sum k - ∑ j, run (κ := φ) O (H (.commitPad (gidOf φ O d.record) j (sds j) k) : AllLive.Code r φ.kem _) =
      ∑ i, r.cell (image (O.mat d.record.rho) ((m i).1.y k)) := by
    rw [← hsum, ← hsd, Finset.sum_apply, sum_congr rfl fun i _ => (commit_some (hc i).2).2 k, sum_add_distrib]
    exact add_sub_cancel_right ..
  have picks (k) : steerAt O.fips r (O.mat d.record.rho) (tOf d.record) mu (r.opened (sum k - ∑ j, run (κ := φ) O
      (H (.commitPad (gidOf φ O d.record) j (sds j) k) : AllLive.Code r φ.kem _))) = w.pick O k := by rw [opens]; rfl
  obtain ⟨y, ey, rfl⟩ := last_round M D L K hr w (s := ⟨s', sid, 2#u8, s.list⟩) (a := a) (fl := fl) hg hx hs rfl sl
    (fun i => (hf i).1) picks (fun _ => rfl) (dealt_keyed hd).2 (fun _ => rfl) (fun i => by
      have := (hf i).2
      rw [run_flag (a i) _ e sds true_seeds (P := w.pick O) (funext fun k => (picks k).symm) rfl] at this
      obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 this
      rw [← h]; simp only [w, ← h]; rfl) (bytes record.val)
  exact ⟨_, ey, .some (by rw [hrec])⟩
end

theorem same_of (h : Wraps) : Same := by
  intro φ O _ hX r hr seeds coins fresh ask ctx msg kem
  obtain ⟨R, desk, ⟨M, D, -⟩, L, K⟩ := h φ O hX
  obtain ⟨y, e, k⟩ := tracks M D L K hr seeds coins fresh ask ctx msg kem
  obtain ⟨y', e', k'⟩ := Tie.tracks M D hr seeds coins fresh ctx msg kem
  rw [e, e']
  generalize plainRun .. = o at k k'
  cases k <;> cases k'
  exacts [congrArg (ok <| some ·) (by simp only [*]), rfl]
end AllLive.Tie.Linked
