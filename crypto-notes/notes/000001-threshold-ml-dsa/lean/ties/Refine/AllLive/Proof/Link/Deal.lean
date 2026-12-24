import Refine.AllLive.Proof.Link.Party
/-! # link.rs: the tag on the record, at Deal and at Load -/
noncomputable section
namespace AllLive.Tie.Link
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer rows H deal encapsulate)
variable [X : all_live.Ext] {φ : Fns} {O : Oracles} (hX : Computes φ O)
include hX

theorem tags_spec {r : Row} (hr : r ∈ rows) (c gid : Array U8 64#usize) (ps : alloc.vec.Vec (alloc.vec.Vec U8)) (P : r.Party → Bytes)
    (h : owned ps.val = (List.finRange r.N).map P) (short : ∀ i, (P i).length ≤ 2 ^ 30) :
    link.deal_body_loop ⟨0#usize, ps.len⟩ ps c gid ⦃ z => owned z.val = (List.finRange r.N).map fun i =>
      P i ++ recordTag (dealtKey O (dig c) (.key i i)) (i.val + 1) (dig gid) ⦄ := by
  have big := usize_big
  have n25 := (tame hr).sizes
  have len : ps.val.length = r.N := by simpa [owned] using congrArg List.length h
  let T (i : r.Party) := recordTag (dealtKey O (dig c) (.key i i)) (i.val + 1) (dig gid)
  unfold link.deal_body_loop
  refine index_loop _ (fun n (z : alloc.vec.Vec (alloc.vec.Vec U8) × Array U8 64#usize) => z.2 = c ∧
    owned z.1.val = (List.finRange r.N).map fun i => if i.val < n then P i ++ T i else P i) _ _ _ _ (by simp) ⟨rfl, by simpa using h⟩ ?_ ?_
  · rintro j it it' ⟨z, c'⟩ hj e ⟨ec, q⟩
    obtain rfl : c = c' := ec.symm
    have hj : j.val < r.N := by simpa [len] using hj
    have lz : z.val.length = r.N := by simpa [owned] using congrArg List.length q
    have old : bytes (z.val[j.val]'(by omega)).val = P ⟨j.val, hj⟩ := by
      have := congrArg (·[j.val]?) q
      simpa [owned, List.getElem?_eq_getElem (lz ▸ hj), hj] using this
    unfold link.deal_body_loop.body
    simp only [e, bind_tc_ok, lift, ct.open]
    have : (UScalar.cast .U16 j).val = j.val := by scalar_tac
    step as ⟨i, ei⟩
    refine spec_bind (hX.deal _ _ i i _ (by decide)) fun w hw => spec_bind (tag_spec _ i gid (k := dealtKey O (dig c) (.key ⟨j.val, hj⟩ ⟨j.val, hj⟩)) ?_) fun a ha => ?_
    · rw [deref_val, hw, dealtKey, bs_dig, show i.val = j.val + 1 by omega]
      simp only [useInput, num, List.append_assoc]; rfl
    rw [show i.val = j.val + 1 by omega] at ha
    step as ⟨v, back, ev, eb⟩
    have lv : v.val.length ≤ 2 ^ 30 := by rw [← bytes_length, ev, old]; exact short _
    refine spec_bind (extend_spec v _ (by simp; omega)) fun u eu => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    refine List.ext_getElem (by simp [eb, owned, lz]) fun m h1 h2 => ?_
    have hm : m < r.N := by simpa using h2
    have was : bytes (z.val[m]'(by omega)).val = if m < j.val then P ⟨m, hm⟩ ++ T ⟨m, hm⟩ else P ⟨m, hm⟩ := by
      have := congrArg (·[m]?) q
      simpa [owned, List.getElem?_eq_getElem (lz ▸ hm), hm] using this
    simp only [eb, owned, alloc.vec.Vec.set_val_eq, List.getElem_map, List.getElem_set, List.getElem_finRange, Fin.cast_mk]
    split
    · subst m; rw [if_pos (Nat.lt_succ_self _), eu, bytes_append, ev, old, to_slice_val, ha]
    · rw [was]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨z, _⟩ e ⟨rfl, q⟩
    unfold link.deal_body_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, q.trans (List.map_congr_left fun i _ => if_pos ?_)⟩
    simpa [len] using i.isLt
theorem deal_heads {r : Row} (hr : r ∈ rows) {x} (hx : IsRow x r) (keys : Slice (alloc.vec.Vec U8)) (s) : link.deal x keys s ⦃ out =>
    After (dealer.deal x keys s) out fun y =>
      let ek : r.Party → Rime.B 1568 := fun i => fix 1568 ((owned keys.val).getD i.val []); let c := seedFor O r (dig s) ek
      ∃ d ∈ run (κ := φ) O (deal (dealt φ r c) (encapsulate (dealt φ r c) ek) ek), Gives out fun z => z.1 = y.1 ∧
        owned z.2.val = (List.finRange r.N).map fun i => parcelBytes (d.parcels i) ++ recordTag (d.keys i i) (i.val + 1) (gidOf φ O d.record) ⦄ := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (deal_claim hX r hr x hx keys s)
  have n25 := (tame hr).sizes
  unfold link.deal link.deal_body
  rw [e]
  rcases res with ⟨rec, ps⟩ | w <;> simp only [try_ok, try_err, passed_on, bind_tc_ok]
  swap
  · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  split_ifs at h with c
  · exact (not_refused h).elim
  split at h
  · exact (not_refused h).elim
  rename_i good
  dsimp only at h
  split at h
  · exact (not_refused h).elim
  rename_i d hd
  obtain ⟨h1, h2⟩ := given h
  refine spec_bind (name_spec hx) fun a ha => spec_bind (hX.dealing s a keys) fun nm hn => ?_
  refine spec_bind (hX.group _ (by rw [Slice.length, deref_val, ← bytes_length, h1, recordBytes_length]; omega)) fun gid hg => ?_
  refine spec_bind (tags_spec hX hr nm gid ps _ h2 fun i => by rw [parcelBytes_length]; omega) fun z hz =>
    (spec_ok _).2 ⟨_, rfl, d, hd, _, rfl, rfl, hz.trans (List.map_congr_left fun i _ => ?_)⟩
  have all : (owned keys.val).flatten = each fun i : r.Party => (fix 1568 ((owned keys.val).getD i.val []) : Rime.B 1568) := by
    have n : (owned keys.val).length = r.N := by simpa [owned] using c
    obtain ⟨len, -⟩ := fit_of_firstBad (r := r) n good
    rw [each, List.flatMap_def]
    refine congrArg _ (List.ext_getElem (by rw [List.length_map, List.length_finRange, n]) fun i h1 h2 => ?_)
    rw [List.getElem_map]
    refine Eq.trans ?_ (ofFn_fix _ _ (len _)).symm
    rw [List.getElem_finRange, List.getD_eq_getElem?_getD]
    exact (congrArg (·.getD []) (List.getElem?_eq_getElem h1)).symm
  rw [dig_first hg, dig_first hn, deref_val, h1, ha, all, ← bs_dig]
  rw [run_deal] at hd
  split_ifs at hd
  cases hd
  simp only [min_self, max_self]; rfl
theorem load_heads (s i b p) : link.Signer.load s i b p ⦃ out => After (party.Signer.load s i b (untagged p)) out fun x =>
    ∀ r ∈ rows, ∀ a, (links φ O r).signer x a →
      out = if bytes p.val = bytes (untagged p).val ++ recordTag (a.keys a.i) (a.i.val + 1) a.g.gid then .Ok ⟨x⟩ else .Err .Coordinator ⦄ := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (load_claim hX s i b (untagged p))
  unfold link.Signer.load link.Signer.load_body party.Signer.group
  simp only [lift, bind_tc_ok, HEAD_val]
  have en : (core.num.Usize.saturating_sub p.len 32#usize).val = p.val.length - 32 := by
    have := p.len.hBounds
    show (BitVec.ofNat _ (max 0 (p.len.val - (32#usize : Usize).val))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at this ⊢; omega)]; simp
  generalize core.num.Usize.saturating_sub p.len 32#usize = n at en
  refine spec_bind (Pₘ := (· = untagged p)) (by
    refine spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ p (by scalar_tac)) fun u eu => ?_
    exact Slice.ext _ _ (eu.1.trans (by rw [en]; exact (Slice.from_val _ _).symm))) ?_
  rintro _ rfl
  rw [e]
  rcases res with x | w <;> simp only [try_ok, try_err, passed_on, bind_tc_ok]
  swap
  · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  obtain ⟨r, hr, rec, fits, eb⟩ : ∃ r ∈ rows, ∃ rec : Record r, Fits rec.toHead ∧ bytes b.val = recordBytes r rec := by
    by_contra n
    exact not_refused (h.1 fun r hr rec f q => n ⟨r, hr, rec, f, q⟩)
  have h := h.2 r hr rec fits eb
  split_ifs at h with c1 c2
  · exact (not_refused h).elim
  · exact (not_refused h).elim
  dsimp only at h
  split at h
  · exact (not_refused h).elim
  rename_i a ha
  have hx : IsSigner φ O x a := (given h).1
  have long : 32 ≤ p.val.length := by
    have : (untagged p).val.length = parcelLen r := not_not.1 c2
    rw [untagged, Slice.from_val, List.length_take, parcelLen, Slice.length] at this; omega
  have ai : a.i.val = i.val - 1 := by
    rw [run_load] at ha
    dsimp only at ha
    split_ifs at ha
    cases ha; rfl
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (key_spec hr x hx.keys i a.i (by omega))
  have any (r') (hr' : r' ∈ rows) (a' : Signer r') (h' : IsSigner φ O x a') :
      recordTag (a'.keys a'.i) (a'.i.val + 1) a'.g.gid = recordTag (a.keys a.i) (a.i.val + 1) a.g.gid := by
    obtain ⟨k', ek', hk'⟩ := spec_imp_exists (key_spec hr' x h'.keys i a'.i (by have := h'.i; have := hx.i; omega))
    obtain rfl := Result.ok_injective (ek.symm.trans ek')
    rw [recordTag, recordTag, ← hk, ← hk', ← h'.gid, ← hx.gid, ← h'.i, ← hx.i]
  rw [ek, bind_tc_ok]
  refine spec_bind (tag_spec k i x.g.gid hk) fun t ht => ?_
  rw [show i.val = a.i.val + 1 by omega] at ht
  step as ⟨z, ez, _⟩
  refine spec_bind (same_spec _ z (by rw [ez, en]; simp; omega)) fun same hs => ?_
  have iff : same = true ↔ bytes p.val = bytes (untagged p).val ++ recordTag (a.keys a.i) (a.i.val + 1) a.g.gid := by
    rw [hs, ← hx.gid, ← ht, ← bytes_append, bytes_inj, to_slice_val, ez, en, untagged, Slice.from_val]
    conv_rhs => lhs; rw [← List.take_append_drop (p.val.length - 32) p.val]
    rw [List.append_right_inj]; exact eq_comm
  split
  · exact (spec_ok _).2 ⟨_, rfl, fun r' hr' a' h' => by rw [any r' hr' a' h', if_pos (iff.1 ‹_›)]⟩
  · exact (spec_ok _).2 ⟨_, rfl, fun r' hr' a' h' => by rw [any r' hr' a' h', if_neg (mt iff.2 ‹_›)]⟩
theorem party_heads : PartyHeads φ O (links φ O) where
  names r _ := ⟨fun _ _ h => (spec_ok _).2 h.gid, fun _ _ h => ⟨(spec_ok _).2 h.i, (spec_ok _).2 ⟨rfl, h.gid⟩⟩, fun _ _ _ h => h.session⟩
  heads := ⟨fun v => by unfold link.Revealed.head link.FLAG; exact asking_spec _ _ (by decide),
    fun f => by unfold link.Flagged.head link.RESPOND; exact asking_spec _ _ (by decide)⟩
  deal _ hr _ hx := deal_heads hX hr hx
  load := load_heads hX
  commit _ hr _ _ hx := commit_heads hX hr hx
  reveal _ hr _ _ _ hx := reveal_heads hX hr hx
  flag _ hr _ _ _ hx := flag_heads hX hr hx
  respond _ hr _ _ _ hx := respond_heads hX hr hx
end AllLive.Tie.Link
