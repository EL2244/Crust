import Refine.Nilas.Proof.Coordinator.Shared
import Refine.Mldsa.Proof.Verify
/-! # The coordinator's key and its request of Finish -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

theorem finish_loop_spec {X : nilas.Ext} {O : Oracles} (hX : Runs X O) (set b : ℕ) (S ds : alloc.vec.Vec U8)
    (bodies : alloc.vec.Vec WordsK) (grp : list.Group) (ops : Slice (alloc.vec.Vec U8)) (g : alloc.vec.Vec U16)
    (key : WordsK) (n : Usize) (lS : S.val.length = n.val) (ld : ds.val.length = 64 * n.val) (lg : g.val.length = n.val)
    (lo : ops.val.length = n.val) (lb : bodies.val.length = n.val) (ho : ∀ x ∈ ops.val, x.val.length = 48)
    (hg : ∀ j < n.val, (g.val[j]!).val < 512) (hb : ∀ j < n.val, Within q 6 (bodies.val[j]!).val)
    (wk : Within q 6 key.val) (y : ℕ → Dig × Vec 6 Fq)
    (hy : ∀ j, y j = ans O set b (.share (Rust.fixed 64 grp.list.hash.val) (nats S.val)[j]! (fix 48 (replies ops)[j]!))) :
    @coordinator.Opening.finish_loop X ⟨0#usize, n⟩ S ds bodies grp ops g (alloc.vec.Vec.new _) key none ⦃ r =>
      r.1 = grp ∧ r.2.1.val.length = n.val ∧ (∀ j < n.val, Within q 6 (r.2.1.val[j]!).val ∧ modQ 6 (r.2.1.val[j]!).val =
        rot ((g.val[j]!).val : ZMod 512) (modQ 6 (bodies.val[j]!).val - (y j).2)) ∧
      Within q 6 r.2.2.1.val ∧ modQ 6 r.2.2.1.val = modQ 6 key.val + ∑ j ∈ Finset.range n.val,
        rot ((g.val[j]!).val : ZMod 512) (modQ 6 (bodies.val[j]!).val - (y j).2) ∧
      r.2.2.2.map (·.val) = firstAt (nats S.val) (fun j => fix 64 ((bytes ds.val).drop (64 * j)) = (y j).1) n.val ⦄ := by
  have big := usize_big
  have hdl := ds.property
  unfold coordinator.Opening.finish_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec WordsK × WordsK × Option U8) =>
      r.1.val.length = k ∧ (∀ j < k, Within q 6 (r.1.val[j]!).val ∧ modQ 6 (r.1.val[j]!).val =
        rot ((g.val[j]!).val : ZMod 512) (modQ 6 (bodies.val[j]!).val - (y j).2)) ∧
      Within q 6 r.2.1.val ∧ modQ 6 r.2.1.val = modQ 6 key.val + ∑ j ∈ Finset.range k,
        rot ((g.val[j]!).val : ZMod 512) (modQ 6 (bodies.val[j]!).val - (y j).2) ∧
      r.2.2.map (·.val) = firstAt (nats S.val) (fun j => fix 64 ((bytes ds.val).drop (64 * j)) = (y j).1) k) _ _ _ _
    (by simp) ⟨by simp, by simp, wk, by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨shares, s, bad⟩ hk e ⟨I1, I2, I3, I4, I5⟩
    dsimp only at I1 I2 I3 I4 I5 ⊢
    unfold coordinator.Opening.finish_loop.body
    simp only [e, bind_tc_ok, lift]
    apply spec_bind (vec_at S k (by omega))
    intro p hp
    replace hp : p.val = (nats S.val)[k.val]! := by rw [nats_at _ (by omega), hp, getElem!_pos S.val _ (by omega)]
    step as ⟨op, hop⟩
    have lop : op.val.length = 48 := ho op (hop ▸ List.getElem_mem _)
    apply spec_bind (pad_mod_q_spec hX _ grp.list.hash p _ (by simp only [deref_val]; omega))
    rintro ⟨dg, pad⟩ ⟨p1, p2, p3⟩
    have ey : y k.val = (Rust.fixed 64 dg.val, modQ 6 pad.val) := by
      rw [hy, p1, p3, to_slice_val, share_label, deref_val, bytes64 grp.list.hash, hp, replies_get _ (by omega), ← hop,
        ← ofFn_fix 48 (bytes op.val) (by simpa using lop), fix_ofFn]
      rfl
    clear p1 p3
    dsimp only at p2 ⊢
    step as ⟨a, ha⟩
    apply spec_bind (digest_at_spec _ a dg (by simp only [deref_val]; omega))
    intro c hc
    apply spec_bind (vec_at S k (by omega))
    intro p' hp'
    replace hp' : p'.val = (nats S.val)[k.val]! := by rw [nats_at _ (by omega), hp', getElem!_pos S.val _ (by omega)]
    apply spec_bind (first_spec c p' I5 (by rw [hc, deref_val, ha, ey]) hp')
    intro bad' hbad
    apply spec_bind (vec_at bodies k (by omega))
    rintro a1 rfl
    apply spec_bind (vec_at g k (by omega))
    rintro i3 rfl
    apply spec_bind (add_rotated_spec _ _ _ (zero_within q (by decide)) (hb k hk) (hg k hk))
    rintro s1 ⟨w1, e1⟩
    apply spec_bind (vec_at g k (by omega))
    rintro i4 rfl
    apply spec_bind (negated_spec _ (hg k hk))
    intro i5 h5
    apply spec_bind (add_rotated_spec s1 pad i5 w1 p2 (by omega))
    rintro s2 ⟨w2, e2⟩
    have e2' : modQ 6 s2.val = rot ((g.val[k.val]!).val : ZMod 512) (modQ 6 (bodies.val[k.val]!).val - (y k.val).2) := by
      rw [e2, e1, zero_modQ, zero_add, h5, rot_negated _ (hg k hk), rot_minus, ey, sub_eq_add_neg]
    apply spec_bind (add_rotated_spec s s2 0#u16 I3 w2 (by simp))
    rintro s3 ⟨w3, e3⟩
    step as ⟨o, ho'⟩
    refine ⟨_, rfl, by simp [ho', I1], fun j hj => ?_, w3, ?_, hbad⟩
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [ho', List.getElem!_append_left _ _ _ (by omega)]
        exact I2 j c
      · have : o.val[k.val]! = s2 := by simp [ho', ← I1]
        rw [this]
        exact ⟨w2, e2'⟩
    · dsimp only
      rw [e3, I4, e2', show (0#u16).val = 0 from rfl, Nat.cast_zero, rot_nought, Finset.sum_range_succ, add_assoc]
  · rintro it it' ⟨shares, s, bad⟩ e hI
    dsimp only
    unfold coordinator.Opening.finish_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hI⟩

theorem coordinatorFinishes (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) :
    CoordinatorFinishes O set P L := by
  intro X grp x o ops hX hA hG ho
  have big := usize_big
  have hsmall := hG.small
  have same := ho.same hG
  obtain ⟨-, -, -, -, -, -, -, -, hh, -, -, -, -, -, -, hrho, -⟩ := hG
  obtain ⟨oT, oR, od, ob, oS, oτ, on, kid, ods, lb, hbod, home⟩ := ho
  have hS : x.signers.val.length = P.T := by rw [← nats_length, oS, oT]
  have hP : suite.PK_LEN.val = 1952 := by simp [suite.PK_LEN]
  have hset : suite.SET = .MlDsa65 := by simp [suite.SET]
  unfold coordinator.Opening.finish
  rw [same, bind_tc_ok, if_neg Bool.false_ne_true]
  dsimp only
  rw [← oS]
  apply after_lengths
  · intro e g he hg
    rw [deref_val] at he
    replace he : lengthsOf (nats x.signers.val) (replies ops) 48 = .error g := he
    simp only [residual_eq, spec_ok, he]
    exact ⟨_, rfl, hg⟩
  intro he hl hlen
  rw [deref_val] at he hl
  replace he : lengthsOf (nats x.signers.val) (replies ops) 48 = .ok () := he
  replace hlen : ∀ z ∈ ops.val, z.val.length = 48 := hlen
  simp only [he, lift, bind_tc_ok]
  have ln : x.signers.deref.len.val = P.T := by simp [hS]
  apply spec_bind (turns_spec hX _ x.kid _ (by omega))
  rintro r ⟨lr, hr⟩
  rw [to_slice_val, turn_label, bytes64 x.kid, kid, ans_turn O set P.b, ln] at hr
  apply spec_bind (finish_loop_spec hX set P.b x.signers x.digests x.bodies grp ops r _ _ (by omega)
    (by rw [ods.1, od, oT, ln]) lr (by omega) (by omega) hlen (fun j hj => (hr j (by omega)).1)
    (fun j hj => (hbod j (by omega)).1) (zero_within q (by decide)) _ fun _ => rfl)
  rintro ⟨grp', shares, key, bad⟩ ⟨rfl, l1, h1, w2, h2, h3⟩
  rw [ln, hh, oS] at h1 h2 h3
  rw [ln] at l1
  dsimp only at l1 h1 w2 h2 h3 ⊢
  apply spec_bind (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 suite.PK_LEN rfl)
  rintro v ⟨-, lv⟩
  have lx : (replies ops).length = o.S.length := by simp [hl, hS, oT]
  have got (j : ℕ) (hj : j < P.T) := zip_at o.S (replies ops) (fix 48)
    (fun z => (ans O set P.b (.share (ans O set P.b (.list L)) z.1 z.2) : Dig × Vec 6 Fq)) lx (oT ▸ hj)
  rw [Nilas.Opening.finish, if_neg (by simp [lx])]
  dsimp only
  rw [firstBad_eq _ _ _ (by simp [lx]), oT, firstAt_congr o.S (k := P.T) fun j hj => by
    rw [got j hj, ← ods.at (by omega)], ← h3]
  rcases bad with _ | p
  swap
  · simp only [unless_some, branch_err, bind_tc_ok, residual_eq, spec_ok, Option.map_some]
    exact refuses_blame rfl rfl
  simp only [unless_none, branch_ok, bind_tc_ok, Option.map_none, Array.to_slice_mut, alloc.vec.Vec.deref_mut]
  generalize hz : (o.S.zip ((replies ops).map (fix 48))).map _ = zs at got ⊢
  have lz : zs.length = P.T := by rw [← hz]; simp [lx, oT]
  generalize hm : ((o.bodies.zip zs).zipIdx).map _ = ms
  have lm : ms.length = P.T := by rw [← hm]; simp [lz, ob, oT]
  have share (j : ℕ) (hj : j < P.T) : ms[j]! = rot ((r.val[j]!).val : ZMod 512) (modQ 6 (x.bodies.val[j]!).val -
      (ans O set P.b (.share (ans O set P.b (.list L)) o.S[j]! (fix 48 (replies ops)[j]!)) : Dig × Vec 6 Fq).2) := by
    rw [← got j hj, (hr j hj).2, (hbod j (by omega)).2, ← hm]
    simp [List.getElem?_eq_getElem (show j < zs.length by omega), List.getElem?_eq_getElem (show j < o.bodies.length by omega),
      List.getElem?_eq_getElem (show j < (o.bodies.zip zs).length by simp; omega)]
  have ekey : modQ 6 key.val = ms.sum := by
    rw [h2, zero_modQ, zero_add, sum_getD, lm]
    exact Finset.sum_congr rfl fun j hj => by
      rw [getD_bang _ (by rw [lm]; exact Finset.mem_range.1 hj), share j (Finset.mem_range.1 hj)]
  apply spec_bind (split_key_spec grp'.basis.rho (aOf O).2 key.to_slice v.slice (by simp) (by simpa using w2)
    (by rw [← hP]; exact lv))
  rintro ⟨t0, pk⟩ ⟨hpk, lpk⟩
  rw [hrho, to_slice_val, ekey] at hpk
  dsimp only at hpk lpk ⊢
  apply spec_bind (Refine.Mldsa.public_expand_spec suite.SET _)
  rintro ex ⟨hex, hex'⟩
  simp only [deref_val, vec_mk_val] at hex hex'
  have some_ : ex.isSome := hex.2 ⟨by rw [lpk, hset]; decide, by
    have : (Fips204.pkDecode (Refine.Mldsa.par suite.SET) (bytes pk.val)).1 = List.ofFn (aOf O).1 := by
      rw [hpk, Fips204.pkDecode, Fips204.part, PK.encode_form, List.drop_zero, List.take_left' (by simp)]
      rfl
    rw [this, hset]
    exact hA⟩
  obtain ⟨ex, rfl⟩ := Option.isSome_iff_exists.1 some_
  dsimp only
  apply spec_bind empty_spec
  intro l hl0
  apply spec_bind (joined_openings ops (by omega) hlen)
  intro req hreq
  refine (spec_ok _).2 ⟨_, _, rfl, ⟨oT, oR, by rw [lm, oT], oS, oτ, on, kid, by rw [l1, lm], fun j hj => ?_, rfl, hpk,
    (hex' ex rfl).2, hl0, fun _ => Nat.zero_le _, home⟩, hreq⟩
  have hj' : j < P.T := lm ▸ hj
  exact ⟨(h1 j hj').1, by rw [(h1 j hj').2, share j hj']⟩

end Refine.Nilas
