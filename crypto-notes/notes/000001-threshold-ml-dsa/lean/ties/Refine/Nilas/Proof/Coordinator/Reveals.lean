import Refine.Nilas.Proof.Coordinator.Shared
/-! # The coordinator's request of Reveal -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

@[step] theorem reveal_loop_spec (bits : U32) (bodies : alloc.vec.Vec WordsK) (r : alloc.vec.Vec U16) (n : Usize)
    (sum : WordsK) (h2 : bits.val ≤ 23) (hb : n.val ≤ bodies.val.length) (hr : n.val ≤ r.val.length)
    (hw : ∀ j < n.val, Within (2 ^ bits.val) 6 (bodies.val[j]!).val) (hr' : ∀ j < n.val, (r.val[j]!).val < 512)
    (hs : Within (2 ^ bits.val) 6 sum.val) :
    coordinator.Key.reveal_loop ⟨0#usize, n⟩ bits bodies r sum ⦃ o => Within (2 ^ bits.val) 6 o.val ∧
      modB bits.val 6 o.val = modB bits.val 6 sum.val +
        ∑ j ∈ Finset.range n.val, rot ((r.val[j]!).val : ZMod 512) (modB bits.val 6 (bodies.val[j]!).val) ⦄ := by
  unfold coordinator.Key.reveal_loop
  refine index_loop _ (fun k (o : WordsK) => Within (2 ^ bits.val) 6 o.val ∧
    modB bits.val 6 o.val = modB bits.val 6 sum.val +
      ∑ j ∈ Finset.range k, rot ((r.val[j]!).val : ZMod 512) (modB bits.val 6 (bodies.val[j]!).val)) _ _ _ _
    (by simp) ⟨hs, by simp⟩ ?_ ?_
  · rintro k it it' o hk e ⟨I1, I2⟩
    dsimp only
    unfold coordinator.Key.reveal_loop.body
    simp only [e, bind_tc_ok]
    apply spec_bind (vec_at bodies k (by omega))
    rintro a rfl
    apply spec_bind (vec_at r k (by omega))
    rintro g rfl
    apply spec_bind (add_rotated_bits_spec o _ _ _ h2 (hw k hk) (hr' k hk))
    rintro o' ⟨h1, h2⟩
    exact (spec_ok _).2 ⟨_, rfl, h1, by rw [h2, I2, Finset.sum_range_succ, add_assoc]⟩
  · intro it it' b e hI
    dsimp only
    unfold coordinator.Key.reveal_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem coordinatorReveals (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) :
    CoordinatorReveals O set P L := by
  intro X grp x k cms salt ctx M hX hG hk hm
  have big := usize_big
  have hsmall := hG.small
  have same := hk.same hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hb, -, ⟨b1, b2, -⟩, -⟩ := hG
  obtain ⟨kT, -, -, kS, -, -, kid, -, -, -, kpk, -⟩ := hk
  have hK : suite.K.val = 6 := by simp [suite.K]
  obtain ⟨T, cap, B, b, R, share, nonce⟩ := P
  dsimp only at hb hsmall kT
  subst hb
  have hS : x.signers.val.length = T := by rw [← nats_length, kS, kT]
  unfold coordinator.Key.reveal
  rw [same, bind_tc_ok, if_neg Bool.false_ne_true]
  dsimp only
  apply spec_bind (packed_len_spec suite.K grp.row.w_bits b1 (by rw [hK]; omega))
  intro i1 h1
  rw [hK] at h1
  step as ⟨i2, h2⟩
  have e2 : 64 + 192 * grp.row.w_bits.val = i2.val := by omega
  rw [e2, ← kS]
  apply after_lengths
  · intro e g he hg
    rw [deref_val] at he
    simp only [residual_eq, spec_ok, he]
    exact ⟨_, rfl, hg⟩
  intro he hl hlen
  rw [deref_val] at he hl
  simp only [he]
  apply spec_bind (key_hash_spec hX _)
  intro tr htr
  rw [deref_val, kpk] at htr
  apply spec_bind (message_hash_spec hX tr ctx M (by omega))
  intro mu hmu
  have c0 : ¬ ((replies cms).map (commitmentOf grp.row.w_bits.val)).length ≠ k.S.length := by simp [hl, hS, kT]
  by_cases c : ctx.val.length ≤ 255
  swap
  · rw [if_neg c] at hmu
    subst hmu
    simp only [own_eq, bind_tc_ok, spec_ok]
    rw [Nilas.KeyState.reveal, if_neg c0, if_pos (by simpa using c)]
    exact refuses_own rfl
  rw [if_pos c] at hmu
  obtain ⟨mu, rfl, hmu'⟩ := Option.map_eq_some_iff.1 hmu
  replace hmu := hmu'
  clear hmu'
  rw [bytes64 tr, htr] at hmu
  have hxs : ∀ y ∈ replies cms, 64 ≤ y.length := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [bytes_length, hlen x hx]; omega
  dsimp only
  apply spec_bind (joined_spec cms 64#usize (fun x hx => by rw [hlen x hx]; simp; omega) (by simp; omega))
  rintro ds ⟨ld, hd⟩
  obtain ⟨hd1, hd2⟩ := digestsAre_joined hxs (by simpa using ld) hd
  replace ld : ds.val.length = 64 * T := by rw [ld, hl, hS]; rfl
  apply spec_bind (padded_spec cms grp.row.w_bits b1 b2 (fun x hx => by rw [hlen x hx]; omega))
  rintro bodies ⟨lb, hbod⟩
  simp only [lift, bind_tc_ok]
  apply spec_bind (spins_spec hX _ x.kid mu salt _ (by simp only [deref_val]; omega))
  rintro r ⟨lr, hr⟩
  rw [deref_val, ld, Nat.mul_div_cancel_left _ (by norm_num)] at lr hr
  rw [to_slice_val, spin_label, bytes64 x.kid, kid, bytes64 mu, hmu, bytes32 salt, hd1,
    ans_spin O set grp.row.w_bits.val] at hr
  have ln : (alloc.vec.Vec.len bodies).val = T := by rw [vec_len_val, lb, hl, hS]
  apply spec_bind (reveal_loop_spec grp.row.w_bits bodies r _ _ b2 (by omega) (by omega) (fun j hj => (hbod j (by omega)).1)
    (fun j hj => (hr j (by omega)).1) (zero_within _ (by positivity)))
  rintro sum ⟨ws, hsum⟩
  have ls : salt.val.length = 32 := salt.property
  apply spec_bind (to_vec_spec _)
  intro v0 hv0
  rw [to_slice_val] at hv0
  apply spec_bind (extend_spec v0 _ (by simp only [deref_val, hv0]; omega))
  intro v1 hv1
  rw [hv0, deref_val] at hv1
  have lv1 := congrArg List.length hv1
  rw [List.length_append] at lv1
  apply spec_bind (put_polys_spec v1 _ suite.K grp.row.w_bits (by simp [hK]) b1 b2
    (by rw [hK, to_slice_val]; exact ws) (by rw [hK]; omega))
  intro v2 hv2
  rw [hK, to_slice_val, packed_pad ws] at hv2
  have lv2 : v2.val.length = v1.val.length + 192 * grp.row.w_bits.val := by
    have := congrArg List.length hv2
    rw [List.length_append, bytes_length, bytes_length, padBytes, bitPack, List.length_ofFn] at this
    omega
  step as ⟨v3, hv3⟩
  have lv3 := congrArg List.length hv3
  rw [List.length_append, List.length_singleton] at lv3
  apply spec_bind (extend_spec v3 ctx (by omega))
  intro v4 hv4
  have lv4 := congrArg List.length hv4
  rw [List.length_append] at lv4
  apply spec_bind (extend_spec v4 M (by omega))
  intro req hreq
  simp only [spec_ok]
  have body (j : ℕ) (hj : j < T) : modB grp.row.w_bits.val 6 (bodies.val[j]!).val =
      (((replies cms).map (commitmentOf grp.row.w_bits.val)).map (·.2))[j]! := by
    have hj' : j < (replies cms).length := by simp; omega
    rw [map_bang _ _ (by simpa using hj'), map_bang _ _ hj']
    funext i
    rw [modB, (hbod j (by omega)).2 i i.isLt]
    rfl
  have eds : ((replies cms).map (commitmentOf grp.row.w_bits.val)).map (·.1) = (replies cms).map (fix 64) := by
    rw [List.map_map]; rfl
  have esum : modB grp.row.w_bits.val 6 sum.val = Nilas.turned (ans O set grp.row.w_bits.val (.spin k.kid
      (take 64 (O.h (take 64 (O.h (PK.of (aOf O) k.t).encode) ++ Nilas.formatted (bytes ctx.val) (bytes M.val))))
      (Rust.fixed 32 salt.val) ((replies cms).map (fix 64))))
      (((replies cms).map (commitmentOf grp.row.w_bits.val)).map (·.2)) := by
    rw [hsum, zero_modB, zero_add, turned_eq, List.length_map, List.length_map, replies_length, hl, hS, ln]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [(hr j hj').2, body j hj', getD_bang _ (by simp; omega)]
  rw [Nilas.KeyState.reveal, if_neg c0, if_neg (by simpa using c)]
  simp only [hashOf_ans]
  rw [eds]
  refine ⟨_, _, rfl, ⟨by simp [hl, hS], by simp [hl, hS], hmu, hd2, by simp [lb], fun j hj => ?_, by simp [lr, hl, hS],
    fun j hj => hr j (by simpa [hl, hS] using hj), ws, esum⟩, rfl, ?_⟩
  · have hj' : j < T := by simpa [hl, hS] using hj
    exact ⟨(hbod j (by omega)).1, body j hj'⟩
  · rw [hreq, hv4, hv3, bytes_append, bytes_append, bytes_append, hv2, hv1, bytes_append, hd1, bytes32 salt, byte_cast,
      esum]
    rfl

end Refine.Nilas
