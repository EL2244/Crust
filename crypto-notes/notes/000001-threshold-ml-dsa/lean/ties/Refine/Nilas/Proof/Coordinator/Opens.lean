import Refine.Nilas.Proof.Coordinator.Shared
/-! # The coordinator's request of Open -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

@[step] theorem new_loop0_spec (S : Slice U8) (bodies : alloc.vec.Vec WordsK) (n : Usize) (hS : n.val ≤ S.val.length)
    (hb : n.val ≤ bodies.val.length) : coordinator.Opening.new_loop0 ⟨0#usize, n⟩ S bodies none ⦃ r =>
      r.map (·.val) = firstAt (nats S.val) (fun j => Within q 6 (bodies.val[j]!).val) n.val ⦄ := by
  have hK : suite.K.val = 6 := by simp [suite.K]
  unfold coordinator.Opening.new_loop0
  refine index_loop _ (fun k (b : Option U8) =>
    b.map (·.val) = firstAt (nats S.val) (fun j => Within q 6 (bodies.val[j]!).val) k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' b hk e hI
    dsimp only
    unfold coordinator.Opening.new_loop0.body
    simp only [e, bind_tc_ok, lift]
    apply spec_bind (vec_at bodies k (by omega))
    rintro a rfl
    apply spec_bind (below_q_spec _ suite.K (by simp [hK]))
    intro c hc
    step as ⟨p, hp⟩
    apply spec_bind (first_spec _ p hI (by simpa [hK] using hc) (by rw [nats_at _ (by omega), hp]))
    intro r hr
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' b e hI
    dsimp only
    unfold coordinator.Opening.new_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

@[step] theorem new_loop1_spec (bodies : alloc.vec.Vec WordsK) (r : alloc.vec.Vec U16) (n : Usize) (sum : WordsK)
    (hb : n.val ≤ bodies.val.length) (hr : n.val ≤ r.val.length) (hw : ∀ j < n.val, Within q 6 (bodies.val[j]!).val)
    (hr' : ∀ j < n.val, (r.val[j]!).val < 512) (hs : Within q 6 sum.val) :
    coordinator.Opening.new_loop1 ⟨0#usize, n⟩ bodies r sum ⦃ o => Within q 6 o.val ∧ modQ 6 o.val = modQ 6 sum.val +
      ∑ j ∈ Finset.range n.val, rot ((r.val[j]!).val : ZMod 512) (modQ 6 (bodies.val[j]!).val) ⦄ := by
  unfold coordinator.Opening.new_loop1
  refine index_loop _ (fun k (o : WordsK) => Within q 6 o.val ∧ modQ 6 o.val = modQ 6 sum.val +
    ∑ j ∈ Finset.range k, rot ((r.val[j]!).val : ZMod 512) (modQ 6 (bodies.val[j]!).val)) _ _ _ _ (by simp)
    ⟨hs, by simp⟩ ?_ ?_
  · rintro k it it' o hk e ⟨I1, I2⟩
    dsimp only
    unfold coordinator.Opening.new_loop1.body
    simp only [e, bind_tc_ok]
    apply spec_bind (vec_at bodies k (by omega))
    rintro a rfl
    apply spec_bind (vec_at r k (by omega))
    rintro g rfl
    apply spec_bind (add_rotated_spec o _ _ I1 (hw k hk) (hr' k hk))
    rintro o' ⟨h1, h2⟩
    exact (spec_ok _).2 ⟨_, rfl, h1, by rw [h2, I2, Finset.sum_range_succ, add_assoc]⟩
  · intro it it' b e hI
    dsimp only
    unfold coordinator.Opening.new_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem coordinatorOpens (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) :
    CoordinatorOpens O set P L := by
  intro X grp S offers salt τ hX hG
  have big := usize_big
  have hsmall := hG.small
  have hh := hG.hash
  obtain ⟨-, -, -, -, -, ht, hn, hlast, hl0, hT, -, -, -, -, -, hρ, -⟩ := hG
  have hK : suite.K.val = 6 := by simp [suite.K]
  have hQ : vector.Q_BITS.val = 23 := by simp [vector.Q_BITS]
  unfold coordinator.Opening.new
  dsimp only
  split
  · simp only [own_eq, bind_tc_ok, spec_ok]
    rw [if_pos fun c => by have := c.1; rw [nats_length] at this; scalar_tac]
    exact refuses_own rfl
  have hS : S.val.length = P.T := by scalar_tac
  apply spec_bind (rising_spec grp.list S)
  intro b hb
  rw [hn] at hb
  split
  swap
  · rename_i c
    simp only [own_eq, bind_tc_ok, spec_ok]
    rw [if_pos fun r => c (hb.2 r.2)]
    exact refuses_own rfl
  rename_i c
  have c1 : ¬ ¬ ((nats S.val).length = P.T ∧ _root_.Nilas.Rising L (nats S.val)) := not_not.2 ⟨by simpa using hS, hb.1 c⟩
  simp only [if_neg c1]
  apply spec_bind (fit_spec grp.list τ)
  intro b' hb'
  have fit : b' = true ↔ (terms τ).Fit L := by rw [hb', hlast]; simp [Nilas.Terms.Fit, terms]
  split
  swap
  · rename_i c'
    simp only [own_eq, bind_tc_ok, spec_ok]
    rw [if_pos fun r => c' (fit.2 r)]
    exact refuses_own rfl
  rename_i c'
  have c2 : ¬ ¬ (terms τ).Fit L := not_not.2 (fit.1 c')
  have hnote : τ.note.val.length ≤ 255 := (hb'.1 c').2.2
  simp only [if_neg c2]
  clear hb hb' fit
  apply spec_bind (packed_len_spec suite.K vector.Q_BITS (by omega) (by rw [hK, hQ]; omega))
  intro i1 h1
  step as ⟨i2, h2⟩
  have e2 : 64 + 4416 = i2.val := by rw [h2, h1, hK, hQ]
  rw [e2]
  apply after_lengths
  · intro e g he hg
    simp only [residual_eq, spec_ok, he]
    exact ⟨_, rfl, hg⟩
  intro he hl hlen
  simp only [he]
  have hxs : ∀ y ∈ replies offers, 64 ≤ y.length := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [bytes_length, hlen x hx]; omega
  apply spec_bind (joined_spec offers 64#usize (fun x hx => by rw [hlen x hx]; simp; omega) (by simp; omega))
  rintro ds ⟨ld, hd⟩
  obtain ⟨hd1, hd2⟩ := digestsAre_joined hxs (by simpa using ld) hd
  replace ld : ds.val.length = 64 * P.T := by rw [ld, hl, hS]; rfl
  apply spec_bind (padded_spec offers vector.Q_BITS (by omega) (by omega) (fun x hx => by rw [hlen x hx]; omega))
  rintro bodies ⟨lb, hbod⟩
  rw [hQ] at hbod
  simp only [lift, bind_tc_ok]
  apply spec_bind (terms_encode_spec τ (by omega))
  rintro v ⟨hv, lv⟩
  apply spec_bind (key_id_spec hX _ _ S _ salt _ (by simp only [deref_val]; omega))
  intro kid hkid
  simp only [deref_val, to_slice_val] at hkid
  have hkid' : Rust.fixed 64 kid.val = ans O set P.b (.key (ans O set P.b (.list L)) (nats S.val)
      ((replies offers).map (fix 64)) (Rust.fixed 32 salt.val) (terms τ)) := by
    rw [hkid, key_label, hh, hd1, hv, ← byteList_of_nats, bytes32 salt, ← nats_length S.val]
    rfl
  apply spec_bind (turns_spec hX _ kid grp.list.t (by omega))
  rintro r ⟨lr, hr⟩
  rw [to_slice_val, turn_label, bytes64 kid, hkid', ans_turn O set P.b] at hr
  apply spec_bind (new_loop0_spec S bodies grp.list.t (by omega) (by omega))
  intro bad hbad
  have good (j : ℕ) (hj : j < P.T) : Within q 6 (bodies.val[j]!).val ↔ ∀ i < 1536, field 23 ((replies offers)[j]!.drop 64) i < q :=
    forall₂_congr fun i hi => by rw [(hbod j (by omega)).2 i hi]
  rw [firstBad_eq _ _ _ (by simp [hl]), nats_length, hS, ← firstAt_congr _ good, show P.T = grp.list.t.val by omega, ← hbad]
  rcases bad with _ | p
  swap
  · simp only [unless_some, branch_err, bind_tc_ok, residual_eq, spec_ok, Option.map_some]
    exact refuses_blame rfl rfl
  have hw := firstAt_eq_none.1 hbad.symm
  simp only [unless_none, branch_ok, bind_tc_ok, Option.map_none]
  apply spec_bind (new_loop1_spec bodies r grp.list.t _ (by omega) (by omega) hw (fun j hj => (hr j hj).1)
    (zero_within q (by decide)))
  rintro sum ⟨ws, hsum⟩
  apply spec_bind (terms_encode_spec τ (by omega))
  rintro v0 ⟨hv0, lv0⟩
  have ls : salt.val.length = 32 := salt.property
  apply spec_bind (extend_spec v0 S (by omega))
  intro v1 hv1
  have lv1 := congrArg List.length hv1
  rw [List.length_append] at lv1
  apply spec_bind (extend_spec v1 _ (by simp only [deref_val]; omega))
  intro v2 hv2
  have lv2 := congrArg List.length hv2
  rw [List.length_append, deref_val] at lv2
  apply spec_bind (extend_spec v2 _ (by simp only [to_slice_val]; omega))
  intro v3 hv3
  have lv3 := congrArg List.length hv3
  rw [List.length_append, to_slice_val] at lv3
  apply spec_bind (put_polys_spec v3 _ suite.K vector.Q_BITS (by simp [hK]) (by omega) (by omega)
    (by rw [hK, hQ, to_slice_val]; exact fun i hi => (ws i hi).trans (by decide)) (by rw [hK, hQ]; omega))
  intro req hreq
  simp only [to_vec_eq, terms_copy, bind_tc_ok, spec_ok]
  have body (j : ℕ) (hj : j < P.T) : modQ 6 (bodies.val[j]!).val = (((replies offers).map offerOf).map (·.2))[j]! := by
    have hj' : j < (replies offers).length := by simp; omega
    rw [map_bang _ _ (by simpa using hj'), map_bang _ _ hj']
    funext i
    rw [modQ, (hbod j (by omega)).2 i i.isLt]
    rfl
  have eds : ((replies offers).map offerOf).map (·.1) = (replies offers).map (fix 64) := by rw [List.map_map]; rfl
  have esum : modQ 6 sum.val = Nilas.turned (ans O set P.b (.turn (ans O set P.b (.key (ans O set P.b (.list L)) (nats S.val)
      ((replies offers).map (fix 64)) (Rust.fixed 32 salt.val) (terms τ))))) (((replies offers).map offerOf).map (·.2)) := by
    rw [hsum, zero_modQ, zero_add, turned_eq, List.length_map, List.length_map, replies_length, hl, hS, ht, ← hT]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [(hr j (by omega)).2, body j hj', getD_bang _ (by simp; omega)]
  rw [Nilas.Opening.new, if_neg c1, if_neg c2, if_neg (by simp [hl])]
  dsimp only
  rw [eds]
  refine ⟨_, _, rfl, ⟨by simpa using hS, (not_not.1 c1).2, by simp [hl], by simp [hl], rfl, rfl, by simpa [terms] using hnote,
    hkid', hd2, by simp [lb], fun j hj => ?_, hl0, hρ⟩, ?_⟩
  · have hj' : j < P.T := by simp at hj; omega
    exact ⟨hw j (by omega), body j hj'⟩
  · rw [hreq, hv3, hv2, hv1, hK, hQ, to_slice_val, to_slice_val, deref_val, packed_body ws, esum,
      bytes_append, bytes_append, bytes_append, hv0, hd1, byteList_of_nats, bytes32 salt]

end Refine.Nilas
