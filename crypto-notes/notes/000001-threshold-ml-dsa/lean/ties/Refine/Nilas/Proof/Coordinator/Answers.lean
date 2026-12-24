import Refine.Nilas.Proof.Coordinator.Shared
/-! # The coordinator's request of Answer -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

theorem session_loop_spec {X : nilas.Ext} {O : Oracles} (hX : Runs X O) (set : ℕ) (ds S : alloc.vec.Vec U8)
    (g : alloc.vec.Vec U16) (b : U32) (kid : Std.Array U8 64#usize) (ops : Slice (alloc.vec.Vec U8))
    (bodies : alloc.vec.Vec WordsK) (sum : WordsK) (n : Usize) (b1 : 1 ≤ b.val) (b2 : b.val ≤ 23)
    (lS : S.val.length = n.val) (ld : ds.val.length = 64 * n.val) (lg : g.val.length = n.val) (lo : ops.val.length = n.val)
    (lb : bodies.val.length = n.val) (ho : ∀ x ∈ ops.val, x.val.length = 48) (hg : ∀ j < n.val, (g.val[j]!).val < 512)
    (hb : ∀ j < n.val, Within (2 ^ b.val) 6 (bodies.val[j]!).val) (hs : Within (2 ^ b.val) 6 sum.val)
    (y : ℕ → Dig × Pad b.val)
    (hy : ∀ j, y j = ans O set b.val (.nonce (Rust.fixed 64 kid.val) (nats S.val)[j]! (fix 48 (replies ops)[j]!))) :
    @coordinator.Session.answer_loop X ⟨0#usize, n⟩ ds g b S kid ops bodies sum none ⦃ r =>
      r.1.val.length = n.val ∧ (∀ j < n.val, Within (2 ^ b.val) 6 (r.1.val[j]!).val ∧
        modB b.val 6 (r.1.val[j]!).val = modB b.val 6 (bodies.val[j]!).val - (y j).2) ∧
      Within (2 ^ b.val) 6 r.2.1.val ∧ modB b.val 6 r.2.1.val = modB b.val 6 sum.val -
        ∑ j ∈ Finset.range n.val, rot ((g.val[j]!).val : ZMod 512) (y j).2 ∧
      r.2.2.map (·.val) = firstAt (nats S.val) (fun j => fix 64 ((bytes ds.val).drop (64 * j)) = (y j).1) n.val ⦄ := by
  have big := usize_big
  have hdl := ds.property
  unfold coordinator.Session.answer_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec WordsK × WordsK × Option U8) =>
      r.1.val.length = n.val ∧ (∀ j < n.val, Within (2 ^ b.val) 6 (r.1.val[j]!).val ∧
        modB b.val 6 (r.1.val[j]!).val = modB b.val 6 (bodies.val[j]!).val - if j < k then (y j).2 else 0) ∧
      Within (2 ^ b.val) 6 r.2.1.val ∧ modB b.val 6 r.2.1.val = modB b.val 6 sum.val -
        ∑ j ∈ Finset.range k, rot ((g.val[j]!).val : ZMod 512) (y j).2 ∧
      r.2.2.map (·.val) = firstAt (nats S.val) (fun j => fix 64 ((bytes ds.val).drop (64 * j)) = (y j).1) k) _ _ _ _
    (by simp) ⟨lb, fun j hj => ⟨hb j hj, by simp⟩, hs, by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨opened, s, bad⟩ hk e ⟨I1, I2, I3, I4, I5⟩
    dsimp only at I1 I2 I3 I4 I5 ⊢
    unfold coordinator.Session.answer_loop.body
    simp only [e, bind_tc_ok, lift]
    apply spec_bind (vec_at S k (by omega))
    intro p hp
    replace hp : p.val = (nats S.val)[k.val]! := by rw [nats_at _ (by omega), hp, getElem!_pos S.val _ (by omega)]
    step as ⟨op, hop⟩
    have lop : op.val.length = 48 := ho op (hop ▸ List.getElem_mem _)
    apply spec_bind (pad_bits_spec vectors hX _ kid p _ b (by simp only [deref_val]; omega) b1 b2)
    rintro ⟨dg, pad⟩ ⟨p1, p2, p3⟩
    have ey : y k.val = (Rust.fixed 64 dg.val, modB b.val 6 pad.val) := by
      rw [hy, p1, p3, to_slice_val, nonce_label, deref_val, bytes64 kid, hp, replies_get _ (by omega), ← hop,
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
    apply spec_bind (alloc.vec.Vec.index_mut_usize_spec opened k (by simp; omega))
    rintro ⟨a1, back⟩ ⟨h1, h2⟩
    rw [← getElem!_pos opened.val k.val (by omega)] at h1
    subst h1 h2
    apply spec_bind (add_rotated_bits_spec _ pad 256#u16 b b2 p2 (by simp))
    rintro a2 ⟨w2, e2⟩
    apply spec_bind (vec_at g k (by omega))
    rintro i3 rfl
    apply spec_bind (negated_spec _ (hg k hk))
    intro i4 h4
    apply spec_bind (add_rotated_bits_spec s pad i4 b b2 p2 (by omega))
    rintro s' ⟨w3, e3⟩
    refine (spec_ok _).2 ⟨_, rfl, by simp [I1], fun j hj => ?_, w3, ?_, hbad⟩
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq]
      by_cases c : j = k.val
      · subst c
        rw [show (opened.val.set k.val a2)[k.val]! = a2 by simp [show k.val < opened.val.length by omega]]
        refine ⟨w2, ?_⟩
        rw [e2, (I2 _ hj).2, if_neg (lt_irrefl _), if_pos (by omega), ey, show (256#u16).val = 256 from rfl, rot_half]
        abel
      · rw [show (opened.val.set k.val a2)[j]! = opened.val[j]! by simp [List.getElem?_set_ne (Ne.symm c)]]
        refine ⟨(I2 j hj).1, ?_⟩
        rw [(I2 j hj).2]
        congr 1
        exact if_congr (by omega) rfl rfl
    · dsimp only
      rw [e3, I4, h4, rot_negated _ (hg k hk), Finset.sum_range_succ, ey]
      abel
  · rintro it it' ⟨opened, s, bad⟩ e ⟨I1, I2, I3⟩
    dsimp only
    unfold coordinator.Session.answer_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I1, fun j hj => by simpa [hj] using I2 j hj, I3⟩

theorem coordinatorAnswers (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) :
    CoordinatorAnswers O set P L := by
  intro X grp x k y s ops hX hG hk hs hkid
  have big := usize_big
  have hsmall := hG.small
  have same := hk.same hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hb, hR, ⟨b1, b2, -, -, -, -, r1, -⟩, -, -, wc, hc⟩ := hG
  obtain ⟨kT, -, -, kS, -, -, kid, -⟩ := hk
  obtain ⟨sd, sb, smu, sds, lb, hbod, lg, hg, ws, hsum⟩ := hs
  obtain ⟨T, cap, B, b, R, share, nonce⟩ := P
  dsimp only at hb hR hsmall kT sd sb
  subst hb hR
  have hS : x.signers.val.length = T := by rw [← nats_length, kS, kT]
  unfold coordinator.Session.answer
  rw [same, bind_tc_ok, if_neg Bool.false_ne_true, array_ne, bind_tc_ok, if_neg (by simp [hkid])]
  dsimp only
  rw [← kS]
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
  simp only [he]
  have ln : x.signers.deref.len.val = T := by simp [hS]
  apply spec_bind (session_loop_spec hX set y.digests x.signers y.spins grp.row.w_bits x.kid ops y.bodies y.sum _ b1 b2
    (by omega) (by rw [sds.1, sd, ln]) (by omega) (by omega) (by omega) hlen (fun j hj => (hg j (by omega)).1)
    (fun j hj => (hbod j (by omega)).1) ws _ fun _ => rfl)
  rintro ⟨opened, sum, bad⟩ ⟨l1, h1, w2, h2, h3⟩
  rw [ln, kid, kS] at h1 h2 h3
  rw [ln] at l1
  dsimp only at l1 h1 w2 h2 h3 ⊢
  apply spec_bind (dec_vector_spec sum grp.row.w_bits b2 w2)
  rintro w ⟨ww, hw⟩
  have lx : (replies ops).length = k.S.length := by simp [hl, hS, kT]
  have got (j : ℕ) (hj : j < T) := zip_at k.S (replies ops) (fix 48)
    (fun z => (ans O set grp.row.w_bits.val (.nonce k.kid z.1 z.2) : Dig × Pad grp.row.w_bits.val)) lx (kT ▸ hj)
  rw [Nilas.Session.answer, if_neg (by simp [lx])]
  simp only [hashOf_ans]
  rw [firstBad_eq _ _ _ (by simp [lx]), kT, firstAt_congr k.S (k := T) fun j hj => by
    rw [got j hj, ← sds.at (by omega)], ← h3]
  rcases bad with _ | p
  swap
  · simp only [unless_some, branch_err, bind_tc_ok, residual_eq, spec_ok, Option.map_some]
    exact refuses_blame rfl rfl
  simp only [unless_none, branch_ok, bind_tc_ok, Option.map_none]
  apply spec_bind (new_spec hX w grp.basis.column grp.row.radius y.mu (aOf O).2 ww wc hc r1)
  intro ch hch
  have eW : modQ 6 w.val = ShortLived.dec (s.sum - Nilas.turned s.g (((k.S.zip ((replies ops).map (fix 48))).map
      fun z => (ans O set grp.row.w_bits.val (.nonce k.kid z.1 z.2) : Dig × Pad grp.row.w_bits.val)).map (·.2))) := by
    rw [hw, h2, hsum, turned_eq]
    congr 2
    rw [List.length_map, List.length_map, List.length_zip, List.length_map, lx, kT, min_self]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [(hg j (by omega)).2, ← got j hj', getD_bang _ (by simp [lx, kT, hj']), 
      map_bang (fun z : Dig × Pad grp.row.w_bits.val => z.2) _ (by simp [lx, kT, hj'])]
  rw [eW, bytes64 y.mu, smu] at hch
  obtain ⟨c1, c2, c3, c4, c5, -, c7⟩ := hch
  apply spec_bind (joined_openings ops (by omega) hlen)
  intro req hreq
  refine (spec_ok _).2 ⟨_, _, rfl, ⟨by simp [lx, kT, sb], by rw [lg, sd], by dsimp only, by simp [l1, lx, kT, sb], fun j hj => ?_,
    fun j hj => hg j (by rw [← lg]; exact hj), c1, c2, c3,
    by dsimp only; rw [c4], c5, by dsimp only; exact c7⟩, hkid, hreq⟩
  have hj' : j < T := by simpa [lx, kT, sb] using hj
  refine ⟨(h1 j hj').1, ?_⟩
  rw [(h1 j hj').2, (hbod j (by omega)).2, ← got j hj']
  generalize hz : (k.S.zip ((replies ops).map (fix 48))).map _ = zs
  have lz : zs.length = T := by rw [← hz]; simp [lx, kT]
  simp [List.getElem?_eq_getElem (show j < zs.length by omega), List.getElem?_eq_getElem (show j < s.bodies.length by omega),
    List.getElem?_eq_getElem (show j < (s.bodies.zip zs).length by simp; omega)]

theorem foreignKeys : ForeignKeys := by
  constructor
  · intro X grp x y ops h
    unfold coordinator.Session.answer
    rw [differs_eq, bind_tc_ok, array_ne, bind_tc_ok, if_pos (show decide (y.kid ≠ x.kid) = true by simpa using h), ite_self]
    simp only [own_eq, bind_tc_ok, spec_ok]
  · refine fun grp x y h => ⟨fun zs => ?_, fun o => ?_⟩
    · unfold coordinator.Key.combine
      rw [differs_eq, bind_tc_ok, array_ne, bind_tc_ok, if_pos (show decide (y.kid ≠ x.kid) = true by simpa using h), ite_self]
      simp only [own_eq, bind_tc_ok, spec_ok]
    · have c : ledger.Ledger.Insts.CoreCloneClone.clone x.ledger = ok x.ledger := by
        unfold ledger.Ledger.Insts.CoreCloneClone.clone
        obtain ⟨s, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 x.ledger.sums fun _ _ => rfl)
        rw [e, bind_tc_ok]
      unfold coordinator.Key.fits
      rw [c, bind_tc_ok, differs_eq, bind_tc_ok, array_eq, bind_tc_ok,
        if_neg (show ¬ decide (y.kid = x.kid) = true by simpa using h), ite_self, spec_ok]

end Refine.Nilas
