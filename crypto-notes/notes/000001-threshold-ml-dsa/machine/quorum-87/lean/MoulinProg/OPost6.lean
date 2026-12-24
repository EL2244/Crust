import MoulinProg.OPost5
/-! The replies to round 27 and to the echo loaded. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem key_bytes (k : Key) : IsBytes k.pk := fun b hb => by
  rw [Key.pk_eq, Pm.rows_eq 10 8] at hb
  exact (List.mem_append.1 hb).elim (Pm.rho_bytes _ b) (Pm.pack_bytes b)
theorem post_all {a : Vec} {b : Bytes} (h : Has a 0 b) (hs : a.size = b.length) : a.toList = b := by
  have := h.slice
  rwa [slice_all hs] at this
variable {op : Ops} (T : Tied O op) {W : Num → Com} {U : Setup} {P : SP} {rid th : Y} {cs : List Common} {ep es mx : Nat} {pl : Plan} {y : Got}
  {rc : List Y} {px sx res kt hd ks inp ix : Vec} (F : Finds op W U P rid th cs ep es mx pl y px sx res kt hd ks inp ix)
include T F
attribute [local irreducible] plain splice slice wr zeros word lenP
set_option maxRecDepth 8000 in
theorem k25_spec (kg : P.hd.kind = .keygen) (cn : cs.length = 25) :
    j_k25.Does O [] [px, sx, res, kt, hd, ks, inp, ix] fun r out => Spares hd sx (out 0) ∧ Hdr (U.par P.hd) P.i ep es mx hd px (out 0) ∧ (out 1).size = 4 ∧
      (out 2).size = 8736 ∧ Bnd (out 2) 256 ∧ r = bit (Tests U P cs y.1) ∧
      (Tests U P cs y.1 → Sends op U W P rid th (Next op U P rid cs y.1 { y.1.x.com with aux := [rc] } th) (cs.length + 1) (rd res 0) hd
        px (out 0) (out 1) (out 2)) := by
  have h := F.c.hdr
  have e := h.eng
  have ep' := h.out
  have sh := h.size
  have bh := h.bnd
  have bs := h.bsx
  have bp := h.bpx
  have pr := h.par
  obtain ⟨r1, r3⟩ := F.res
  obtain ⟨sk, bk⟩ := F.c.ks_ok
  obtain ⟨st, bt, -⟩ := F.c.kt_ok
  have G := old_of h.ok F.sorted (by simp [kg])
  have gl := G.len
  have hz := F.post.out (.inl ⟨kg, by omega⟩)
  obtain ⟨m, hm⟩ : ∃ m, m = groups (P.at U).f 2048 := ⟨_, rfl⟩
  have m1 : m ≤ 1024 := by rw [hm, G.f]; exact groups_half gl.2.2.1 (by omega)
  have pq := F.plan
  simp only [stepPlan, F.c.rid_eq.1, F.post.cs_eq, kg, cn, Nat.reduceEqDiff, if_false, if_true, Option.some.injEq, ← hm] at pq
  subst pq
  have L := F.loc
  have si := L.size
  have pe := ents_echo y.1 (show ¬ Spreads U P 25 by simp [Spreads, kg])
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = valV (P.at U).G y.1.x.com.ents (88, m + 86) := ⟨_, rfl⟩
  have se := F.post.seed kg (by omega) (by omega)
  have sm := F.post.sum kg (by omega) (by omega)
  have ls : (sdOf U P cs).length = 12 := by simp [sdOf, valV, tab]
  have te : Tests U P cs y.1 ↔ (FitAll (ptZ Fields.P) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).p) 0 88 ∧
      FitAll (ptZ Fields.q) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).q) 0 (m + 86)) ∧
      KeyTie ⟨Z.p, Z.q.drop m⟩ (cs.getD 22 .nil).sum (tieOf (tieRows op rid (sdOf U P cs))) := by
    simp only [Tests, cn, pe, postLen, kg, if_true, Nat.reduceEqDiff, if_false, true_imp_iff, ← hm, ← hZ, se.2]
    rfl
  have rw' := fun v => rows_echo (v := v) L (Nat.le_refl _)
  rw [show lenP 88 = 396 by decide +kernel] at rw'
  vc_start
  vc_step 1
  obtain rfl : g = m := by rw [hg, hm, G.f, pr.2.2.1]; rfl
  vc_call fits_old O Md.P h.toParams G (by decide) si L.bnd L.small size_zeros (by omega) (rw' _).1
  obtain ⟨f1, f2, f3⟩ := h_j_fits
  vc_call fits_old O Md.q h.toParams G (by decide) si L.bnd L.small size_zeros (by omega) (rw' _).2
  obtain ⟨f4, f5, f6⟩ := h_j_fits
  subst f1 f4
  vc_step 1
  vc_split
  · obtain ⟨c1, c2⟩ : FitAll (ptZ Fields.P) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).p) 0 88 ∧
        FitAll (ptZ Fields.q) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).q) 0 (g + 86) := bit_eq_one.1 hc
    have z1 := f3 (bit_pos c1)
    have z2 := f6 (bit_pos c2)
    vc_call longq_old O (v := zeros 1) h.toParams G si L.bnd L.small size_zeros (by decide)
      (fun k hk => ⟨Nat.le_trans (by omega) ((rw' (zeros 1)).2 k hk).1, by
        have := ((rw' (zeros 1)).2 k hk).2
        rw [if_neg (by omega)] at this ⊢
        exact this⟩) (fun n a b => c2 n a (by omega))
    vc_call ld_spec O Md.P size_zeros (wd_part (w8_iff.1 se.1) 0 12 47144 96 (by decide) rfl rfl) bp.slice (by decide)
    simp only [Nat.zero_add] at h_j_ld
    vc_call pack_spec O Md.P h_j_ld (by rw [size_zeros]; decide +kernel) (by decide)
    rw [tab_self ls, encZ_P] at h_j_pack
    vc_call keytie_spec O T (z := ⟨Z.p, Z.q.drop g⟩) ⟨z1.congr fun i hi => by rw [hZ]; exact (post_tab _ _ hi).symm,
      ⟨size_slice (by simp [z2.size]; try omega), fun i hi => by
        have s1 := z2.size
        rw [rd_slice_lt hi]
        try rw [rd_splice_in (by omega) (by omega) (by simp; omega), Nat.sub_zero]
        rw [z2.get (by omega), hZ]
        simp only [valV, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [← List.getD_eq_getElem?_getD, post_tab _ _ (by omega)]⟩⟩
      sm bp (has_y F.c.rid_eq.2) ⟨h_j_pack, ls⟩
    vc_split
    · have kt' := bit_eq_one.1 (h_j_keytie.symm.trans (by simpa using hc))
      obtain ⟨k, hk⟩ : ∃ k : Key, k = ⟨rhoOf (sdOf U P cs), moveT (op.E.xa (rhoOf (sdOf U P cs))) (opened U P y.1) (dOf (cs.getD 22 .nil).sum)⟩ :=
        ⟨_, rfl⟩
      have kl : k.t.length = 2048 := by rw [hk]; exact ot_length_tab ..
      vc_call rho_spec O size_zeros h_j_ld
      vc_call movet_spec O T (x := opened U P y.1) h_j_longq sm bp h_j_rho
      have tv : IsV (p := Fields.q) tt 2048 (k.t.getD · 0) := by rw [hk]; exact h_j_movet
      vc_call pack_spec O Md.q tv (by rw [size_zeros]; decide) (by decide)
      rw [tab_self kl, encZ_Q] at h_j_pack
      vc_call pkof_spec O (k := k) (size_slice (by omega)) (by rw [hk]; exact h_j_rho) h_j_pack kl
      have s1 := size_of_toList h_j_pack
      rw [length_encQ, kl] at s1
      have s2 : k.pk.length = 2592 := (size_of_toList h_j_pkof).symm.trans sz_kt'
      have s3 := sz_kt'
      vc_step 1
      vc_call write_spec O T (k := k) (d := (cs.getD 22 .nil).sum) h F.sorted F.writes (by simp [kg]) ⟨sk, bk⟩ F.c.pk F.th_at hz
        (by rw [if_neg (by simp [kg])]; exact sm) kl ⟨r1, r3⟩
      obtain ⟨a0, a1, a2, a3, a4⟩ := h_j_write
      have l26 : (cs ++ [bare { y.1.x.com with aux := [rc] }]).length = 26 := by simp [cn]
      have ek := post_all (Has.append.2 ⟨(put_has (a := kt) (x := 0) h_j_pkof (by omega)).keep (size_splice (o := 2592) (b := t)) fun k _ _ => rd_splice_out (by omega), by
        rw [Nat.zero_add, s2]; exact put_has h_j_pack (by rw [size_splice]; omega)⟩) (by
        rw [size_splice, size_splice, List.length_append, length_encQ]; omega)
      have ow : ownOf U { P with cs := some (cs ++ [bare { y.1.x.com with aux := [rc] }]), th := th, sent := .nil, key := some k }
          (cs ++ [bare { y.1.x.com with aux := [rc] }]).length = .nil := by simp [ownOf, Spreads, kg, cn]
      vc
      exact ⟨a0, h.resx a1 a2, a3.res.1, by simp [st], (bt.splice (Pf.bnd_of_bytes h_j_pkof (key_bytes k))).splice
          (packed_bnd (h_j_pack.trans (encZ_Q _).symm)),
        h_j_keytie.trans (bit_iff (te.trans (and_iff_right ⟨c1, c2⟩)).symm), fun _ => ⟨{ P with
          cs := some (cs ++ [bare { y.1.x.com with aux := [rc] }]), th := th, sent := .nil, key := some k }, {}, tagsFor op U P th .stored fun _ => .nil,
        some ⟨th, k, stored P.hd.kind P.out (cs.getD 22 .nil).sum, fun j => if P.hd.kind = .reshare then P.pk (j + 128) else P.pk j⟩, _,
        by simp only [Next, kg, cn, reduceCtorEq, Nat.reduceEqDiff, and_false, or_self, if_false, if_true, Spec.write, ← hk] <;> rfl, rfl, rfl,
        List.length_append, by rw [ow]; exact a3, ⟨rfl, by simp only [kg, l26]; omega, by rw [ow]; simp [postLen, kg, cn, Vec.Len, Vec.nil], by simp [kg, cn],
          by simp [kg, cn], by simp [kg], by simp [cn], by simp [cn], fun _ => ⟨k, rfl, kl, ek⟩⟩,
        fun y hy => by cases hy; exact ⟨rfl, rfl, a4⟩⟩⟩
    · have b0 : ¬ ok = 1 := by simpa using hc
      vc
      exact ⟨fun _ _ _ => rfl, h, r1, st, bt, h_j_keytie.trans (bit_iff (te.trans (and_iff_right ⟨c1, c2⟩)).symm),
        fun t => absurd (h_j_keytie.trans (bit_pos (te.1 t).2)) b0⟩
  · have b0 : ¬ (FitAll (ptZ Fields.P) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).p) 0 88 ∧
        FitAll (ptZ Fields.q) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).q) 0 (g + 86)) := fun z => hc (bit_pos z)
    vc
    exact ⟨fun _ _ _ => rfl, h, r1, st, bt, (bit_neg b0).trans (bit_neg fun t => b0 (te.1 t).1).symm, fun t => absurd (te.1 t).1 b0⟩
set_option maxRecDepth 8000 in
theorem loaded_spec (kb : P.hd.kind = .batch) (cn : cs.length = (U.par P.hd).k + 8) :
    j_loaded.Does O [] [px, sx, hd, inp, ix] fun r out => Spares hd sx (out 1) ∧ Hdr (U.par P.hd) P.i ep es mx hd (out 0) (out 1) ∧
      r = bit (Tests U P cs y.1) ∧ (∀ n, n < 30752 ∨ 292896 ≤ n → rd (out 0) n = rd px n) ∧ (∃ w, W4 (out 0) 30752 (2048 * P.hd.K) w) ∧
      (Tests U P cs y.1 → Readies op U P rid th (Next op U P rid cs y.1 { y.1.x.com with aux := [rc] } th) (out 0) (out 1)) := by
  have H := F.c.hdr
  have e := H.eng
  have ep' := H.out
  have sh := H.size
  have bh := H.bnd
  have bs := H.bsx
  have bp := H.bpx
  have pr := H.par
  obtain ⟨r1, r3⟩ := F.res
  obtain ⟨sk, bk⟩ := F.c.ks_ok
  have G := old_of H.ok F.sorted (by simp [kb])
  have gl := G.len
  have hz := F.post.out (.inr kb)
  obtain ⟨hL, hA, hA', hT, hE, K32, K4, eT⟩ := (hold_facts H).2.2 kb
  have eK : (U.par P.hd).K = P.hd.K := rfl
  rw [eK] at hA' hT K32 K4
  obtain ⟨m, hm⟩ : ∃ m, m = groups (P.at U).f 3840 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = groups (P.at U).f (2048 * P.hd.K) := ⟨_, rfl⟩
  have m1 : m ≤ 1920 := by rw [hm, G.f]; exact groups_half gl.2.2.1 (by omega)
  have u1 : u ≤ 32768 := by rw [hu, G.f]; exact groups_half gl.2.2.1 (by omega)
  have pq := F.plan
  simp only [stepPlan, F.c.rid_eq.1, F.post.cs_eq, kb, cn, Nat.add_left_cancel_iff, Nat.reduceEqDiff, if_false, if_true, Option.some.injEq, ← hm,
    ← hu] at pq
  subst pq
  have L := F.loc
  have si := L.size
  have pe := ents_echo y.1 (show ¬ Spreads U P cs.length by simp [Spreads, kb, cn])
  have te : Tests U P cs y.1 ↔ FitAll (ptZ Fields.P) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).p) 0 m ∧
      FitAll (ptZ Fields.q) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).q) 0 u := by
    simp only [Tests, pe, postLen, kb, reduceCtorEq, false_imp_iff, and_true, ← hm, ← hu]
    rfl
  obtain ⟨pv', k, kh, kp⟩ := F.post.kept kb
  obtain ⟨fl, wp⟩ := kp.1 kb
  have l2 : lenZ 16291530649 m = lenP m := lenZ_P _
  have e5 : rd hd 5 = P.hd.K := pr.2.2.2.2.1
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = sx := ⟨_, rfl⟩
  vc_start
  vc_step 3
  obtain rfl : K = P.hd.K := by omega
  obtain rfl : g = m := by rw [hg, hm, G.f, pr.2.2.1]; rfl
  obtain rfl : h = u := by rw [hh, hu, G.f, pr.2.2.1]; rfl
  vc_step 1
  obtain ⟨rfl, -⟩ := h_j_bytes
  rw [l2]
  vc_call fits_old O Md.P H.toParams G (by decide) si L.bnd L.small size_zeros (by omega) (rows_echo L (Nat.le_refl _)).1
  obtain ⟨f1, -, -⟩ := h_j_fits
  vc_call fits_old O Md.q H.toParams G (by decide) si L.bnd L.small (size_slice (by simp; omega)) (by omega) (rows_echo L (Nat.le_refl _)).2
  obtain ⟨f4, -, -⟩ := h_j_fits
  subst f1 f4
  vc_step 1
  vc_split
  · obtain ⟨c1, c2⟩ : FitAll (ptZ Fields.P) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).p) 0 g ∧
        FitAll (ptZ Fields.q) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).q) 0 h := bit_eq_one.1 hc
    vc_call long_old O Md.P (v := zeros 1) H.toParams G si L.bnd L.small size_zeros (by decide) (hm ▸ (rows_echo L (Nat.le_refl _)).1) (hm ▸ c1)
    obtain ⟨Q, hQ⟩ : ∃ Q : SP, Q = { P with
        cs := some (cs ++ [bare { y.1.x.com with aux := [rc] }]), th := th
        st := readLong ptP (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).p) 3840
        wh := readLong ptQ (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).q) (2048 * P.hd.K)
        unused := (U.par P.hd).codes cs, psk := [] } := ⟨_, rfl⟩
    have ky := keyin_spec O (U := U) (P := Q) (sx := sx) (by rw [hQ]; exact ⟨kb, K32⟩) (by rw [hQ]; exact hz) bs (by rw [hQ]; exact h_j_long) (by omega)
    rw [show Q.hd.K = P.hd.K by rw [hQ]] at ky
    vc_call ky
    obtain ⟨a1, a2, a3, a4⟩ := h_j_keyin
    vc_call longq_old O (v := zeros 1) H.toParams G si L.bnd L.small (size_slice (by simp; omega)) (by omega)
      (hu ▸ (rows_echo L (Nat.le_refl _)).2) (hu ▸ c2)
    vc_call addw_spec O K32 wp bp h_j_longq (by omega)
    obtain ⟨b1, b2, b3, b4⟩ := h_j_addw
    vc_call trim_spec O K32 a2 ⟨by omega, by omega⟩
    obtain ⟨t1, t2, t3⟩ := h_j_trim
    vc_call hold_spec O H
    subst h_j_hold
    vc
    generalize hS : splice sx (holdAt hd) _ = S
    subst hs0
    have sS : S.size = s0.size := by rw [← hS, size_splice]; exact sz_sx
    have bS : Bnd S 256 := hS ▸ t2.splice (Bnd.zeros (by decide))
    have k1 : ∀ z, z < holdAt hd ∨ word hd 280 ≤ z → rd S z = rd sx z := fun z c => by
      rw [← hS, rd_splice_out (by rw [size_zeros, size_slice (by omega)]; omega)]
    have k2 : ∀ z, kitAt (U.par P.hd) ≤ z → z < holdAt hd ∨ word hd 280 ≤ z → rd S z = rd s0 z := fun z c d =>
      (k1 z d).trans ((t3 z fun a ha => by omega).trans (a4 z (by omega)))
    obtain ⟨sa, sb⟩ := stable kb (show (U.par P.hd).k + 7 ≤ cs.length by omega) (bare { y.1.x.com with aux := [rc] })
    rw [OutAt, if_pos (show (U.par P.hd).kind = .batch from kb)] at hz
    obtain ⟨-, -, -, o4, o5⟩ := hz
    refine ⟨fun n c _ => k2 n (by omega) (.inr c), (H.repx b1 b2).resx sS bS, bit_iff te.symm, b4, ⟨_, b3⟩,
      fun _ => ⟨Q, cs ++ [bare { y.1.x.com with aux := [rc] }], k, ?_, by rw [hQ]; rfl, by rw [hQ], by rw [hQ], by simp [cn], kh,
        fun t ht => ?_, ?_, ?_, by rw [hQ], by rw [hQ]; exact pv', fun a ha => ?_, fun t ht => ?_, fun p hp => ?_⟩⟩
    · rw [hQ]
      simp only [Next, kb, pe, reduceCtorEq, false_and, or_self, if_false, if_neg (show ¬ cs.length = (U.par P.hd).k + 7 by omega)]
    · rw [sa, b4 t (by omega)]; exact fl t ht
    · refine (w4_iff.1 b3).congr fun n _ => ?_
      rw [wFull, sb, Nat.div_add_mod, hQ]
      exact Lean.Grind.AddCommMonoid.add_comm _ _
    · rw [hQ]; simp only [Par.codes, Par.nph, Par.valid, sa]
    · obtain ⟨x1, x2⟩ := a3 a ha
      have eQ : Q.hd.K = P.hd.K := by rw [hQ]
      rw [eQ] at x2
      refine ⟨(w8_iff.1 x1).keep (sS.trans a1.symm) fun z c d => (k1 z (by omega)).trans (t3 z fun b _ => by omega), ?_⟩
      rw [eQ]
      exact (w4_iff.1 x2).keep (sS.trans a1.symm) fun z c d => (k1 z (by omega)).trans (t3 z fun b _ => by omega)
    · rw [hQ, NonceKit, Nat.zero_add]
      exact (w8_iff.1 (o4 t ht)).keep sS fun z c d => k2 z (by omega) (.inl (by omega))
    · rw [hQ, Ext, Nat.zero_add]
      have eN : nExt (U.par P.hd).K (U.par P.hd).S.length = 24 * xs (U.par P.hd) := rfl
      have x0 : 0 < xs (U.par P.hd) := by unfold xs; omega
      have le : xs (U.par P.hd) * p + xs (U.par P.hd) ≤ nExt (U.par P.hd).K (U.par P.hd).S.length := by
        rw [eN, ← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hp
      have w := ((w8_iff.1 o5).keep sS fun z c d => k2 z (by omega) (.inl (by rw [hA']; exact d))).sub le
      rw [← Nat.mul_assoc] at w
      exact w.congr fun n hn => by rw [Nat.mul_add_div x0, Nat.div_eq_of_lt hn, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hn]
  · have b0 : ¬ (FitAll (ptZ Fields.P) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).p) 0 g ∧
        FitAll (ptZ Fields.q) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).q) 0 h) := fun z => hc (bit_pos z)
    vc
    exact ⟨fun _ _ _ => rfl, H, (bit_neg b0).trans (bit_neg fun t => b0 (te.1 t)).symm, fun _ _ => rfl, ⟨_, wp⟩, fun t => absurd (te.1 t) b0⟩
end Threshold.JPf
