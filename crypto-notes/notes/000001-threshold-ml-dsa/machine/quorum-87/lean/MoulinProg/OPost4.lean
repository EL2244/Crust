import MoulinProg.OPost3
/-! The replies to rounds 24 and 25 of key generation, and to a Spread. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

/-- What a step in state 3 finds. -/
structure Finds (op : Ops) (W : Num → Com) (U : Setup) (P : SP) (rid th : Y) (cs : List Common) (ep es mx : Nat) (pl : Plan) (y : Got)
    (px sx res kt hd ks inp ix : Vec) : Prop where
  c : Ctx U P rid ep es mx hd px sx ks kt
  sorted : (U.par P.hd).places.Pairwise (· < ·)
  writes : Writes U W P
  post : Post op U P rid cs px sx kt
  th_at : Has hd 544 (bytesOf th)
  own : Has sx (holdAt hd) (body (ownOf U P cs.length))
  plan : stepPlan U P = some pl
  loc : Located pl y inp ix
  res : res.size = 4 ∧ rd res 0 ≤ 40000
theorem outs_kg {U : Setup} {P : SP} {sx : Vec} (kg : P.hd.kind = .keygen) (h : OutAt (U.par P.hd) P.out sx) :
    W8 sx 8192 5604 P.out.p ∧ W4 sx 53024 3926 P.out.q := by
  simpa only [OutAt, outP, outQ, show (U.par P.hd).kind = .keygen from kg, reduceCtorEq, if_false] using h
theorem ents_echo {U : Setup} {P : SP} {n : Nat} (x : RReply) (h : ¬ Spreads U P n) : postEnts U P n x = x.x.com.ents := funext fun _ => if_neg h

variable {op : Ops} (T : Tied O op) {W : Num → Com} {U : Setup} {P : SP} {rid th : Y} {cs : List Common} {ep es mx : Nat} {pl : Plan} {y : Got}
  {rc : List Y} {px sx res kt hd ks inp ix : Vec} (F : Finds op W U P rid th cs ep es mx pl y px sx res kt hd ks inp ix)
include T F
attribute [local irreducible] plain splice slice wr zeros word lenP
theorem k22_spec (kg : P.hd.kind = .keygen) (cn : cs.length = 22) :
    j_k22.Does O [] [px, sx, res, hd, ks, inp] fun _ out => Spares hd sx (out 1) ∧ Hdr (U.par P.hd) P.i ep es mx hd (out 0) (out 1) ∧
      Sends op U W P rid th (Next op U P rid cs y.1 { y.1.x.com with aux := [rc] } th) (cs.length + 1) (rd res 0) hd (out 0) (out 1) (out 2) kt := by
  have h := F.c.hdr
  have e := h.eng
  have h8 := (hold_zero h (show (U.par P.hd).kind ≠ .batch by simp [show (U.par P.hd).kind = .keygen from kg])).2.2.2
  have ep' := h.out
  have sh := h.size
  have bh := h.bnd
  have bs := h.bsx
  have bp := h.bpx
  have bi := F.loc.bnd
  have e288 : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := post_word
  obtain ⟨r1, r3⟩ := F.res
  obtain ⟨sk, bk⟩ := F.c.ks_ok
  have g := old_of h.ok F.sorted (by simp [kg])
  have hz := F.post.out (.inl ⟨kg, by omega⟩)
  have ow := outs_kg kg hz
  have pq := F.plan
  simp only [stepPlan, F.c.rid_eq.1, F.post.cs_eq, kg, cn, if_true, Option.some.injEq] at pq
  subst pq
  have ln := F.loc.fits.1
  have sm := F.loc.sum
  rw [F.loc.cuts.2.2.2.2.1] at sm
  obtain ⟨s1, s2⟩ : Has inp 8 (encP y.1.x.com.sum.p) ∧ Has inp (8 + lenP y.1.x.com.sum.p.length) (encQ y.1.x.com.sum.q) := sm
  have l1 : y.1.x.com.sum.p.length = 3926 := ln.1
  have l2 : y.1.x.com.sum.q.length = 3926 := ln.2
  rw [l1, show 8 + lenP 3926 = 17675 by decide +kernel, ← encZ_Q] at s2
  rw [← encZ_P] at s1
  have z1 := s1.1
  have z2 := s2.1
  rw [length_encZ, l1, show lenZ Fields.P 3926 = 17667 by decide +kernel] at z1
  rw [length_encZ, l2, show lenZ Fields.q 3926 = 11778 by decide +kernel] at z2
  have w1 := wd_part (w8_iff.1 ow.1) 5506 12 52240 96 (by decide) rfl rfl
  have sw := ow.1.1
  vc_start
  vc_step 2
  obtain rfl : o = word hd 288 + rd res 0 := by omega
  vc_call unpack_spec O Md.P size_zeros (by rw [size_slice z1]; decide +kernel) (by omega) (post_cut s1 (by rw [length_encZ, l1]; decide +kernel)) (by decide)
  vc_call st_spec O Md.P h_j_unpack (size_slice (by omega)) (by decide)
  have u1 := h_j_unpack
  vc_call unpack_spec O Md.q u1.size (by rw [size_slice z2]; decide) (by omega) (post_cut s2 (by rw [length_encZ, l2]; decide)) (by decide)
  vc_call st4_spec O Md.q h_j_unpack (size_slice (by omega)) (by decide)
  vc_call ld_spec O Md.P size_zeros w1 bs.slice (by decide)
  vc_call pack_spec O Md.P h_j_ld (by rw [size_slice (by omega)]; decide +kernel) (by decide)
  have eb : body (form op.E P.out P.share.sec .seed) = _ := body_p
  have sz := size_of_toList h_j_pack
  rw [length_encZ, show (tab 12 _).length = 12 by simp [tab], show lenZ Fields.P 12 = 54 by decide +kernel] at sz
  obtain ⟨t1, t2, t3⟩ := h_j_st
  obtain ⟨t4, t5, t6⟩ := h_j_st4
  have h' := (h.resx (size_splice (o := word hd 288 + rd res 0 + 64)) (bs.splice (packed_bnd h_j_pack))).repx
    ((size_splice (o := 31440)).trans (size_splice (o := 32))) ((bp.splice t2).splice t5)
  vc_call say_kg O T (name := .omega) (s := 0) (np := 12) (nq := 0) (v := form op.E P.out P.share.sec .seed) (by simp [kg]) h' g ⟨sk, bk⟩ F.c.pk F.th_at ⟨rfl, trivial, by decide⟩
    (by simp [form, Vec.Len, tab]) (by decide) nofun (fun _ => by decide +kernel) rfl (eb ▸ put_has h_j_pack (by omega)) ⟨r1, rfl, r3⟩
  obtain ⟨a0, a1, a2, a3, a4⟩ := h_j_say
  simp only [Nat.zero_ne_one, if_false] at a4
  have l23 : (cs ++ [{ y.1.x.com with aux := [rc] }]).length = 23 := by simp [cn]
  vc
  refine ⟨fun n _ c => (c.elim (a3 n (by omega)) (a0 n)).trans (rd_splice_out (by omega)), h'.resx a1 a2, { P with cs := some (cs ++ [{ y.1.x.com with aux := [rc] }]), th := th, sent := form op.E P.out P.share.sec .seed },
    { ent := form op.E P.out P.share.sec .seed }, tagsFor op U P th .omega fun _ => form op.E P.out P.share.sec .seed, none, _, by
      simp only [Next, kg, cn, reduceCtorEq, Nat.reduceEqDiff, and_false, false_and, or_self, false_or, if_false, if_true] <;> rfl,
    rfl, rfl, List.length_append, by
      simp only [l23, ownOf, Spreads, kg, reduceCtorEq, Nat.reduceEqDiff, and_false, false_and, or_self, if_false]; exact a4, ⟨rfl, by simp only [kg, l23]; omega, by simp [l23, ownOf, Spreads, postLen, kg, form, Vec.Len, tab],
      by simp [l23, kg], fun _ => (hz.stay h size_splice fun n _ _ => rd_splice_out (by omega)).stay h' a1 a3, by simp [kg], fun _ _ _ => ?_,
      by simp [l23], by simp [l23, kg]⟩, nofun⟩
  rw [getD_end cn]
  exact ⟨(t3.splice (u := 32) (by omega)).keep size_splice fun k _ _ => rd_splice_out (by omega), t6.splice (u := 31440) (by rw [size_splice]; omega)⟩
theorem k23_spec (kg : P.hd.kind = .keygen) (cn : cs.length = 23) :
    j_k23.Does O [] [px, sx, res, hd, ks, inp, ix] fun r out => Spares hd sx (out 1) ∧ Hdr (U.par P.hd) P.i ep es mx hd (out 0) (out 1) ∧ r = bit (Tests U P cs y.1) ∧
      (Tests U P cs y.1 → Sends op U W P rid th (Next op U P rid cs y.1 { y.1.x.com with aux := [rc] } th) (cs.length + 1) (rd res 0) hd
        (out 0) (out 1) (out 2) kt) := by
  have h := F.c.hdr
  have e := h.eng
  have h8 := (hold_zero h (show (U.par P.hd).kind ≠ .batch by simp [show (U.par P.hd).kind = .keygen from kg])).2.2.2
  have ep' := h.out
  have sh := h.size
  have bh := h.bnd
  have bs := h.bsx
  have bp := h.bpx
  have e288 : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := post_word
  obtain ⟨r1, r3⟩ := F.res
  obtain ⟨sk, bk⟩ := F.c.ks_ok
  have g := old_of h.ok F.sorted (by simp [kg])
  have hz := F.post.out (.inl ⟨kg, by omega⟩)
  have ow := outs_kg kg hz
  have pq := F.plan
  simp only [stepPlan, F.c.rid_eq.1, F.post.cs_eq, kg, cn, Nat.reduceEqDiff, if_false, if_true, Option.some.injEq] at pq
  subst pq
  have L := F.loc
  have si := L.size
  have pe := ents_echo y.1 (show ¬ Spreads U P 23 by simp [Spreads, kg])
  have te : Tests U P cs y.1 ↔ FitAll (ptZ Fields.P) (P.at U).f (P.at U).G (fun j => (y.1.x.com.ents j).p) 0 12 := by
    simp only [Tests, cn, pe, postLen, kg, if_true, fit_p, Nat.reduceEqDiff, false_imp_iff, imp_true_iff, and_true]
  obtain ⟨sd', hs⟩ : ∃ s, s = (valV (P.at U).G y.1.x.com.ents (12, 0)).p := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = form op.E P.out P.share.sec (.tz (rhoOf sd') (cs.getD 22 .nil).sum) := ⟨_, rfl⟩
  have lV : V.Len (0, 2048) := by simp [hV, form, Vec.Len, tab]
  have q0 : V.p = [] := List.length_eq_zero_iff.1 lV.1
  have sm := F.post.sum kg (by omega) (by omega)
  vc_start
  vc_step 2
  obtain rfl : o = word hd 288 + rd res 0 := by omega
  vc_call fits_old O Md.P h.toParams g (by decide) si L.bnd L.small size_zeros (by decide) (rows_echo L (Nat.le_refl _)).1
  obtain ⟨f1, f2, f3⟩ := h_j_fits
  vc_split
  · have b1 : ok = 1 := by simpa using hc
    have s1 : IsV _ 12 (sd'.getD · 0) := (f3 b1).congr fun i hi => by rw [hs]; exact (post_tab _ _ hi).symm
    vc_call st_spec O Md.P s1 (size_slice (by omega)) (by decide)
    vc_call rho_spec O size_zeros s1
    obtain ⟨t1, t2, t3⟩ := h_j_st
    vc_call tz_spec O T (k := P.share.sec) (d := (cs.getD 22 .nil).sum) size_zeros ow.2 bs h_j_rho
    rw [← hV] at h_j_tz
    vc_call pack_spec O Md.q h_j_tz (by rw [size_slice (by omega)]; decide +kernel) (by decide)
    rw [tab_self lV.2] at h_j_pack
    have eb : body V = encZ V.q := by rw [body, q0, encZ_Q]; rfl
    have sz := size_of_toList h_j_pack
    rw [length_encZ, lV.2, show lenZ Fields.q 2048 = 6144 by decide +kernel] at sz
    have h' := (h.resx (size_splice (o := word hd 288 + rd res 0 + 64)) (bs.splice (packed_bnd h_j_pack))).repx
      (size_splice (o := 47144)) (bp.splice t2)
    vc_call say_kg O T (name := .Tz) (s := 1) (v := V) (by simp [kg]) h' g ⟨sk, bk⟩ F.c.pk F.th_at ⟨rfl, trivial, by decide⟩
      lV (by decide) (fun _ => by decide) nofun rfl (eb ▸ put_has h_j_pack (by omega)) ⟨r1, rfl, r3⟩
    obtain ⟨a0, a1, a2, a3, a4⟩ := h_j_say
    simp only [if_true] at a4
    have l24 : (cs ++ [{ y.1.x.com with aux := [rc], word := tieRows op rid sd' }]).length = 24 := by simp [cn]
    vc
    refine ⟨fun n _ c => (c.elim (a3 n (by omega)) (a0 n)).trans (rd_splice_out (by omega)), h'.resx a1 a2, f1.trans (bit_iff te.symm), fun _ => ⟨{ P with
        cs := some (cs ++ [{ y.1.x.com with aux := [rc], word := tieRows op rid sd' }]), th := th, sent := V }, { ent := V },
      tagsFor op U P th .Tz (syms (P.at U).f V), none, _, by
        simp only [Next, kg, cn, pe, ← hs, ← hV, reduceCtorEq, Nat.reduceEqDiff, and_false, false_and, or_self, false_or, if_false, if_true] <;> rfl,
      rfl, rfl, List.length_append, by simp only [l24, ownOf, Spreads, kg, and_self, true_or, if_true]; exact a4,
      ⟨rfl, by simp only [kg, l24]; omega, ?_, ⟨fun _ _ => lV, by simp [kg]⟩,
        fun _ => (hz.stay h size_splice fun n _ _ => rd_splice_out (by omega)).stay h' a1 a3, by simp [kg], fun _ _ _ => ?_,
        fun _ _ _ => ?_, by simp [l24, kg]⟩, nofun⟩⟩
    · have := syms_q (f := (P.at U).f) q0 P.i
      rw [lV.2] at this
      simp only [l24, ownOf, Spreads, postLen, kg, and_self, true_or, if_true, Nat.reduceEqDiff, if_false]; exact this
    · rw [getD_append _ (by omega)]
      exact ⟨(w8_iff.1 sm.1).keep size_splice fun k _ _ => rd_splice_out (by omega), (w4_iff.1 sm.2).keep size_splice fun k _ _ => rd_splice_out (by omega)⟩
    · have es : sdOf U { P with cs := some (cs ++ [{ y.1.x.com with aux := [rc], word := tieRows op rid sd' }]), th := th, sent := V }
          (cs ++ [{ y.1.x.com with aux := [rc], word := tieRows op rid sd' }]) = sd' := by rw [sdOf, getD_end cn]; exact hs.symm
      rw [es, getD_end cn]
      exact ⟨t3.splice (u := 47144) (by omega), rfl⟩
  · have b0 : ¬ ok = 1 := by simpa using hc
    vc
    exact ⟨fun _ _ _ => rfl, h, f1.trans (bit_iff te.symm), fun t => absurd (f1.trans (bit_pos (te.1 t))) b0⟩
end Threshold.JPf
