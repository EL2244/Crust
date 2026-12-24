import MoulinProg.KEngQ
/-! The procedure next of a resharing. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
variable (O : Oracle) {R : Par} {i : Place} {o : Ops} {rid : Y} {vi : View} {key : E2E.Vec} {ky : Key} {hd px sx ks inp ix res rho : Vec}
  {tq : List Reply} {gy : Got} {rc : Nat} {c : Common} {ok : Place → Bool}

attribute [local irreducible] outEnd
set_option maxHeartbeats 400000 in
theorem nextR_spec (hO : Tied O o) (hre : R.kind = .reshare) (hh : HdrK R i hd px sx) (hky : Keys o R i rid vi.s key hd ks) (S : StR R i vi.s tq px sx)
    (ht : tq.length < R.stop i) (h9 : rd hd 9 = tq.length + 2) (L : Located (runPlan R i tq.length rc) gy inp ix) (h1 : res.size = 4)
    (h0 : rd res 0 ≤ 40000) (sr : rho.size = 32) (e1 : c.sum = gy.1.x.com.sum) (e2 : c.ents = gy.1.x.com.ents) {g : Bytes → Word}
    (e3 : c.word = match gy.1.x.com.word with | .salt b => g b | w => w) :
    j_nextR.Does O [] [px, sx, res, hd, ks, rho, inp, ix] fun r out => NextOut (StR R i vi.s) o R i vi key ky tq
      ⟨c, { gy.1.x.prv with ok := ok }⟩ hd ks (rd res 0) r (out 0) (out 1) (out 2) := by
  have up := resh_up hre
  have w := hh.words; have sz := hh.size; have bh := hh.bnd; have ps := places_small up hh.ok hh.toParams
  have hw : Threshold.Num.le (slice hd 288 8).toList 0 8 = word hd 288 := le_slice_zero (Nat.le_refl _)
  have ly := And.intro (show oA R = 47104 by simp [oA, outEnd, kitAt, outP, outQ, hre]) (lay R).2; have nm := resh_nums (i := i) hre
  have si := L.size; have sk := hky.size
  have F : R.Form i tq.length ⟨c, { gy.1.x.prv with ok := ok }⟩ := form_late up (by rw [hre]; exact nofun) L e1 e2 e3
  have old : rd hd 10 < rd hd 7 ↔ i ∈ R.S := by rw [hh.par.2.2.2.2.2.2.1, ← nm.1, ps.2.2.2.2.2.2.1]
  have st : tq.length < 5 ∧ (i ∈ R.S → tq.length < 4) := by rw [nm.2.2.2.2.2.2.2.2.2.1] at ht; split at ht <;> simp_all <;> omega
  generalize hx0 : rd res 0 = x0 at h0 ⊢
  vc_start
  vc_step 4
  vc_call offK_spec O up hh.ok hh.toParams size_zeros
  have g := h_j_offK.get
  have es : s = word hd 288 + x0 := by rw [hs, h_load64.1, hw]
  vc_step 4
  have e48 : (slice sx s 64).size = 64 := size_slice (by omega)
  rw [e48]
  have hz0 := has_zeros (a := sx) (s := s) (by omega)
  have hh' : HdrK R i hd px (splice sx s (Lang.zeros 64)) := hh.kkeep rfl hh.bpx size_splice (hh.bsx.splice (.zeros (by decide))) (Nat.le_refl _)
  have S' := S.keep (sx' := splice sx s (Lang.zeros 64)) .refl (.splice (.inl (by omega)))
  generalize splice sx s (Lang.zeros 64) = a at hz0 hh' S' ⊢
  have r4 : (wr (wr (wr res 1 64) 2 0) 3 0).size = 4 ∧ rd (wr (wr (wr res 1 64) 2 0) 3 0) 1 = 64 ∧ rd (wr (wr (wr res 1 64) 2 0) 3 0) 2 = 0 ∧
    rd (wr (wr (wr res 1 64) 2 0) 3 0) 3 = 0 := by simp [rd_wr, h1]
  generalize wr (wr (wr res 1 64) 2 0) 3 0 = b at r4 ⊢
  have w' := hh'.words; have r41 := r4.1
  have l1 : ∀ x : Reply, (tq ++ [x]).length = tq.length + 1 := fun _ => by simp
  subst es
  vc_split
  · have t0 : tq = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst t0
    vc_call shares_spec O (x := ⟨c, { gy.1.x.prv with ok := ok }⟩) hO up hh' hky h_j_offK L rfl rfl
    vc
    obtain ⟨a1, a2⟩ := h_j_shares
    refine resh_go hre (hh'.kkeep rfl hh'.bpx a1.1 a1.2.1 (Nat.le_refl _)) F (by simp) ⟨fun _ _ => ?_, fun t => by simp at t, fun t => by simp at t⟩
      (resh_quiet (sendR_nil (.inl rfl)) (a1.has hz0 (by simp; omega)) r4 w.2.2.2.2)
    rw [← shP_vw, ← shQ_vw]; exact a2
  vc_split
  · have I : InvR R ((tq ++ [(⟨c, { gy.1.x.prv with ok := ok }⟩ : Reply)]).map (·.com)) (tq.length + 1) px := ⟨fun t => by omega, fun t => by omega⟩
    vc_split
    · have sh := (S'.more (x := ⟨c, { gy.1.x.prv with ok := ok }⟩) (by omega) (fun _ => Agr.refl) (Nat.le_refl _) (Nat.le_refl _) I).shares (by simp)
        (by rw [nm.2.2.2.2.2.2.2.2.2.1, l1]; split <;> omega)
      rw [← shP_vw, ← shQ_vw] at sh
      vc_call resh4_spec O hO hre hh' hky h_j_offK (old.1 hc) (by rw [l1]; omega) sh ⟨by omega, by omega⟩
      vc
      obtain ⟨a1, a2, a3⟩ := h_j_resh4
      have n := sendR_two (R := R) (vi := vi) (key := key) (i := i) (tq := tq ++ [⟨c, { gy.1.x.prv with ok := ok }⟩]) (by rw [l1]; omega)
      refine resh_go hre (hh'.kkeep rfl hh'.bpx a1.1 a1.2.1 (Nat.le_refl _)) F (by omega)
        (S'.more (by omega) (fun _ => a1.agr (lo := oA R) (hi := oX R) (by simp; omega)) (Nat.le_refl _) (Nat.le_refl _) I)
        (resh_wrote (n := 23464) (p := 0) (q := 0) resh_seeds ((sendR_parts (by simp)).trans (by rw [n]; exact List.append_nil _))
          (a1.has hz0 (by simp)) a2 (by rw [n]; exact ⟨Nat.zero_le _, rfl⟩) (by rw [n]; exact Nat.zero_le _) (by simp [rd_wr, r4]) (by omega)
          (by rw [n]; exact ⟨rfl, rfl⟩) (by omega) w.2.2.2.2)
    · vc
      exact resh_go hre hh' F (by omega) (S'.more (by omega) (fun _ => Agr.refl) (Nat.le_refl _) (Nat.le_refl _) I)
        (resh_quiet (sendR_nil (.inr ⟨fun m => hc (old.2 m), by rw [l1]; omega⟩)) hz0 r4 w.2.2.2.2)
  vc_split
  · have t2 : tq.length = 2 := by omega
    obtain ⟨s1, s2, s3, s4⟩ := sum_two hre (t2 ▸ L)
    vc_call kunpackw O s1.1 s2 s4 hh'.bpx (by omega)
    vc_call kunpackq O s1.2 s3 s4 _ size_zeros
    vc_call (fun (u : Vec) (hu : u.size = 7296) => st4_spec O Md.q (s := u) h_j_unpack hu (by decide))
    obtain ⟨b1, b2, b3⟩ := h_j_unpackw
    obtain ⟨c1, c2, c3⟩ := h_j_st4
    have p1 : 31904 + px'.size ≤ (splice px 32 px'_0).size := by rw [size_splice]; omega
    have I : InvR R ((tq ++ [(⟨c, { gy.1.x.prv with ok := ok }⟩ : Reply)]).map (·.com)) (tq.length + 1) (splice (splice px 32 px'_0) 31904 px') := by
      refine ⟨fun _ => ?_, fun t => by omega⟩
      rw [kgetD_last t2.symm]
      show W8 _ 32 3984 c.sum.sec.p ∧ W4 _ 31904 1824 c.sum.sec.q
      rw [e1]
      exact ⟨(Agr.splice (lo := 0) (hi := 31904) (.inl (Nat.le_refl _))).w8 (b3.splice (u := 32) (by omega)) (by omega) (by omega), c3.splice (u := 31904) p1⟩
    have H : HdrK R i hd (splice (splice px 32 px'_0) 31904 px') a :=
      hh'.kkeep (size_splice.trans size_splice) ((hh'.bpx.splice b2).splice c2) rfl hh'.bsx (Nat.le_refl _)
    vc_split
    · have sh := (S'.shares (by omega) ht).a (nm.2.1 ▸ old.1 hc)
      rw [nm.2.2.2.1, nm.2.2.2.2.2.1, ← shP_vw, ← shQ_vw, ← shP_more vi (by omega) [⟨c, { gy.1.x.prv with ok := ok }⟩],
        ← shQ_more vi (by omega) [⟨c, { gy.1.x.prv with ok := ok }⟩]] at sh
      have s16 := (w8_iff.1 sh.1).sub (k := 0) (m := 16) (by omega)
      have s32 := (w4_iff.1 sh.2).sub (k := 0) (m := 32) (by omega)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at s16 s32
      vc_call kld O s16 hh'.bsx (by decide) _ _ _ size_zeros g.2.1 rfl
      vc_call kld4 O s32 hh'.bsx (by decide) _ _ _ size_zeros g.2.2.2.1 rfl
      vc_call entry_spec O hh'.bsx hh'.eng.2.2.2 h_j_ld h_j_ld4 r41 ⟨by omega, by omega⟩
      vc
      obtain ⟨a1, a2, a3, a4⟩ := h_j_entry
      have n := sendR_three (R := R) (vi := vi) (key := key) (i := i) (tq := tq ++ [⟨c, { gy.1.x.prv with ok := ok }⟩]) (by rw [l1]; omega) (old.1 hc)
      refine resh_go hre (H.kkeep rfl H.bpx a1.1 a1.2.1 (Nat.le_refl _)) F (by omega)
        (S'.more (by omega) (fun _ => a1.agr (lo := oA R) (hi := oX R) (by simp; omega)) (Nat.le_refl _) (Nat.le_refl _) I) ?_
      rw [n]
      exact resh_wrote rfl ((encM_parts rfl rfl fun _ => ⟨rfl, rfl⟩).trans (List.nil_append _)) (a1.has hz0 (by simp; omega)) a3 a2
        (by rw [len_row]; omega) a4 (by rw [len_row]) ⟨by simp [tab], by simp [tab]⟩ (by omega) w.2.2.2.2
    · vc
      exact resh_go hre H F (by omega) (S'.more (by omega) (fun _ => Agr.refl) (Nat.le_refl _) (Nat.le_refl _) I)
        (resh_quiet (sendR_nil (.inr ⟨fun m => hc (old.2 m), by rw [l1]; omega⟩)) hz0 r4 w.2.2.2.2)
  vc_split
  · have t3 : tq.length = 3 := by omega
    have sh := S'.shares (by omega) ht
    rw [← shP_vw, ← shQ_vw] at sh
    vc_call resh6_spec O (x := ⟨c, { gy.1.x.prv with ok := ok }⟩) hO hre hh' hky h_j_offK t3 sh (t3 ▸ L) e2 r41 ⟨by omega, by omega⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h_j_resh6
    have lv : v ≤ 1 := a1 ▸ bit_le
    have sa := a3.1
    have I : v = 1 → InvR R ((tq ++ [(⟨c, { gy.1.x.prv with ok := ok }⟩ : Reply)]).map (·.com)) (tq.length + 1) px := fun t => by
      have d := S'.inv.d (by omega)
      have A := a2.agr (lo := 0) (hi := 292896) (by simp)
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · rw [kgetD_snoc (by omega)]
        exact ⟨A.w8 d.1 (by omega) (by omega), A.w4 d.2 (by omega) (by omega)⟩
      · rw [kgetD_last t3.symm]
        exact ⟨(a8 t).1, (a8 t).2.1⟩
    have W := fun (t : v = 1) (u : Vec) (A : Agr sx u 0 8192) (B : Agr sx u (word hd 288) sx.size) (l : List Bytes) =>
      resh_wrote (R := R) (hd := hd) (a := u) (l := l) (x0 := x0) resh_seeds
        ((sendR_parts (by simp)).trans (by rw [sendR_four (by rw [l1]; omega)]; exact List.nil_append _))
        (B.has (a3.has hz0 (by simp; omega)) (by omega) (by simp; omega)) (B.has (a8 t).2.2.2.2 (by omega) (a8 t).2.2.2.2.1)
        (A.has (a8 t).2.2.2.1 (by omega) (by rw [len_ent (a8 t).2.2.1]; omega)) (by rw [len_ent (a8 t).2.2.1]; omega) ⟨a4, a5, a6, a7⟩
        (by rw [len_ent (a8 t).2.2.1]) (a8 t).2.2.1 (by omega) w.2.2.2.2
    vc_step 1
    vc_split
    · vc
      have e0 : (slice sx (rd d 0) (rd d 17 - rd d 0)).size = oE R - oA R := by rw [g.2.1, g.2.2.2.2.2.1, size_slice (by omega)]
      rw [e0, g.2.1]
      refine resh_tested hre (hh'.kkeep a2.1 a2.2.1 (size_splice.trans sa) (a3.2.1.splice (.zeros (by decide))) (Nat.le_refl _)) F a1 (by assumption) fun t => ?_
      rw [if_neg fun e => nm.2.2.2.2.2.2.2.2.2.2.1 e.2 (old.1 hc)]
      exact ⟨S'.more (a' := _) (by omega) (fun e => by rw [nm.2.2.2.2.2.2.2.2.2.1, if_pos (old.1 hc), l1] at e; omega) (Nat.le_refl _) (Nat.le_refl _) (I t),
        W t _ (.splice (.inl (by omega))) (.splice (.inr (by rw [size_zeros]; omega))) _⟩
    · vc
      refine resh_tested hre (hh'.kkeep a2.1 a2.2.1 sa a3.2.1 (Nat.le_refl _)) F a1 (by assumption) fun t => ?_
      rw [if_neg fun e => by have := e.1; rw [nm.2.2.2.2.2.2.2.2.2.1, if_neg fun m => hc (old.2 m), l1] at this; omega]
      exact ⟨S'.more (by omega) (fun _ => a3.agr (lo := oA R) (hi := oX R) (by simp; omega)) (Nat.le_refl _) (Nat.le_refl _) (I t), W t _ .refl .refl _⟩
  · have t4 : tq.length = 4 := by omega
    have ns : i ∉ R.S := fun m => by have := st.2 m; omega
    have iN : i ∈ R.recv true := nm.2.2.1 ▸ (List.mem_append.1 hh.me).resolve_left ns
    have sh := (S'.shares (by omega) ht).b iN
    rw [nm.2.2.2.2.1, nm.2.2.2.2.2.2.1, ← shP_vw, ← shQ_vw] at sh
    vc_call resh7_spec O (c := c) hre hh' (by simpa using t4) (t4 ▸ S'.inv) (t4 ▸ L) e2
    have lv : j_resh7_r ≤ 1 := h_j_resh7 ▸ bit_le
    vc_step 1
    vc_call kmove_spec O (t := 8192) (s := rd d 1) (n := 31744) hh'.bsx hh'.eng.2.2.2 (by omega) (by omega) (by omega)
    obtain ⟨a1, a2⟩ := h_j_kmove
    have sa := a1.1
    vc_call kmove_spec O (t := 39936) (s := rd d 3) (n := 7168) a1.2.1 (by have := hh'.eng.2.2.2; omega) (by omega) (by omega) (by omega)
    obtain ⟨b1, b2⟩ := h_j_kmove
    have sb := b1.1
    vc
    have e0 : (slice sx (rd d 0) (rd d 17 - rd d 0)).size = oE R - oA R := by rw [g.2.1, g.2.2.2.2.2.1, size_slice (by omega)]
    rw [e0, g.2.1]
    refine resh_tested (b := j_resh7_r) hre (hh'.kkeep rfl hh'.bpx (size_splice.trans (sb.trans sa)) (b1.2.1.splice (.zeros (by decide))) (Nat.le_refl _))
      F h_j_resh7 (by omega) fun t => ?_
    have sp : (tq ++ [(⟨c, { gy.1.x.prv with ok := ok }⟩ : Reply)]).length = R.stop i := by rw [nm.2.2.2.2.2.2.2.2.2.1, if_neg ns, l1]; omega
    have d3 := S'.inv.d (by omega); have d4 := S'.inv.coin (by omega)
    rw [if_pos ⟨sp, nm.2.2.2.2.2.2.2.2.2.2.2 ns⟩]
    refine ⟨⟨fun _ e => by omega, fun _ => ?_, fun _ => ?_⟩, OutAt.kkeep ?_ (.splice (lo := 0) (hi := oA R) (.inl (Nat.le_refl _))) (by omega) (Nat.le_refl _),
      fun e => (by rw [hre] at e; cases e), fun _ => ?_⟩
    · rw [kgetD_snoc (by omega)]; exact d3
    · rw [kgetD_snoc (by omega)]; exact d4
    · unfold OutAt Par.out
      rw [if_neg (by rw [hre]; exact nofun), hre, shP_more _ (by omega), shQ_more _ (by omega), nm.2.2.2.2.2.2.2.1, nm.2.2.2.2.2.2.2.2.1]
      have p0 := (w8_iff.1 sh.1).sub (k := 0) (m := 3968) (by omega)
      have q0 := (w4_iff.1 sh.2).sub (k := 0) (m := 1792) (by omega)
      refine ⟨(b1.w (kwd_move p0 (by omega) fun k hk => ?_) (by simp)).congr fun n hn => ?_,
        (kwd_move (a1.w q0 (by simp; omega)) (by omega) fun k hk => ?_).congr fun n hn => ?_⟩
      · rw [a2 k hk, g.2.2.1]; rfl
      · simp [Par.outR, hn]
      · rw [show 8192 + 8 * 3968 = 39936 from rfl, b2 k hk, g.2.2.2.2.1]; rfl
      · simp [Par.outR, hn]
    · rw [kgetD_snoc (by omega)]; exact d3
end Threshold.JPf
