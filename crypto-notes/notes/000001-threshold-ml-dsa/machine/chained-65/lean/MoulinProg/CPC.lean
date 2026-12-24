import MoulinProg.CPB
/-! The vectors after the first fold, and round 15. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem we_one {sx : Vec} {o N k : Nat} {f : Nat → FP} (h : W8 sx o N f) (hk : k + 8 ≤ N) : WE sx (o + 8 * k) 1 fun _ => eltAt XP f k :=
  (we_at h (n := 1) hk).congr fun j hj => by rw [show j = 0 by omega]; rfl
theorem WE.ico {a b : Vec} {o n lo hi : Nat} {f} (h : WE a o n f) (k : But (Ico lo hi) a b) (e : o + 64 * n ≤ lo ∨ hi ≤ o) : WE b o n f :=
  h.but k fun z h1 h2 c => by unfold Ico at c; omega
theorem WE.ico2 {a b : Vec} {o n lo hi lo' hi' : Nat} {f} (h : WE a o n f) (k : But (fun z => Ico lo hi z ∨ Ico lo' hi' z) a b)
    (e : o + 64 * n ≤ lo ∨ hi ≤ o) (e' : o + 64 * n ≤ lo' ∨ hi' ≤ o) : WE b o n f :=
  h.but k fun z h1 h2 c => by unfold Ico at c; omega
theorem WE.ext0 {a : Vec} {o o' m : Nat} {e : EP} {g} (h : WE a o 1 fun _ => e) (h' : WE a o' m g) (eo : o' = o + 64) : WE a o (m + 1) (ext0 e g) := by
  subst eo
  rw [Nat.add_comm m 1]
  exact (h.congr fun j hj => by rw [show j = 0 by omega]; rfl).join (h'.congr fun j _ => by rw [JPf.ext0, if_neg (by omega), Nat.add_sub_cancel_left])
theorem RowsE.put {a b : Vec} {n f} (h : IsEs b n f) (ha : 8 * n ≤ a.size) : RowsE (splice a 0 b) n f :=
  ⟨by rw [size_splice]; exact ha, fun z hz => by
    have := h.1
    rw [rd_splice_in (by omega) (by omega) (by omega)]; exact h.2 z hz⟩
theorem But.ico {a b : Vec} {lo hi x : Nat} (h : But (Ico lo hi) a b) (e : x ≤ lo) : But (x ≤ ·) a b := h.mono fun z hz => Nat.le_trans e hz.1
theorem But.in {a b : Vec} {lo hi x y : Nat} (h : But (Ico lo hi) a b) (e : x ≤ lo ∧ hi ≤ y) : But (Ico x y) a b :=
  h.mono fun z hz => by unfold Ico at *; omega
theorem But.in2 {a b : Vec} {lo hi lo' hi' x y : Nat} (h : But (fun z => Ico lo hi z ∨ Ico lo' hi' z) a b) (e : x ≤ lo ∧ hi ≤ y ∧ x ≤ lo' ∧ hi' ≤ y) :
    But (Ico x y) a b := h.mono fun z hz => by unfold Ico at *; omega
theorem zeroWE {a c : Vec} (ba : Bnd a 256) (o n : Nat) (h : o + 64 * n ≤ a.size) (x l : Nat) (e : x = o) (el : l = 64 * n) (hc : x + l ≤ c.size) :
    Code.bzero.Does O [] [slice c x l] fun _ out => But (Ico o (o + 64 * n)) a (splice a x (out 0)) ∧ WE (splice a x (out 0)) o n fun _ => 0 := by
  subst e el
  refine (Code.bzero.spec O _).mono fun _ _ e => ?_
  rw [e, size_slice hc]
  have b := But.splice (o := x) (s := zeros (64 * n)) ba (Bnd.zeros (by decide)) (by rw [size_zeros]; exact h)
  rw [size_zeros] at b
  refine ⟨b, Wd.congr (p := Fields.P) (Wd.zeros (fun k h1 h2 => ?_) (by rw [size_splice]; omega)) fun z _ =>
    (XP.coord_zero _ (by rw [dimP]; omega)).symm⟩
  rw [rd_splice_in h1 (by rw [size_zeros]; omega) (by omega), rd_zeros]
theorem WE.pad {a : Vec} {o o' m : Nat} {f g : Nat → EP} (h : WE a o 242 f) (h' : WE a o' (m - 242) fun _ => 0) (e : o' = o + 64 * 242) (hm : 242 ≤ m)
    (k : ∀ p, p < m → g p = if p < 242 then f p else 0) : WE a o m g := by
  subst e
  rw [show m = 242 + (m - 242) by omega]
  exact (h.congr fun p hp => by rw [k p (by omega), if_pos hp]).join (h'.congr fun p hp => by rw [k _ (by omega), if_neg (by omega)])
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx d : Vec} {f : OffP} {cs : List Common} {a b : Nat → FP} {u : Nat → Fq}
  (C : Cx R i ep es mx hd px sx d f cs a b u)
/-- The vectors and the claim after the first fold. -/
def Vecs (R : Par) (i : Place) (f : OffP) (a b : Nat → FP) (cs : List Common) (sx : Vec) : Prop :=
  let L := R.lay cs; let x := XP.emb (ptP i); let A := Par.upE a; let B := Par.upE b; let lg := L.P.log A B
  let m := R.task.M2; let v := vAt f.oc m
  WE sx v (m + 1) (ext0 (L.P.x0.fn A x) (L.Φ.f1 (Packed.ent1 (lg.first L.γ L.ς) x) L.γ1)) ∧
  WE sx (v + 64 * (m + 1)) (m + 1) (ext0 (L.P.y0.fn A x) (L.Φ.f1 (Packed.ent2 (lg.first L.γ L.ς) x) L.γ1)) ∧
  (i ∈ R.S → WE sx (v + 128 * (m + 1)) (m + 1) (ext0 (L.P.x0'.fn B x) (L.Φ.f1 (Packed.ent1 (lg.second L.γ) x) L.γ1)) ∧
    WE sx (v + 192 * (m + 1)) (m + 1) (ext0 (L.P.y0'.fn B x) (L.Φ.f1 (Packed.ent2 (lg.second L.γ) x) L.γ1)) ∧
    WE sx (v + 256 * (m + 1)) 1 fun _ => L.Φ.z1 (lg.target L.γ L.ς x) (fun j => (L.P.h1 j).fn B x + L.s1 j) L.γ1)
include C
set_option maxRecDepth 4000 in
theorem p3_spec {gam sg y : Vec} (hγ : IsE XP gam (R.lay cs).γ) (hς : IsE XP sg (R.lay cs).ς) (hz : (R.lay cs).ς ≠ 0) (hy : IsE XP y (R.lay cs).γ1)
    (h1 : i ∈ R.S → WE sx (f.oc + 64) (2 * R.task.M1 - 2) fun j => ((R.lay cs).P.h1 (j + 1)).fn (Par.upE b) (XP.emb (ptP i)) + (R.lay cs).s1 (j + 1)) :
    j_p3.Does O [] [sx, hd, gam, sg, y, d] fun _ out => But (Ico f.oc (word hd 288)) sx (out 0) ∧ Vecs R i f a b cs (out 0) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24⟩ := C.nums
  obtain ⟨d', d0, d1, -, d12, -, d14, d15, d20, -, -, d23, -⟩ := C.offs
  obtain ⟨-, k2, -⟩ := dealer_iff C.H.toParams C.H.ok C.kind
  obtain ⟨i1, i2, i3, i4, -⟩ := elts_eq C.hp C.H.ok cs a b (XP.emb (ptP i))
  have bh := C.H.bnd
  have bs := C.H.bsx
  have sg1 : gam.size = 8 := hγ.1
  have sg2 : sg.size = 8 := hς.1
  have sg3 : y.size = 8 := hy.1
  unfold Vecs
  dsimp only
  rw [i1, i2, i3, i4, n20, C.rows.1, C.rows.2]
  vc_start
  vc_step 3
  have em : R.task.M2 = m := by omega
  have ev : f.oc + 64 * (2 * R.task.M1 + 2 * R.task.M2 + 2) = v := by omega
  rw [ev]
  vc_call rowp_spec O C.hp C.H.ok C.H.toParams cs C.hd' C.G bs n10 rfl size_zeros hγ hς hz
  vc_call pts_spec O size_zeros
  vc_call lagr_spec O (n := 972) (full := 0) (by rw [size_zeros]) (.inl ⟨rfl, rfl⟩) h_j_pts hy
  have L := h_j_lagr.rows
  have sl := h_j_lagr.1
  have em1 : (rowP R i cs a).m = R.task.M2 := rfl
  have em2 : (rowQ R cs b).m = 242 := rfl
  vc_call eval1_spec O h_j_rowp hγ sl L (ox := v + 64) (oy := v + 64 * (m + 2)) (by omega)
  obtain ⟨b1, x1, y1⟩ := h_j_eval1
  rw [em1] at b1 x1 y1
  have C1 := C.but b1 fun n hn => by unfold Ico at hn; omega
  have z1 := b1.size
  vc_call does2 O (cmove_spec O b1.bnd (by omega) (to := v) (we_one C1.G.a (k := R.task.n0 - 24) (by omega)) (by omega))
  obtain ⟨b2, x2⟩ := h_j_cmove
  have C2 := C1.but b2 fun n hn => by unfold Ico at hn; omega
  have z2 := b2.size
  vc_call does2 O (cmove_spec O b2.bnd (by omega) (to := v + 64 * (R.task.M2 + 1)) (we_one C2.G.a (k := R.task.n0 - 16) (by omega)) (by omega))
  obtain ⟨b3, y2⟩ := h_j_cmove
  have C3 := C2.but b3 fun n hn => by unfold Ico at hn; omega
  have z3 := b3.size
  have X1 := ((x2.ico b3 (by omega)).ext0 ((x1.ico b2 (by omega)).ico b3 (by omega)) rfl)
  have Y1 := (y2.ext0 ((y1.ico b2 (by omega)).ico b3 (by omega)) (by omega))
  have B3 : But (Ico v (word hd 288)) _ _ := ((b1.in2 (by omega)).trans (b2.in (by omega))).trans (b3.in (by omega))
  vc_split
  · have hi := k2.1 hc
    vc_call rowq_spec O C.hp C.H.ok C.H.toParams cs C.hd' C3.G b3.bnd (by omega) hi rfl sz_tl
    vc_call eval1_spec O h_j_rowq.1 hγ sl L (ox := v + 64 * (2 * m + 3)) (oy := v + 64 * (3 * m + 4)) (by omega)
    obtain ⟨b4, x4, y4⟩ := h_j_eval1
    rw [em2] at b4 x4 y4
    have z40 := b4.size
    vc_call zeroWE O b4.bnd (v + 64 * (2 * m + 245)) (R.task.M2 - 242) (by omega)
    obtain ⟨ba, wa⟩ := h_bzero
    have za := ba.size
    vc_call zeroWE O ba.bnd (v + 64 * (3 * m + 246)) (R.task.M2 - 242) (by omega)
    obtain ⟨bb, wb⟩ := h_bzero
    have F := second_f1 C.hp C.H.ok i cs a b (R.lay cs).γ1
    have x4 := ((x4.ico ba (by omega)).ico bb (by omega)).pad (wa.ico bb (by omega)) (by omega) n2 fun p hp => (F p hp).1
    have y4 := ((y4.ico ba (by omega)).ico bb (by omega)).pad wb (by omega) n2 fun p hp => (F p hp).2
    have b4 : But (Ico (v + 64 * (2 * m + 3)) (v + 64 * (4 * m + 4))) _ _ := ((b4.in2 (by omega)).trans (ba.in (by omega))).trans (bb.in (by omega))
    clear F wa wb
    have C4 := C3.but b4 fun n hn => by unfold Ico at hn; omega
    have z4 := b4.size
    vc_call does2 O (cmove_spec O b4.bnd (by omega) (to := v + 128 * (R.task.M2 + 1))
      (we_one (C4.G.b hi) (k := Packed.Lay.oE R.task + 8 * (2 * R.task.M1 + 2)) (by omega)) (by omega))
    obtain ⟨b5, x5⟩ := h_j_cmove
    have C5 := C4.but b5 fun n hn => by unfold Ico at hn; omega
    have z5 := b5.size
    vc_call does2 O (cmove_spec O b5.bnd (by omega) (to := v + 192 * (R.task.M2 + 1))
      (we_one (C5.G.b hi) (k := Packed.Lay.oE R.task + 8 * (2 * R.task.M1 + 3)) (by omega)) (by omega))
    obtain ⟨b6, y6⟩ := h_j_cmove
    have C6 := C5.but b6 fun n hn => by unfold Ico at hn; omega
    have z6 := b6.size
    have B6 : But (Ico v (word hd 288)) _ _ := ((B3.trans (b4.in (by omega))).trans (b5.in (by omega))).trans (b6.in (by omega))
    vc_call target_spec O C.hp C.H.ok C.H.toParams cs C.hd' C6.G b6.bnd (by omega) hi size_zeros hγ hς
    vc_call does2 O (claim1_spec O b6.bnd (by omega) (m := R.task.M2) (oh := f.oc) (oz := v + 256 * (R.task.M2 + 1))
      (v := fun j => ((R.lay cs).P.h1 j).fn (Par.upE b) (XP.emb (ptP i)) + (R.lay cs).s1 j) h_j_target hy h_j_pts
      ((show 2 * R.task.M1 - 2 = 1942 by omega) ▸ (h1 hi).ico B6 (by omega)) (by omega))
    obtain ⟨b7, -, z7⟩ := h_j_claim1
    vc
    refine ⟨(B6.in (by omega)).trans (b7.in2 (by omega)), (((X1.ico b4 ?_).ico b5 ?_).ico b6 ?_).ico2 b7 ?_ ?_,
      (((Y1.ico b4 ?_).ico b5 ?_).ico b6 ?_).ico2 b7 ?_ ?_, fun _ => ⟨?_, ?_, z7⟩⟩ <;> try omega
    · exact ((x5.ico b6 (by omega)).ext0 ((x4.ico b5 (by omega)).ico b6 (by omega)) (by omega)).ico2 b7 (by omega) (by omega)
    · exact (y6.ext0 ((y4.ico b5 (by omega)).ico b6 (by omega)) (by omega)).ico2 b7 (by omega) (by omega)
  · vc
    exact ⟨B3.in (by omega), X1, Y1, fun hi => absurd (k2.2 hi) hc⟩
set_option maxRecDepth 4000 in
theorem p4_spec {o : Ops} (T : Tied O o) {res ks : Vec} {rid : Y} {s : Strm} {key : E2E.Vec}
    (hk : Keys o R i rid s key hd ks) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) (hmx : chkMsg R.task.M2 ≤ mx)
    {sg : Vec} (h9 : rd hd 9 = 14) (hς : IsE XP sg (R.lay cs).ς) (V : Vecs R i f a b cs sx) :
    j_p4.Does O [] [sx, res, hd, ks, sg, d] fun _ out => But (f.oc ≤ ·) sx (out 0) ∧ Vecs R i f a b cs (out 0) ∧
      let L := R.lay cs; let x := XP.emb (ptP i); let lg := L.P.log (Par.upE a) (Par.upE b)
      Wrote { sum := ⟨addPad s.p (.show 15) R.places i ((0 :: tab (2 * R.task.M2 - 1) (· + 2)).flatMap fun j =>
        R.foldTerm cs i (Packed.Prog.in2 L.Φ (L.P.x0.fn (Par.upE a)) (L.P.y0.fn (Par.upE a)) (lg.first L.γ L.ς) L.γ1 (L.Φ.e2 j) x)
          (Packed.Prog.in2 L.Φ (L.P.x0'.fn (Par.upE b)) (L.P.y0'.fn (Par.upE b)) (lg.second L.γ) L.γ1 (L.Φ.e2 j) x)
          ((L.P.h2 j).fn (Par.upE b) x)), []⟩ } [] (rd res 0) mx hd (out 0) (out 1) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24⟩ := C.nums
  obtain ⟨d0, -, d1, -, d12, -, d14, d15, -, -, -, d23, -⟩ := C.offs
  obtain ⟨k1, -⟩ := dealer_iff C.H.toParams C.H.ok C.kind
  have i3 := (elts_eq C.hp C.H.ok cs a b (XP.emb (ptP i))).2.2.2.2.2.1
  have bh := C.H.bnd
  have bs := C.H.bsx
  have sk := hk.size
  have sg2 : sg.size = 8 := hς.1
  have keep : ∀ sx', But (fun z => Ico f.oc (f.oc + 64 * (2 * R.task.M2)) z ∨ word hd 288 ≤ z) sx sx' → Vecs R i f a b cs sx' := fun sx' k => by
    have e : ∀ {o n g}, WE sx o n g → vAt f.oc R.task.M2 ≤ o → o + 64 * n ≤ word hd 288 → WE sx' o n g := fun w h1 h2 =>
      w.but k fun z z1 z2 c => by unfold Ico at c; omega
    exact ⟨e V.1 (by omega) (by omega), e V.2.1 (by omega) (by omega), fun hi =>
      ⟨e (V.2.2 hi).1 (by omega) (by omega), e (V.2.2 hi).2.1 (by omega) (by omega), e (V.2.2 hi).2.2 (by omega) (by omega)⟩⟩
  obtain ⟨V1, V2, V3⟩ := V
  generalize hX : ext0 ((R.lay cs).P.x0.fn (Par.upE a) (XP.emb (ptP i))) _ = X1 at V1
  generalize hY : ext0 ((R.lay cs).P.y0.fn (Par.upE a) (XP.emb (ptP i))) _ = Y1 at V2
  generalize hX' : ext0 ((R.lay cs).P.x0'.fn (Par.upE b) (XP.emb (ptP i))) _ = X2 at V3
  generalize hY' : ext0 ((R.lay cs).P.y0'.fn (Par.upE b) (XP.emb (ptP i))) _ = Y2 at V3
  vc_start
  vc_step 2
  vc_call does3 O (fold2_spec O size_zeros ⟨n6, n7⟩ V1 V2 bs n10)
  vc_call lsig_spec O C.hp C.H.ok C.H.toParams cs size_zeros hς
  have e16 : 8 * (2 * R.task.M2) = 16 * m := by omega
  have w1 := h_j_fold2.2.slice (k := 0) (m := 2 * R.task.M2) (by omega)
  rw [e16, Nat.mul_zero] at w1
  vc_call does1 O (terma_spec O bs n10 (to := f.oc) w1 h_j_lsig (by omega))
  have C1 := C.but h_j_terma.1 fun n hn => .inr hn.1
  vc_cut But (Ico f.oc (f.oc + 64 * (2 * R.task.M2))) sx_0 sx ∧ WE sx f.oc (2 * R.task.M2) fun j =>
      (R.lay cs).P.Lsig (fun j => XP.emb (ptP j)) R.places (R.lay cs).ς i * (thru R.task.M2 X1 (pt2 (0 + j)) * thru R.task.M2 Y1 (pt2 (0 + j))) +
      XP.emb (R.wt ptP i) * (thru R.task.M2 X2 (pt2 (0 + j)) * thru R.task.M2 Y2 (pt2 (0 + j)) -
        eltAt XP b (Packed.Lay.oE R.task + 8 * (2 * R.task.M1 + 4) + 8 * j))
  · vc_split
    · have hi := C.sub (k1.1 hc)
      have z1 := C1.H.eng.2.2.1
      vc_call does3 O (fold2_spec O sz_h ⟨n6, n7⟩ ((V3 hi).1.ico h_j_terma.1 (by omega)) ((V3 hi).2.1.ico h_j_terma.1 (by omega)) C1.H.bsx C1.H.eng.2.2.2)
      vc_call wtD_spec O C
      have w2 := h_j_fold2.2.slice (k := 0) (m := 2 * R.task.M2) (by omega)
      rw [e16, Nat.mul_zero] at w2
      have w3 := we_at (C1.G.b hi) (k := Packed.Lay.oE R.task + 8 * (2 * R.task.M1 + 4)) (n := 2 * R.task.M2) (by omega)
      vc_call does42 O (termb_spec O C1.H.bsx C1.H.eng.2.2.2 (to := f.oc) w2 w3 h_j_wt ⟨by omega, by omega⟩ (.inr ⟨rfl, h_j_terma.2⟩))
      vc
      exact ⟨h_j_terma.1.trans h_j_termb.1, h_j_termb.2⟩
    · vc
      exact ⟨h_j_terma.1, h_j_terma.2.congr fun j _ => term_eq _ _ _ _ (by
        rw [wt_zero fun c => hc (k1.2 c)]; exact XP.hom.zero)⟩
  have C2 := C.but hcut.1 fun n hn => .inr hn.1
  vc_call does3 O (C2.sum O T hk hr h0 (r := 15) (by omega) hcut.2 (by omega) hmx)
  vc
  refine ⟨(hcut.1.ico (Nat.le_refl _)).trans h_j_sum.1, keep _ ((hcut.1.mono fun z hz => .inl hz).trans h_j_sum.2.1), ?_⟩
  have e : ∀ g : Nat → List FP, (0 :: tab (2 * R.task.M2 - 1) (· + 2)).flatMap g =
      (List.range (2 * R.task.M2)).flatMap fun j => g (if j = 0 then 0 else j + 1) := fun g => by
    obtain ⟨n, hn⟩ : ∃ n, 2 * R.task.M2 = n + 1 := ⟨2 * R.task.M2 - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, tab, List.flatMap_map, List.flatMap_map]
    rfl
  dsimp only
  rw [e]
  refine cast (congrArg (fun l => Wrote { sum := ⟨addPad s.p (.show 15) R.places i l, []⟩ } [] (rd res_0 0) mx hd sx res) ?_) h_j_sum.2.2
  refine Basics.flatMap_congr fun j hj => ?_
  rw [Par.foldTerm, i3 j (List.mem_range.1 hj), Nat.zero_add, ← hX, ← hY, ← hX', ← hY',
    show Packed.Lay.oE R.task + 8 * (2 * R.task.M1 + 4 + j) = Packed.Lay.oE R.task + 8 * (2 * R.task.M1 + 4) + 8 * j by omega]
  rfl
end
end Threshold.JPf
