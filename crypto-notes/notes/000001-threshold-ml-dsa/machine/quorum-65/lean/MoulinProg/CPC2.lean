import MoulinProg.CPC
/-! Round 15. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem in2_true (m : Nat) (a b : EP → EP) (v) (γ p : EP) (j : Nat) : Packed.Prog.in2 (trueFold m) a b v γ ((trueFold m).e2 (if j = 0 then 0 else j + 1)) p =
    thru m (ext0 (a p) ((trueFold m).f1 (Packed.ent1 v p) γ)) (pt2 j) * thru m (ext0 (b p) ((trueFold m).f1 (Packed.ent2 v p) γ)) (pt2 j) := by
  rw [Packed.Prog.in2, Packed.Fold.lst, Packed.Fold.lst, Packed.Fold.f2, Packed.Fold.f2, thru, thru]; rfl
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx d : Vec} {f : OffP} {cs : List Common} {a b : Nat → FP} {u : Nat → Fq}
  (C : Cx R i ep es mx hd px sx d f cs a b u)
include C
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
  have sg2 : sg.size = 12 := hς.1
  have keep : ∀ sx', But (fun z => Ico f.oc (f.oc + 96 * (2 * R.task.M2)) z ∨ word hd 288 ≤ z) sx sx' → Vecs R i f a b cs sx' := fun sx' k => by
    have e : ∀ {o n g}, WE sx o n g → vAt f.oc R.task.M2 ≤ o → o + 96 * n ≤ word hd 288 → WE sx' o n g := fun w h1 h2 =>
      w.but k fun z z1 z2 c => by unfold Ico at c; omega
    exact ⟨e V.1 (by omega) (by omega), e V.2.1 (by omega) (by omega), fun hi =>
      ⟨e (V.2.2 hi).1 (by omega) (by omega), e (V.2.2 hi).2.1 (by omega) (by omega), e (V.2.2 hi).2.2 (by omega) (by omega)⟩⟩
  obtain ⟨V1, V2, V3⟩ := V
  generalize hX : ext0 ((R.lay cs).P.x0.fn (Par.upE a) (XP.emb (ptP i))) _ = X1 at V1
  generalize hY : ext0 ((R.lay cs).P.y0.fn (Par.upE a) (XP.emb (ptP i))) _ = Y1 at V2
  generalize hX' : ext0 ((R.lay cs).P.x0'.fn (Par.upE b) (XP.emb (ptP i))) _ = X2 at V3
  generalize hY' : ext0 ((R.lay cs).P.y0'.fn (Par.upE b) (XP.emb (ptP i))) _ = Y2 at V3
  have Z0 : ∀ j, 242 < j → j ≤ R.task.M2 → X2 j = 0 ∧ Y2 j = 0 := fun j h1 h2 => by
    have F := second_f1 C.hp C.H.ok i cs a b (R.lay cs).γ1 (j - 1) (by omega)
    dsimp only at F
    rw [if_neg (by omega), if_neg (by omega)] at F
    rw [← hX', ← hY', ext0, ext0, if_neg (by omega), if_neg (by omega)]
    exact F
  vc_start
  vc_step 2
  vc_call does4 O (fold2_spec O size_zeros ⟨n6, n7⟩ V1 V2 bs n10 (Nat.le_refl _) fun j h1 h2 => by omega)
  vc_call lsig_spec O C.hp C.H.ok C.H.toParams cs size_zeros hς
  have e16 : 12 * (2 * R.task.M2) = 24 * m := by omega
  have w1 := h_j_fold2.2.slice (k := 0) (m := 2 * R.task.M2) (by omega)
  rw [e16, Nat.mul_zero] at w1
  vc_call does1 O (terma_spec O bs n10 (to := f.oc) w1 h_j_lsig (by omega))
  have C1 := C.but h_j_terma.1 fun n hn => .inr hn.1
  vc_cut But (Ico f.oc (f.oc + 96 * (2 * R.task.M2))) sx_0 sx ∧ WE sx f.oc (2 * R.task.M2) fun j =>
      (R.lay cs).P.Lsig (fun j => XP.emb (ptP j)) R.places (R.lay cs).ς i * (thru R.task.M2 X1 (pt2 (0 + j)) * thru R.task.M2 Y1 (pt2 (0 + j))) +
      XP.emb (R.wt ptP i) * (thru R.task.M2 X2 (pt2 (0 + j)) * thru R.task.M2 Y2 (pt2 (0 + j)) -
        eltAt XP b (Packed.Lay.oE R.task + 12 * (2 * R.task.M1 + 4) + 12 * j))
  · vc_split
    · have hi := C.sub (k1.1 hc)
      have z1 := C1.H.eng.2.2.1
      vc_call does4 O (fold2_spec O sz_h ⟨n6, n7⟩ ((V3 hi).1.ico h_j_terma.1 (by omega)) ((V3 hi).2.1.ico h_j_terma.1 (by omega)) C1.H.bsx C1.H.eng.2.2.2
        n2 Z0)
      vc_call wtD_spec O C
      have w2 := h_j_fold2.2.slice (k := 0) (m := 2 * R.task.M2) (by omega)
      rw [e16, Nat.mul_zero] at w2
      have w3 := we_at (C1.G.b hi) (k := Packed.Lay.oE R.task + 12 * (2 * R.task.M1 + 4)) (n := 2 * R.task.M2) (by omega)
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
    show Packed.Lay.oE R.task + 12 * (2 * R.task.M1 + 4 + j) = Packed.Lay.oE R.task + 12 * (2 * R.task.M1 + 4) + 12 * j by omega, lay_fold, in2_true, in2_true]
end
end Threshold.JPf
