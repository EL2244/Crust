import MoulinProg.CPPre
/-! The reply to round 15 of a packed batch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx res d : Vec} {f : OffP} {v : View} {ts : List Reply}
  (hp : R.pk) (H : Hdr R i ep es mx hd px sx) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) (hd' : f.In R.task d)
  (G : LogP R i f (ts.map (·.com)) (R.onS v i ts) (R.onW v i ts) (R.onQ v i ts) hd px sx)
  {o : Ops} (T : Tied O o) {ks inp ix : Vec} {rid : Y} {key : E2E.Vec} {gy : Got} {rc : Nat} {x : Reply}
  (K : Keys o R i rid v.s key hd ks) (h9 : rd hd 9 = ts.length + 2) (L : Located (runPlan R i ts.length rc) gy inp ix)
  (hx : x.com.sum = gy.1.x.com.sum ∧ x.com.ents = gy.1.x.com.ents) (hm : chkMsg R.task.M2 ≤ mx)
  (C : CkP R i f (R.onS v i ts) (R.onW v i ts) (ts.map (·.com)) px sx)
include hp H hr h0 hd' G T K h9 L hx hm C
theorem ckP_round3 (ht : ts.length = 13) : j_ckP.Does O [] [px, sx, res, hd, ks, inp, ix, d] fun r out =>
    PostP R i f v ts x mx hd px sx res r (out 0) (out 1) (out 2) := by
  obtain ⟨o1, o2, o3⟩ := on_more R v i ts x (by omega)
  have ml : (ts ++ [x]).map (·.com) = ts.map (·.com) ++ [x.com] := by simp
  have ll : (ts ++ [x]).length = 14 := by simp [ht]
  unfold PostP
  rw [ml]
  generalize hcs : ts.map (·.com) = cs at G C ml ⊢
  have lc : cs.length = 13 := by rw [← hcs, List.length_map, ht]
  have lc' : (cs ++ [x.com]).length = 14 := by simp [lc]
  have C0 : Cx R i ep es mx hd px sx d f _ _ _ _ := ⟨hp, H, hd', G.more (by omega) x.com⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -, n12, -, -, n15, -, n17, -, -, n20, n21, -⟩ := C0.nums
  obtain ⟨d', -, d1, -, d12, d13, d14, d15, -, -, -, d23, -⟩ := C0.offs
  obtain ⟨-, -, g2⟩ := G.room
  obtain ⟨-, g3, g4⟩ := H.out
  unfold chkPub at g2
  rw [ht] at L
  have bh := H.bnd
  have bsx := H.bsx
  have bp := H.bpx
  have bi := L.bnd
  have si := L.small
  have sk := K.size
  have sz := L.size
  vc_start
  vc_step 3
  have es : s = 3 := by omega
  vc_split
  · omega
  obtain ⟨c1, c2, c3⟩ := C.coin (by omega)
  rw [← coin_more R cs x.com (r := 10) (by omega)] at c1 c3
  rw [← coinQ_more R cs x.com (by omega)] at c2
  vc_call ld_spec O Md.P size_zeros (wd_cut (w8_iff.1 c1) (k := 0) (n := 24) (by omega) (by omega) rfl) bp.slice (by decide)
  vc_call ld4_spec O Md.q size_zeros (wd_cut (w4_iff.1 c2) (k := 0) (n := 32) (by omega) (by omega) rfl) bp.slice (by decide)
  have ce : IsEs c 2 (R.pCoin (cs ++ [x.com]) 10) := h_j_ld.congr fun z _ => by rw [Nat.zero_add]
  have cq : IsE MM.XQ gq (R.pCoinQ (cs ++ [x.com])) := IsV.congr (n := 32) h_j_ld4 fun z _ => by rw [Nat.zero_add]
  have hγ : IsE XP (slice c 0 12) (R.lay (cs ++ [x.com])).γ := ce.row (k := 0) (by decide)
  have hς : IsE XP (slice c 12 12) (R.lay (cs ++ [x.com])).ς := ce.row (k := 1) (by decide)
  have co := fun _ : 10 < (cs ++ [x.com]).length => And.intro c1 (And.intro c2 c3)
  vc_split
  · omega
  vc_step 1
  vc_split
  · omega
  vc_step 1
  vc_split
  · omega
  vc_step 1
  vc_split
  rotate_left
  · omega
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  rotate_left
  · omega
  obtain ⟨-, k2, -⟩ := dealer_iff H.toParams H.ok C0.kind
  obtain ⟨u1, u2⟩ := sum_at hp L
  rw [← hx.1] at u1 u2
  rw [show R.sumLen 13 = (24 * R.task.M2, 0) by simp [Par.sumLen, C0.kind, hp]] at u2
  have i6 := (elts_eq hp H.ok (cs ++ [x.com]) (R.onS v i ts) (R.onW v i ts) (XP.emb (ptP i))).2.2.2.2.2.1
  vc_cut But (Ico f.oc (f.oc + 96 * (2 * R.task.M2 + 1))) sx₀ sx ∧ (i ∈ R.S →
    WE sx f.oc 1 (fun _ => ((R.lay (cs ++ [x.com])).P.h2 0).fn (Par.upE (R.onW v i ts)) (XP.emb (ptP i)) + (R.lay (cs ++ [x.com])).s2 0) ∧
    WE sx (f.oc + 192) (2 * R.task.M2 - 1) fun j =>
      ((R.lay (cs ++ [x.com])).P.h2 (j + 2)).fn (Par.upE (R.onW v i ts)) (XP.emb (ptP i)) + (R.lay (cs ++ [x.com])).s2 (j + 2))
  · vc_split
    · vc_call does4 O (second_spec O bsx n10 (oh := f.oc) (l := x.com.sum.p)
        (we_at (C0.G.b (k2.1 hc)) (k := Packed.Lay.oE R.task + 12 * (2 * R.task.M1 + 4)) (n := 2 * R.task.M2) (by omega)) ⟨n6, n7⟩ (by omega)
        ⟨u1, u2⟩ si)
      vc
      have s2 : ∀ j, (R.lay (cs ++ [x.com])).s2 j = eltAt XP (x.com.sum.p.getD · 0) (12 * (j - 1)) := fun j => by
        show eltAt XP (((cs ++ [x.com]).getD 13 .nil).sum.p.getD · 0) _ = _
        rw [getD_last _ _ _ lc]
      refine ⟨h_j_second.1, fun _ => ⟨h_j_second.2.1.congr fun _ _ => ?_, h_j_second.2.2.congr fun j hj => ?_⟩⟩
      · have := i6 0 (by omega)
        rw [if_pos rfl] at this
        rw [this, s2]; rfl
      · have := i6 (j + 1) (by omega)
        rw [if_neg (by omega)] at this
        rw [this, s2, show Packed.Lay.oE R.task + 12 * (2 * R.task.M1 + 4 + (j + 1)) = Packed.Lay.oE R.task + 12 * (2 * R.task.M1 + 4) + 12 * (j + 1) by omega]
        rfl
    · vc
      exact ⟨But.refl bsx, fun hi => absurd (k2.2 hi) hc⟩
  obtain ⟨b1, w1⟩ := hcut
  have C2 := C0.but b1 fun n hn => .inr hn.1
  vc_call elt_spec O C2.H hr h0 (fun hi => (we_one (C2.G.b (C2.sub hi)) (k := Packed.Lay.oE R.task + 12 * 3) (by omega)).at (by omega)) C0.kind
  obtain ⟨b2, w2⟩ := h_j_elt
  vc
  have B2 : But (fun n => n < 8192 ∨ Ico f.oc (f.oc + 96 * (2 * R.task.M2 + 1)) n ∨ word hd 288 ≤ n) _ _ :=
    (b1.mono fun z hz => .inr (.inl hz)).trans (b2.mono fun z hz => hz.imp id .inr)
  refine post_mk (But.refl bp) (B2.mono fun z hz => by unfold Ico at hz; omega) (by omega) (Nat.le_refl _) ⟨fun _ => (testP_iff R cs x.com).2.1 (by omega), fun _ => rfl⟩
    fun _ => ⟨⟨co, fun _ _ => by omega, fun _ _ => (Vecs.more R i cs x.com (by omega) (C.vec (by omega) (by omega))).but C0 B2 fun z z1 z2 c => by unfold Ico at c; omega,
      fun hi _ => ⟨(w1 hi).1.but b2 fun z _ _ => by omega, (w1 hi).2.but b2 fun z _ _ => by omega⟩⟩, ?_⟩
  rw [send_elt R v i _ (n := 14) (e := 3) ll (.inr ⟨rfl, rfl⟩), o2]
  exact w2
end
end Threshold.JPf
