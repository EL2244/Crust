import MoulinProg.CPPre
/-! The reply to round 14 of a packed batch. -/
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
theorem ckP_round2 (ht : ts.length = 12) : j_ckP.Does O [] [px, sx, res, hd, ks, inp, ix, d] fun r out =>
    PostP R i f v ts x mx hd px sx res r (out 0) (out 1) (out 2) := by
  obtain ⟨o1, o2, o3⟩ := on_more R v i ts x (by omega)
  have ml : (ts ++ [x]).map (·.com) = ts.map (·.com) ++ [x.com] := by simp
  have ll : (ts ++ [x]).length = 13 := by simp [ht]
  unfold PostP
  rw [ml]
  generalize hcs : ts.map (·.com) = cs at G C ml ⊢
  have lc : cs.length = 12 := by rw [← hcs, List.length_map, ht]
  have lc' : (cs ++ [x.com]).length = 13 := by simp [lc]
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
  have es : s = 2 := by omega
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
  rotate_left
  · omega
  vc_call coinP_spec O H.toParams H.ok C0.kind L ((ent_at hp).2 _ (by decide)) (by simp)
  obtain ⟨f1, -, f2, f3⟩ := h_j_coin
  rw [size_zeros, ← hx.2] at f1 f3
  have fy := fun h => IsE.of_isV (X := XP) (IsV.congr (n := 12) (f3 h) (g := fun z => valAt ptP R.D (fun j => (x.com.ents j).p) (0 + z)) fun z _ => by rw [Nat.zero_add])
  have cn : R.pCoin (cs ++ [x.com]) 12 0 = eltAt XP (valAt ptP R.D fun j => (x.com.ents j).p) 0 := by rw [Par.pCoin, getD_last _ _ _ lc]
  have hT := fun _ : Unit => (f1 ▸ bit_eq_one : ok = 1 ↔ _).trans ((testP_iff R cs x.com).2.2.1 lc).symm
  have ok0 : ok ≤ 1 := f1 ▸ bit_le
  clear f1
  vc_split
  · omega
  vc_step 1
  vc_split
  · omega
  vc_step 1
  vc_split
  rotate_left
  · vc
    exact post_mk (But.refl bp) (But.refl bsx) hr ok0 (hT ()) fun h => absurd h hc
  have hok1 := hc
  vc_split
  · omega
  vc_split
  · omega
  vc_split
  rotate_left
  · omega
  have hy : IsE XP y (R.lay (cs ++ [x.com])).γ1 := by show IsE XP y (R.pCoin _ 12 0); rw [cn]; exact fy hok1
  vc_call p3_spec O C0 hγ hς c3 hy fun hi => (C.h1 hi lc).congr fun j _ => by
    rw [layP_more R cs x.com (by omega)]
    show _ + eltAt XP ((cs.getD 11 .nil).sum.p.getD · 0) _ = _ + eltAt XP (((cs ++ [x.com]).getD 11 .nil).sum.p.getD · 0) _
    rw [getD_more _ _ _ (by omega)]
  obtain ⟨b1, w1⟩ := h_j_p3
  have C2 := C0.but b1 fun n hn => .inr hn.1
  vc_call p4_spec O C2 T K hr h0 hm (by omega) hς w1
  obtain ⟨b2, w2, w3⟩ := h_j_p4
  vc
  refine post_mk (But.refl bp) ((b1.mono fun z hz => .inr hz.1).trans (b2.mono fun _ => .inr)) (by omega) ok0 (hT ())
    fun _ => ⟨⟨co, fun _ _ => by omega, fun _ _ => w2, fun _ _ => by omega⟩, ?_⟩
  simp only [Par.sendP, (not_congr List.length_eq_zero_iff).1 (show ¬ (ts ++ [x]).length = 0 by omega), ll, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, ml, o1, o2]
  exact w3
end
end Threshold.JPf
