import MoulinProg.CPPre
/-! The reply to round 12 of a packed batch. -/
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
set_option maxRecDepth 4000 in
theorem ckP_round0 (ht : ts.length = 10) : j_ckP.Does O [] [px, sx, res, hd, ks, inp, ix, d] fun r out =>
    PostP R i f v ts x mx hd px sx res r (out 0) (out 1) (out 2) := by
  obtain ⟨o1, o2, o3⟩ := on_more R v i ts x (by omega)
  have ml : (ts ++ [x]).map (·.com) = ts.map (·.com) ++ [x.com] := by simp
  have ll : (ts ++ [x]).length = 11 := by simp [ht]
  unfold PostP
  rw [ml]
  generalize hcs : ts.map (·.com) = cs at G C ml ⊢
  have lc : cs.length = 10 := by rw [← hcs, List.length_map, ht]
  have lc' : (cs ++ [x.com]).length = 11 := by simp [lc]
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
  have es : s = 0 := by omega
  vc_split
  rotate_left
  · omega
  vc_call coinP_spec O H.toParams H.ok C0.kind L (ent_at hp).1 (by simp)
  obtain ⟨c1, -, c2, c3⟩ := h_j_coin
  vc_call fun r h => doesAs O (coinQ_spec O H.toParams H.ok C0.kind L (ent_at hp).1 (r := r) h (by decide)) [108, Fields.q] rfl
  obtain ⟨q1, -, q2, q3⟩ := h_j_coin
  rw [size_zeros, ← hx.2] at c1 c3
  rw [← hx.2] at q1 q3
  have b8 : Bnd (slice c 12 12) (2 ^ 64) := c2.slice.mono (by decide)
  vc_step 2
  have V1 := IsV.of_bnd (p := Fields.P) sz_c c2
  have V2 := IsV.of_bnd (p := Fields.q) sz_gq q2
  vc_call fun s h => st_spec O Md.P (s := s) V1 h (by decide)
  vc_call fun s h => st4_spec O Md.q (s := s) V2 h (by decide)
  obtain ⟨B0, ok0, ok2, CO⟩ := first_coins (g := R.pCoin (cs ++ [x.com]) 10) (gQ := R.pCoinQ (cs ++ [x.com])) (o := f.pc)
    (fun e => by rw [Par.pCoin, getD_last _ _ _ lc]) (by rw [Par.pCoinQ, getD_last _ _ _ lc]) ((testP_iff R cs x.com).1 lc) es bp (by omega)
    c1 c3 q1 q3 h_j_same hok h_j_st h_j_st4
  have hT := fun _ : Unit => ok2.trans (forall_prop_of_true es)
  clear ok2 c1 q1 h_j_same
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
  · vc
    rw [d13]; exact post_mk B0 (But.refl bsx) hr ok0 (hT ()) fun h => absurd h hc
  have hok1 := hc
  vc_split
  rotate_left
  · omega
  obtain ⟨ce, -, co⟩ := CO hok1
  have C1 := C0.pub B0
  vc_call p2_spec O C1 T K hr h0 hm (by omega) (ce.row (k := 0) (by decide)) (ce.row (k := 1) (by decide)) co.2.2
  vc
  rw [d13]
  refine post_mk B0 (h_j_p2.1.mono fun _ => .inr) (by omega) ok0 (hT ()) fun _ => ⟨⟨fun _ => co, fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩, ?_⟩
  simp only [Par.sendP, mt List.length_eq_zero_iff.2 (show ¬ (ts ++ [x]).length = 0 by omega), ll, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, ml, o1, o2]
  exact h_j_p2.2
end
end Threshold.JPf
