import MoulinProg.CKPre
/-! Reply number k + 0 of a key generation or a plain batch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
set_option maxRecDepth 4000
theorem ck_s0 {R : Par} {i : Place} {ep es mx : Nat} {hd px sx res d : Vec} {f : OffK} {v : View} {ts : List Reply}
    (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (H : Hdr R i ep es mx hd px sx) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) (hd' : f.In R d)
    (G : LogK R i f (R.shP v i ts) (R.shQ v i ts) (R.log ((ts.map (·.com)).take R.k)) hd px sx) {o : Ops} (T : Tied O o) {ks inp ix : Vec} {rid : Y}
    {key : E2E.Vec} {w : Got} {rc : Nat} {x : Reply} (K : Keys o R i rid v.s key hd ks) (ht : ts.length = R.k + 0) (h9 : rd hd 9 = ts.length + 2)
    (L : Located (runPlan R i ts.length rc) w inp ix) (hx : x.com.sum = w.1.x.com.sum ∧ x.com.ents = w.1.x.com.ents)
    (hm : chkMsg R.M2 ≤ mx) (C : CkK R i f (R.shP v i ts) (ts.map (·.com)) px sx) :
    j_ckK.Does O [] [px, sx, res, hd, ks, inp, ix, d] fun r out => PostK R i f v ts x mx hd px sx res r (out 0) (out 1) (out 2) := by
  obtain ⟨sd, ⟨d7, d8, d10⟩, ⟨w0, w1, w2, w4, w5, w6⟩, ⟨f2, k9, k15⟩, kk, ⟨g, ro, en, e40, ou, p40⟩, dl⟩ := preK hk hp H hd' G
  have sh := H.size; have bh := H.bnd; have sk := K.size; have si := L.size
  have l1 : ((ts ++ [x]).map (·.com)).length = ts.length + 1 := by simp
  have tt := (testAt k9 hx.2 ht).1 rfl
  vc_start
  vc
  vc_call rowk_spec O hk hp H hd' G rfl size_zeros
  obtain ⟨-, -, -, -, n4, -⟩ := h_j_rowk
  vc_split
  all_goals try (exfalso; omega)
  vc_call (coinP_spec O H.toParams H.ok hk L (planK0 hk hp k9 (by omega)) (by simp)).at _ (by rfl)
  obtain ⟨t1, -, b1, v1⟩ := h_j_coin
  vc_call (coinQ_spec O H.toParams H.ok hk L (planK0 hk hp k9 (by omega)) size_zeros (by decide)).at _ (by rfl)
  obtain ⟨t2, -, b2, v2⟩ := h_j_coin
  rw [size_zeros] at t1 v1
  have u1 := (of_bit t1).1; have u2 := (of_bit t2).1
  vc_step 1
  obtain ⟨b, y1, y0⟩ := of_bit (hok.trans (by rw [t1, t2, c_andbit]))
  vc_call st_spec O Md.P (IsV.of_bnd sz_gam b1) (size_slice (by omega)) (by decide)
  vc_call st4_spec O Md.q (IsV.of_bnd sz_gq b2) (size_slice (by first | omega | (rw [size_splice]; omega))) (by decide)
  have LV : ∀ {sx'}, But (Out f.oc) sx sx' → Leaves f.oc f.pc px sx (splice (splice px (rd d 8) px'_0) (rd d 8 + 96) px') sx' :=
    leaves ⟨by rw [size_splice, size_splice], (H.bpx.splice h_j_st.2.1).splice h_j_st4.2.1, fun z hz => by
      unfold chkPub at hz
      rw [rd_splice_out (by omega), rd_splice_out (by omega)]⟩
  have co : ok = 1 → IsE XP gam (R.coinAt ((ts ++ [x]).map (·.com)) R.k) ∧
      WE (splice (splice px (rd d 8) px'_0) (rd d 8 + 96) px') f.pc 1 (fun _ => R.coinAt ((ts ++ [x]).map (·.com)) R.k) ∧
      W4 (splice (splice px (rd d 8) px'_0) (rd d 8 + 96) px') (f.pc + 96) 32 (MM.XQ.coord (R.coinQ ((ts ++ [x]).map (·.com)))) := fun c => by
    have e1 := coinNow k9 (ts := ts) (x := x) (r := R.k) (by omega) (by omega) hx.2 (v1 (t1.trans (bit_pos (y1 c).1)))
    have e2 : IsE MM.XQ gq (R.coinQ ((ts ++ [x]).map (·.com))) := by
      unfold Par.coinQ
      rw [show R.k = ts.length by omega, (more v i x (by omega : R.k ≤ ts.length) k9).2.2.2.2.2.2.1, hx.2]
      exact coinE (by rw [dimQk]; exact v2 (t2.trans (bit_pos (y1 c).2)))
    rw [d8]
    exact ⟨e1, (WE.put (Wd.elt e1 dimP.symm h_j_st.2.2) sz_px'_0 (by omega)).keep size_splice fun z _ _ => rd_splice_out (by omega),
      Wd.splice (Wd.elt e2 dimQk.symm h_j_st4.2.2) (by rw [size_splice]; omega)⟩
  iterate 3 (vc_split; (all_goals try (exfalso; omega)); vc)
  all_goals try (exfalso; omega)
  · vc_call nilK O H hr h0 G
    vc
    have hi := dl.1 (by omega)
    exact .go (LV h_j_list.1) (by omega) (tt.2 (y1 (by omega))) ⟨fun _ => (co (by omega)).2, fun c => absurd c hi, fun c => absurd c hi, fun c => absurd c hi⟩
      (by rw [quietK k9 (by omega) (.inl hi) (by omega)]; exact h_j_list.2)
  · have hi := dl.2 (by omega)
    vc_call k2_spec O hk hp H hr h0 G T K hm hi (r := ts.length + 1 + 2) (by omega) (by omega) hd' (co (by omega)).1
    vc
    exact .go (LV h_j_k2.1) (by omega) (tt.2 (y1 (by omega))) ⟨fun _ => (co (by omega)).2, fun _ _ => by omega, fun _ _ _ => by omega, fun _ _ => by omega⟩
      (by rw [(sendAt k9 hi ht).1 rfl]; exact h_j_k2.2)
  · exact .stop (LV (But.refl H.bsx)) hr (by omega) fun c => y0 (by omega) (tt.1 c)
end Threshold.JPf
