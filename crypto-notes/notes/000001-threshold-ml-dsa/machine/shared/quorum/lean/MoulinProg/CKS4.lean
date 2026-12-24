import MoulinProg.CKPre
/-! Reply number k + 4 of a key generation or a plain batch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
set_option maxRecDepth 4000
theorem ck_s4 {R : Par} {i : Place} {ep es mx : Nat} {hd px sx res d : Vec} {f : OffK} {v : View} {ts : List Reply}
    (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (H : Hdr R i ep es mx hd px sx) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) (hd' : f.In R d)
    (G : LogK R i f (R.shP v i ts) (R.shQ v i ts) (R.log ((ts.map (·.com)).take R.k)) hd px sx) {o : Ops} (T : Tied O o) {ks inp ix : Vec} {rid : Y}
    {key : E2E.Vec} {w : Got} {rc : Nat} {x : Reply} (K : Keys o R i rid v.s key hd ks) (ht : ts.length = R.k + 4) (h9 : rd hd 9 = ts.length + 2)
    (L : Located (runPlan R i ts.length rc) w inp ix) (hx : x.com.sum = w.1.x.com.sum ∧ x.com.ents = w.1.x.com.ents)
    (hm : chkMsg R.M2 ≤ mx) (C : CkK R i f (R.shP v i ts) (ts.map (·.com)) px sx) :
    j_ckK.Does O [] [px, sx, res, hd, ks, inp, ix, d] fun r out => PostK R i f v ts x mx hd px sx res r (out 0) (out 1) (out 2) := by
  obtain ⟨sd, ⟨d7, d8, d10⟩, ⟨w0, w1, w2, w4, w5, w6⟩, ⟨f2, k9, k15⟩, kk, ⟨g, ro, en, e40, ou, p40⟩, dl⟩ := preK hk hp H hd' G
  have sh := H.size; have bh := H.bnd; have sk := K.size; have si := L.size
  have l1 : ((ts ++ [x]).map (·.com)).length = ts.length + 1 := by simp
  have tt := (testAt k9 hx.2 ht).2.2.2.1 rfl
  obtain ⟨l0, -, -, -, -, eL, -, cA, -, c2, c4, -⟩ := more v i x (by omega : R.k ≤ ts.length) k9
  have G' : LogK R i f (R.shP v i ts) (R.shQ v i ts) (R.log (((ts ++ [x]).map (·.com)).take R.k)) hd px sx := by rw [eL]; exact G
  have co := coinsK (x := x) k9 C (by omega)
  vc_start
  vc
  vc_call rowk_spec O hk hp H hd' G rfl size_zeros
  obtain ⟨-, -, -, -, n4, -⟩ := h_j_rowk
  vc_split
  all_goals try (exfalso; omega)
  vc_call ld_spec O Md.P size_zeros (WE.one (co.1.cast d8)) H.bpx.slice (by decide)
  have e1 := isE_iff.2 h_j_ld
  vc_call ld4_spec O Md.q size_zeros (c_wdcut co.2 (by rw [d8]) rfl) H.bpx.slice (by decide)
  have e2 : IsE MM.XQ gq (R.coinQ ((ts ++ [x]).map (·.com))) := by rw [IsE, dimQk]; exact h_j_ld4
  vc_split
  all_goals try (exfalso; omega)
  vc_call (coinP_spec O H.toParams H.ok hk L (planK2 hk hp k9 (by omega)) (by simp)).at _ (by rfl)
  obtain ⟨t, -, by', v1⟩ := h_j_coin
  rw [size_zeros] at t v1
  have b0 := (of_bit t).1
  have ey : IsE XP y (eltAt XP (fun z => nat (rd y z)) 0) := coinE (by rw [dimP]; exact IsV.of_bnd sz_y by')
  vc_split
  all_goals try (exfalso; omega)
  vc_call (off_spec O ey (m := R.M2) (by omega)).at _ (by rw [d10])
  vc_step 1
  obtain ⟨b, y1, y0⟩ := of_bit (p := FitAll ptP R.f R.D (fun j => (w.1.x.com.ents j).p) 0 12 ∧
      ∀ j, 1 ≤ j → j ≤ R.M2 → eltAt XP (valAt ptP R.D fun j => (w.1.x.com.ents j).p) 0 ≠ natE j) (b := ok) (by
    rw [hok, h_j_off, t, c_andbit]
    refine bit_congr (and_congr_right fun c => ?_)
    rw [elt_isV (l := 0) ((v1 (t.trans (bit_pos c))).congr fun _ _ => by rw [Nat.zero_add]) (by decide)])
  vc_split
  all_goals try (exfalso; omega)
  vc
  all_goals try (exfalso; omega)
  · vc_call k6_spec O hk hp H hr h0 hd' G' e1 e2
      (coinNow k9 (ts := ts) (x := x) (r := R.k + 4) (by omega) ht.symm hx.2 (v1 (t.trans (bit_pos (y1 (by omega)).1)))) (fun hi => by
        dsimp only
        rw [eL, cA R.k (by omega), cA (R.k + 2) (by omega), c2 (by omega), c4 (by omega)]
        exact ⟨C.vec hi (by omega) (by omega), C.h2 hi (by omega)⟩)
    vc
    exact .go (leaves_sx H.bpx h_j_k6.1) (by omega) (tt.2 (y1 (by omega))) ⟨fun _ => co, fun _ _ => by omega, fun _ _ _ => by omega, fun _ _ => by omega⟩
      (by rw [gateAt k9 ht]; exact h_j_k6.2)
  · exact .stop (leaves_sx H.bpx (But.refl H.bsx)) hr (by omega) fun c => y0 (by omega) (tt.1 c)
end Threshold.JPf
