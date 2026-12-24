import MoulinProg.CKPre
/-! Reply number k + 1 of a key generation or a plain batch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
set_option maxRecDepth 4000
theorem ck_s1 {R : Par} {i : Place} {ep es mx : Nat} {hd px sx res d : Vec} {f : OffK} {v : View} {ts : List Reply}
    (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (H : Hdr R i ep es mx hd px sx) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) (hd' : f.In R d)
    (G : LogK R i f (R.shP v i ts) (R.shQ v i ts) (R.log ((ts.map (·.com)).take R.k)) hd px sx) {o : Ops} (T : Tied O o) {ks inp ix : Vec} {rid : Y}
    {key : E2E.Vec} {w : Got} {rc : Nat} {x : Reply} (K : Keys o R i rid v.s key hd ks) (ht : ts.length = R.k + 1) (h9 : rd hd 9 = ts.length + 2)
    (L : Located (runPlan R i ts.length rc) w inp ix) (hx : x.com.sum = w.1.x.com.sum ∧ x.com.ents = w.1.x.com.ents)
    (hm : chkMsg R.M2 ≤ mx) (C : CkK R i f (R.shP v i ts) (ts.map (·.com)) px sx) :
    j_ckK.Does O [] [px, sx, res, hd, ks, inp, ix, d] fun r out => PostK R i f v ts x mx hd px sx res r (out 0) (out 1) (out 2) := by
  obtain ⟨sd, ⟨d7, d8, d10⟩, ⟨w0, w1, w2, w4, w5, w6⟩, ⟨f2, k9, k15⟩, kk, ⟨g, ro, en, e40, ou, p40⟩, dl⟩ := preK hk hp H hd' G
  have sh := H.size; have bh := H.bnd; have sk := K.size; have si := L.size
  have l1 : ((ts ++ [x]).map (·.com)).length = ts.length + 1 := by simp
  have tt := (testAt k9 hx.2 ht).2.1 (.inl rfl)
  have top : ∀ {a b : Vec}, But (fun n => n < 8192 ∨ word hd 288 ≤ n) a b → But (Out f.oc) a b := fun h => h.mono fun k h => by unfold Out; omega
  have lo : 8192 ≤ f.a := G.low.1
  obtain ⟨sa, sl1, sl3⟩ := sumAt hk hp k9 L (by omega)
  rw [← hx.1] at sa sl1 sl3
  have gB := (more v i x (by omega : R.k ≤ ts.length) k9).2.2.2.2.2.2.1
  obtain ⟨u1, u2⟩ := c_hascut sa (sl1 ht)
  replace sl1 := sl1 ht
  have sm := L.small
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
  iterate 3 (vc_split; (all_goals try (exfalso; omega)); vc)
  all_goals try (exfalso; omega)
  · vc_call nilK O H hr h0 G
    vc
    have hi := dl.1 (by omega)
    exact .go (leaves_sx H.bpx h_j_list.1) (by omega) tt ⟨fun _ => co, fun c => absurd c hi, fun c => absurd c hi, fun c => absurd c hi⟩
      (by rw [quietK k9 (by omega) (.inl hi) (by omega)]; exact h_j_list.2)
  · have hi := dl.2 (by omega)
    vc_call (masked_spec O H.bsx e40 (k := 0) (l := x.com.sum.p) (to := f.oc + 96) (eltsK hk hp H.ok G hi 3 (1944 - 2) (by omega)) (by omega)
      (by rw [size_slice (by omega)]) ⟨u2, by omega⟩).at _ (by simp only [List.cons.injEq, and_true, true_and]; omega)
    have B := h_j_masked.1.icok (oc := f.oc) (by omega)
    vc_call (elt_spec O (H.but B) hr h0 (fun _ => (eltsK hk hp H.ok (G.out (px' := px) B) hi 1 1 (by omega)).pick) hk).at _ (by rw [n4])
    vc
    refine .go (leaves_sx H.bpx (B.trans (top h_j_elt.1))) (by omega) tt ⟨fun _ => co, fun _ _ => ?_, fun _ _ _ => by omega, fun _ _ => by omega⟩
      (by rw [(sendAt k9 hi ht).2.1 rfl]; have k := h_j_elt.2; rw [if_pos hi] at k; exact k)
    rw [← ht, gB]
    exact (h_j_masked.2.butk h_j_elt.1 fun k _ _ => by show ¬ (_ ∨ _); omega).congr fun j _ => by rw [Nat.zero_add]; rfl
end Threshold.JPf
