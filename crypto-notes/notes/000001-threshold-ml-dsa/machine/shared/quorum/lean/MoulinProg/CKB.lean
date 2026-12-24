import MoulinProg.CKA
import MoulinProg.CFold1
import MoulinProg.CFold2
/-! Steps 2 to 4 of the check at a dealer. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
set_option maxRecDepth 4000
def Out (oc n : Nat) : Prop := n < 8192 ∨ oc ≤ n
section
variable {a b : Vec} {o n : Nat} {f : Nat → EP}
theorem WE.butk {p} (h : WE a o n f) (B : But p a b) (e : ∀ k, o ≤ k → k < o + 96 * n → ¬ p k) : WE b o n f := h.keep B.size fun k h1 h2 => B.same k (e k h1 h2)
theorem WE.off {lo hi} (h : WE a o n f) (B : But (Ico lo hi) a b) (e : o + 96 * n ≤ lo ∨ hi ≤ o) : WE b o n f := h.butk B fun k _ _ => by unfold Ico; omega
theorem WE.off2 {lo hi lo' hi'} (h : WE a o n f) (B : But (fun z => Ico lo hi z ∨ Ico lo' hi' z) a b) (e : o + 96 * n ≤ lo ∨ hi ≤ o)
    (e' : o + 96 * n ≤ lo' ∨ hi' ≤ o) : WE b o n f := h.butk B fun k _ _ => by simp only [Ico]; omega
theorem WE.cast {o'} (h : WE a o n f) (e : o' = o) : WE a o' n f := e ▸ h
theorem WE.one {e : EP} (h : WE a o 1 fun _ => e) : Wd 8 (slice a o 96) 0 12 (XP.coord e) := h.row (k := 0) (by decide)
theorem WE.pick (h : WE a o 1 f) : WE a o 1 fun _ => f 0 := h.congr fun j hj => by rw [show j = 0 by omega]
theorem WE.ext0k {x o'} (h0 : WE a o 1 fun _ => x) (h1 : WE a o' n f) (e : o' = o + 96) : WE a o (n + 1) (ext0 x f) := by
  rw [Nat.add_comm n]
  exact WE.join (h0.congr fun j hj => by rw [show j = 0 by omega]; rfl) ((h1.cast (by omega)).congr fun j _ => by
    rw [JPf.ext0, if_neg (by omega), Nat.add_sub_cancel_left])
theorem But.icok {lo hi oc} (h : But (Ico lo hi) a b) (e : oc ≤ lo) : But (Out oc) a b := h.mono fun k h => by unfold Ico at h; unfold Out; omega
theorem But.ico2 {lo hi lo' hi' oc} (h : But (fun z => Ico lo hi z ∨ Ico lo' hi' z) a b) (e : oc ≤ lo ∧ oc ≤ lo') : But (Out oc) a b :=
  h.mono fun k h => by simp only [Ico] at h; unfold Out; omega
theorem But.put {s : Vec} (ha : Bnd a 256) (hs : Bnd s 256) (z : s.size = n) (h : o + n ≤ a.size) : But (Ico o (o + n)) a (Lang.splice a o s) :=
  z ▸ But.splice ha hs (z ▸ h)
theorem RowsE.head (h : IsEs b n f) (hs : 12 * n ≤ a.size) : RowsE (splice a 0 b) n f :=
  ⟨by rw [size_splice]; exact hs, fun z hz => by rw [rd_splice_in (by omega) (by rw [h.1]; omega) (by omega)]; exact h.2 z hz⟩
theorem RowsE.cut (h : RowsE a n f) (k m : Nat) {l} (e : o = 12 * k) (e' : l = 12 * m) (hk : k + m ≤ n) : IsEs (Lang.slice a o l) m fun j => f (k + j) :=
  e ▸ e' ▸ h.slice hk
theorem c_wdcut {p : Nat} [FermatPrime p] {s u l} {g : Nat → Zp p} (h : Wd s a o n g) (e : u = o) (e' : l = s * n) : Wd s (Lang.slice a u l) 0 n g := by
  subst e e'
  have := h.slice (u := u) (l := s * n) (Nat.le_refl _) (Nat.le_refl _) h.1
  rwa [Nat.sub_self] at this
theorem isE_zero (h : n = 12) : IsE XP (zeros n) 0 :=
  isE_iff.2 ⟨by rw [size_zeros, h], fun k hk => by rw [rd_zeros, XP.coord_zero _ (by rw [dimP]; exact hk)]; rfl⟩
end
theorem LogK.out {R i f s u lg hd px sx px' sx'} (h : LogK R i f s u lg hd px sx) (B : But (Out f.oc) sx sx') : LogK R i f s u lg hd px' sx' :=
  h.but B.size fun n _ _ => B.same n (by unfold Out; omega)
theorem wtK {R : Par} {i hd} (H : Params R i hd) (ok : R.Ok) (hk : R.kind ≠ .reshare) :
    j_wt.Does O [2 * rd hd 3 + 1, 16291530649] [hd] fun r _ => r = (sc Fields.P * R.wt ptP i).val := by
  obtain ⟨-, -, e, -, l, nd, lt⟩ := dealer_iff H ok hk
  have := ok.S_len
  have b : 2 * R.f + 1 ≤ R.places.length := by rw [Par.places, List.length_append]; omega
  refine ((wt_spec O Md.P H b (by omega) nd (distinct_pt Md.P (nd.sublist (List.take_sublist ..)) (.inl fun j hj => lt j (List.mem_of_mem_take hj)))).at _
    (by rw [H.par.2.2.1])).mono fun r _ h => ?_
  rw [h, e]; rfl
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx res d ks gam : Vec} {f : OffK} {s : Val → FP} {u : Val → Fq} {cs : List Common} {o : Ops}
  {rid : Y} {st : Strm} {key : E2E.Vec} {r : Nat} {γ : EP} (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (H : Hdr R i ep es mx hd px sx) (hr : res.size = 4)
  (h0 : rd res 0 ≤ 40000) (G : LogK R i f s u (R.log cs) hd px sx) (T : Tied O o) (KK : Keys o R i rid st key hd ks)
  (hmx : chkMsg R.M2 ≤ mx) (hi : i ∈ R.D) (h9 : rd hd 9 + 1 = r) (h8 : r < 256)
include hk hp H hr h0 G T KK hmx hi h9 h8
theorem sumK {n : Nat} {F : Nat → EP} (hF : WE sx f.oc n F) (hn : n ≤ 1944 + 2 * R.M2) :
    j_sum.Does O [f.oc, 12 * n, 2 * R.f + 1] [sx, res, hd, ks] fun _ out => But (fun z => Ico f.oc (f.oc + 96 * n) z ∨ word hd 288 ≤ z) sx (out 0) ∧
      Wrote { sum := ⟨addPad st.p (.show r) R.D i ((List.range n).flatMap fun j => coords XP (F j)), []⟩ } [] (rd res 0) mx hd (out 0) (out 1) := by
  obtain ⟨-, -, e, -⟩ := dealer_iff H.toParams H.ok hk
  obtain ⟨-, -, -, a4, -⟩ := sizesK hk hp H.ok
  have := H.ok.S_len
  have hu : 8192 ≤ f.oc ∧ f.oc + 8 * (12 * n) ≤ word hd 288 := by
    have l := G.low.1; have g := G.high.1; have ro := G.room.1
    unfold chkSec at ro
    exact ⟨Nat.le_trans l (Nat.le_trans (Nat.le_add_right _ _) g), Nat.le_trans (by omega) ro⟩
  unfold chkMsg at hmx
  refine (sum_spec O H hr h0 T KK h9 (by rw [Par.places, List.length_append]; omega) (fun j hj ne => ?_) hF hu
    (by unfold lenP; omega) h8).mono fun _ out h => ?_
  · rw [partners, if_pos (.inl hi)]
    exact List.mem_filter.2 ⟨List.mem_of_mem_take hj, by simpa using ne⟩
  · rw [flat_coords, ← e, show 96 * n = 8 * (12 * n) by omega]; exact h
variable (hd' : f.In R d) (hγ : IsE XP gam γ)
include hd' hγ
theorem k2_spec : j_k2.Does O [] [sx, res, hd, ks, gam, d] fun _ out => But (Out f.oc) sx (out 0) ∧
    Wrote { sum := ⟨addPad st.p (.show r) R.D i (R.pts1.flatMap fun e => coords XP (XP.emb (R.wt ptP i) * R.layout.term1 (R.log cs) γ e s)), []⟩ } []
      (rd res 0) mx hd (out 0) (out 1) := by
  obtain ⟨sd, ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩, ⟨w0, w1, w2, w3, w4, w5, w6⟩, c1, -, f3, f1, f2, -⟩ := numK hk hp H.ok H.toParams hd'
  have sh := H.size; have sk := KK.size; have sg := (isE_iff.1 hγ).1; have g := G.high; have ro := G.room; have en := H.eng
  have oe : 8192 ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
  unfold chkSec at ro
  vc_start
  vc_call rowk_spec O hk hp H hd' G rfl size_zeros
  obtain ⟨n0, n1, n2, n3, n4, row⟩ := h_j_rowk
  vc_call fold1_spec O (row hi _ size_zeros) size_zeros hγ
  vc_step 1
  vc_call wtK O H.toParams H.ok hk
  vc_call (termb_spec O H.bsx en.2.2.2 (n := 1944 - 2) (to := f.oc) (u := fun _ => 0)
    (h_j_fold1.2.cut 1 _ rfl (by omega) (by omega)) (eltsK hk hp H.ok G hi 3 _ (by omega)) h_j_wt (by omega)
    (.inl ⟨rfl, fun _ => rfl⟩)).at _ (by rw [d7, n4])
  have B := h_j_termb.1.icok (Nat.le_refl _)
  vc_call (sumK O hk hp (H.but B) hr h0 (G.out B) T KK hmx hi h9 h8 h_j_termb.2 (by omega)).at _ (by simp only [List.cons.injEq, and_true, true_and]; omega)
  vc
  refine ⟨B.trans (h_j_sum.1.mono fun k h => by simp only [Ico] at h; unfold Out; omega), ?_⟩
  rw [terms1_eq hk hp H.ok s, funext (xv_eq hk hp H.ok cs s γ), funext (yv_eq hk hp H.ok cs s)]
  have z : ∀ x : EP, 0 + x = x := fun x => by grind
  have k := h_j_sum.2
  simp only [z] at k
  exact k
theorem k4_spec {y : Vec} {γ' : EP} {c : Common} (hy : IsE XP y γ')
    (hH : WE sx (f.oc + 96) (1944 - 2) fun j => R.layout.elt (3 + j) s + sumE c j) :
    let L := R.layout; let lg := R.log cs; let v := vAt f.oc R.M2
    j_k4.Does O [] [sx, res, hd, ks, gam, y, d] fun _ out => But (Out f.oc) sx (out 0) ∧
      (WE (out 0) v (R.M2 + 1) (ext0 (L.elt L.ex0 s) fun p => L.fold1 (L.xv lg γ s) p γ') ∧
       WE (out 0) (v + 96 * (R.M2 + 1)) (R.M2 + 1) (ext0 (L.elt L.ey0 s) fun p => L.fold1 (L.yv lg s) p γ') ∧
       WE (out 0) (v + 384 * (R.M2 + 1)) 1 fun _ => (trueFold R.M2).z1 γ (L.z0 lg γ s) (fun j => L.elt (2 + j) s + sumE c (j - 1)) γ') ∧
      Wrote { sum := ⟨addPad st.p (.show r) R.D i (R.pts2.flatMap fun ε => coords XP (XP.emb (R.wt ptP i) * L.term2 lg γ γ' ε s)), []⟩ } []
        (rd res 0) mx hd (out 0) (out 1) := by
  intro L lg V
  obtain ⟨sd, ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩, ⟨w0, w1, w2, w3, w4, w5, w6⟩, c1, kd, f3, f1, f2, -⟩ := numK hk hp H.ok H.toParams hd'
  have sh := H.size; have sk := KK.size; have sg := (isE_iff.1 hγ).1; have sy := (isE_iff.1 hy).1; have g := G.high; have ro := G.room; have en := H.eng
  have oe : 8192 ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
  have eV : V = f.oc + 96 * (1944 + 2 * R.M2 + 2) := rfl
  have nr : nrel R < 2 ^ 30 := by omega
  clear kd
  have z0 : ∀ x : EP, 0 + x = x := fun x => by grind
  unfold chkSec at ro
  vc_start
  vc_call rowk_spec O hk hp H hd' G rfl size_zeros
  obtain ⟨n0, n1, n2, n3, n4, row⟩ := h_j_rowk
  vc_step 3
  obtain rfl : R.M2 = m := by omega
  obtain rfl : V = v := by omega
  vc_call pts_spec O size_zeros
  vc_call lagr_spec O (n := 972) (full := 0) size_zeros (.inl ⟨rfl, rfl⟩) h_j_pts hy
  vc_call eval1_spec O (row hi _ size_zeros) hγ h_j_lagr.1 h_j_lagr.rows
    (by show _ + 96 * R.M2 ≤ _ ∧ _ + 96 * R.M2 ≤ _; omega)
  obtain ⟨b1, X1, Y1⟩ := h_j_eval1
  replace X1 : WE _ _ R.M2 fun p => L.fold1 (L.xv lg γ s) p γ' := X1.congr fun p _ => by
    rw [(fold1_eq hk hp H.ok _ _ _).2, funext (xv_eq hk hp H.ok cs s γ)]; rfl
  replace Y1 : WE _ _ R.M2 fun p => L.fold1 (L.yv lg s) p γ' := Y1.congr fun p _ => by
    rw [(fold1_eq hk hp H.ok _ _ _).2, funext (yv_eq hk hp H.ok cs s)]; rfl
  replace b1 : But (fun n => Ico (V + 96) (V + 96 + 96 * R.M2) n ∨ Ico (V + 96 * (R.M2 + 2)) (V + 96 * (R.M2 + 2) + 96 * R.M2) n) _ _ := b1
  have B1 := b1.ico2 (oc := f.oc) (by omega)
  have z1 := B1.size
  vc_call ld_spec O Md.P size_zeros (WE.one ((eltsK hk hp H.ok (G.out (px' := px) B1) hi (1944 + 1) 1 (by omega)).pick.cast (by omega)))
    B1.bnd.slice (by decide)
  vc_call st_spec O Md.P h_j_ld (size_slice (by omega)) (by decide)
  have b2 := But.put (o := V) B1.bnd h_j_st.2.1 h_j_st.1 (by omega)
  have X0 := WE.put (o := V) h_j_st.2.2 h_j_st.1 (by omega : V + 96 ≤ sx.size)
  have B2 := B1.trans (b2.icok (by omega))
  have z2 := B2.size
  vc_call ld_spec O Md.P sz_z (WE.one ((eltsK hk hp H.ok (G.out (px' := px) B1) hi (1944 + 2) 1 (by omega)).pick.cast (by omega)))
    B1.bnd.slice (by decide)
  vc_call st_spec O Md.P h_j_ld (size_slice (by omega)) (by decide)
  have b3 := But.put (o := V + 96 * (R.M2 + 1)) B2.bnd h_j_st.2.1 h_j_st.1 (by omega)
  have Y0 := WE.put (o := V + 96 * (R.M2 + 1)) h_j_st.2.2 h_j_st.1 (by omega : _ ≤ (splice sx V sx'_0).size)
  have B3 := B2.trans (b3.icok (by omega))
  have z3 := B3.size
  have X := WE.ext0k (X0.off b3 (by omega)) ((X1.off b2 (by omega)).off b3 (by omega)) rfl
  have Y := WE.ext0k Y0 ((Y1.off b2 (by omega)).off b3 (by omega)) (by omega)
  have H3 := ((hH.off2 b1 (by omega) (by omega)).off b2 (by omega)).off b3 (by omega)
  vc_step 1
  vc_call (combw_spec O Md.P extOk_P (isE_zero (by omega)) hγ (.inl rfl) (n := nrel R) (by rw [size_slice (by omega), n3])
    (c_wdcut ((G.out (px' := px) B1).z hi) d6 (by rw [n3])) B1.bnd.slice (by decide) (by omega)).at _ rfl
  have Z : IsE XP z (L.z0 lg γ s) := by
    have e : ∀ lg : Log Val FP, L.z0 lg γ s = lsum (List.range lg.R) fun t => γ ^ (t + 1) * XP.emb (zOf lg s t) := fun _ => rfl
    rw [e, (shapeK hk hp H.ok cs).1]
    have k := h_j_combw
    simp only [z0, Nat.zero_add] at k
    exact k
  vc_call (claim1_spec O B3.bnd (by omega) (m := R.M2) (oz := V + 384 * (R.M2 + 1)) (v := fun j => L.elt (2 + j) s + sumE c (j - 1)) Z hγ hy h_j_pts
    (H3.congr fun j _ => by rw [show 2 + (j + 1) = 3 + j by omega]; rfl) (by omega)).at _ (by rw [d7])
  obtain ⟨b4, -, Z4⟩ := h_j_claim1
  have B4 := B3.trans (b4.ico2 (by omega))
  have z4 := B4.size
  replace X := X.off2 b4 (by omega) (by omega)
  replace Y := Y.off2 b4 (by omega) (by omega)
  vc_call fold2_spec O size_zeros ⟨w5, w6⟩ X Y B4.bnd (by omega) (Nat.le_refl _) fun j h1 h2 => by omega
  vc_call wtK O H.toParams H.ok hk
  vc_call (termb_spec O B4.bnd (by omega) (n := 2 * R.M2) (to := f.oc) (u := fun _ => 0) (h_j_fold2.2.cut 0 _ rfl (by omega) (by omega))
    (eltsK hk hp H.ok (G.out (px' := px) B4) hi (1944 + 3) _ (by omega)) h_j_wt (by omega) (.inl ⟨rfl, fun _ => rfl⟩)).at _
    (by simp only [List.cons.injEq, and_true, true_and]; omega)
  have b5 := h_j_termb.1
  have B5 := B4.trans (b5.icok (Nat.le_refl _))
  vc_call (sumK O hk hp (H.but B5) hr h0 (G.out B5) T KK hmx hi h9 h8 h_j_termb.2 (by omega)).at _ (by simp only [List.cons.injEq, and_true, true_and]; omega)
  vc
  have b6 := h_j_sum.1
  refine ⟨B5.trans (b6.mono fun k h => by simp only [Ico] at h; unfold Out; omega),
    ⟨(X.off b5 (by omega)).butk b6 fun k _ _ => by simp only [Ico]; omega, (Y.off b5 (by omega)).butk b6 fun k _ _ => by simp only [Ico]; omega,
      (Z4.off b5 (by omega)).butk b6 fun k _ _ => by simp only [Ico]; omega⟩, ?_⟩
  rw [terms2_eq hk hp H.ok s]
  have k := h_j_sum.2
  simp only [z0, Nat.zero_add] at k
  exact k
end
end Threshold.JPf
