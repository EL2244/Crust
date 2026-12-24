import MoulinProg.CKB
/-! Step 6 of the check and its tests. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
set_option maxRecDepth 4000
theorem RowsE.nilk {a : Vec} {F} : RowsE a 0 F := ⟨Nat.zero_le _, nofun⟩
theorem RowsE.push {a b : Vec} {n o : Nat} {F} (h : RowsE a n F) (hb : IsE XP b (F n)) (e : o = 12 * n) (hs : 12 * (n + 1) ≤ a.size) :
    RowsE (splice a o b) (n + 1) F := ⟨by rw [size_splice]; exact hs, fun z hz => by
  obtain ⟨sb, hv⟩ := isE_iff.1 hb
  by_cases c : z < 12 * n
  · rw [rd_splice_out (by omega)]; exact h.2 z c
  · rw [rd_splice_in (by omega) (by omega) (by omega), hv _ (by omega), show z / 12 = n by omega, show z % 12 = z - o by omega]⟩
theorem list_rows {a : Vec} {n F l} (h : RowsE a n F) (hs : a.size = 12 * n) (e : l = (List.range n).flatMap fun j => coords XP (F j)) :
    IsV a l.length (l.getD · 0) := by
  rw [e, flat_coords]
  have z : (tab (12 * n) fun z => XP.coord (F (z / 12)) (z % 12)).length = 12 * n := by simp [tab]
  rw [z]
  exact ⟨hs, fun k hk => by rw [h.2 k hk]; simp [tab, hk]⟩
theorem isE_list {p : Nat} [FermatPrime p] {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E} {a : Vec} {e : E} (h : IsE X a e) :
    IsV a (coords X e).length ((coords X e).getD · 0) := by
  rw [show (coords X e).length = X.dim by simp [coords, tab]]; exact IsE.coords.1 h
theorem dimQk : MM.XQ.dim = 32 := spec_fields.2.1.1
theorem len_coordsP (e : EP) : (coords XP e).length = 12 := by simp [coords, tab, dimP]
theorem len_coordsQ (e : EQ) : (coords MM.XQ e).length = 32 := by simp [coords, tab, dimQk]
theorem five {a0 a1 a2 a3 a4 : Vec} {e0 e1 e2 e3 e4 : EP} {l} (h0 : IsE XP a0 e0) (h1 : IsE XP a1 e1) (h2 : IsE XP a2 e2) (h3 : IsE XP a3 e3) (h4 : IsE XP a4 e4)
    (e : l = coords XP e0 ++ (coords XP e1 ++ coords XP e2 ++ coords XP e3 ++ coords XP e4)) :
    IsV (splice (splice (splice (splice (splice (zeros 60) 0 a0) 12 a1) 24 a2) 36 a3) 48 a4) l.length (l.getD · 0) :=
  list_rows (n := 5) (F := ([e0, e1, e2, e3, e4].getD · 0))
    (((((RowsE.nilk.push h0 rfl (by simp)).push h1 rfl (by simp)).push h2 rfl (by simp)).push h3 rfl (by simp)).push h4 rfl (by simp)) (by simp)
    (by simp [e, List.range_succ])
theorem gate_p {R : Par} {i cs s u} (hi : i ∈ R.D) : let L := R.layout; let lg := R.log (cs.take R.k); let γ := R.coinAt cs R.k; let γ' := R.coinAt cs (R.k + 2)
    (R.gate i cs s u).p = coords XP (eltAt XP (fun n => s (.inr n)) R.nP + lsum (List.range R.nP) fun t => γ ^ (t + 1) * XP.emb (s (.inr t))) ++
      (coords XP (L.X2 lg γ γ' s (R.coinAt cs (R.k + 4))) ++ coords XP (L.Y2 lg γ' s (R.coinAt cs (R.k + 4))) ++
        coords XP (L.z2 lg γ (R.s2 cs) γ' (R.s4 cs) (R.coinAt cs (R.k + 4)) s) ++
        coords XP (L.elt L.eblind s + lsum (List.range (R.c1 - 12)) fun t => γ ^ (t + 1) * XP.emb (s (.inl t)))) := by
  unfold Par.gate comb; dsimp only; rw [if_pos hi]; rfl
theorem k6_spec {R : Par} {i ep es mx hd px sx res d f s u cs gam gq y} (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (H : Hdr R i ep es mx hd px sx)
    (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) (hd' : OffK.In f R d) (G : LogK R i f s u (R.log (cs.take R.k)) hd px sx)
    (hγ : IsE XP gam (R.coinAt cs R.k)) (hq : IsE MM.XQ gq (R.coinQ cs)) (hy : IsE XP y (R.coinAt cs (R.k + 4)))
    (hvec : i ∈ R.D → let L := R.layout; let lg := R.log (cs.take R.k); let γ := R.coinAt cs R.k; let γ' := R.coinAt cs (R.k + 2); let v := vAt f.oc R.M2
      (WE sx v (R.M2 + 1) (ext0 (L.elt L.ex0 s) fun p => L.fold1 (L.xv lg γ s) p γ') ∧
      WE sx (v + 96 * (R.M2 + 1)) (R.M2 + 1) (ext0 (L.elt L.ey0 s) fun p => L.fold1 (L.yv lg s) p γ') ∧
      WE sx (v + 384 * (R.M2 + 1)) 1 fun _ => L.z1 lg γ (R.s2 cs) γ' s) ∧ WE sx f.oc 1 (fun _ => L.elt (L.m2 0) s + R.s4 cs 0) ∧
      WE sx (f.oc + 192) (2 * R.M2 - 1) fun j => L.elt (L.m2 (j + 2)) s + R.s4 cs (j + 2)) :
    j_k6.Does O [] [sx, res, hd, gam, y, gq, d] fun _ out => But (Out f.oc) sx (out 0) ∧ Wrote { ent := R.gate i cs s u } [] (rd res 0) mx hd (out 0) (out 1) := by
  obtain ⟨sd, ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩, ⟨w0, w1, w2, w3, w4, w5, w6⟩, c1, kd, f3, f1, f2, -⟩ := numK hk hp H.ok H.toParams hd'
  have sh := H.size; have bh := H.bnd; have sg := (isE_iff.1 hγ).1; have sy := (isE_iff.1 hy).1; have sq : gq.size = 32 := hq.1.trans dimQk
  have g := G.high; have ro := G.room; have en := H.eng
  have oe : 8192 ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
  have dl := (dealer_iff H.toParams H.ok hk).1
  have nb : R.nP < 2 ^ 30 ∧ R.nq < 2 ^ 30 ∧ R.nsm < 2 ^ 30 := by omega
  clear kd
  unfold chkSec at ro
  vc_start
  vc_call rowk_spec O hk hp H hd' G rfl size_zeros
  obtain ⟨n0, n1, n2, n3, n4, -⟩ := h_j_rowk
  vc_call (blind_spec O H.bsx en.2.2.2 Md.P extOk_P (o := f.b) (f := fun n => s (.inr n)) (by rw [dimP]; first | exact size_zeros | exact size_slice (by simp)) hγ (.inl rfl) (n := R.nP) (by rw [dimP]; exact G.b) (by omega)).at _ (by rw [d1, n1])
  have e0 := h_j_blind
  vc_call (blind_spec O H.bsx en.2.2.2 Md.q extOk_Q (o := f.q1) (f := fun n => u (.inr n)) (by rw [dimQk]; exact size_zeros) hq (.inr rfl) (n := R.nq) (by rw [dimQk]; exact G.q1) (by omega)).at _ (by rw [d3, n2])
  have eq := isE_list h_j_blind
  vc
  · have hi := dl.1 hc
    obtain ⟨⟨X, Y, Z⟩, h20, h2⟩ := hvec hi
    obtain rfl : R.M2 = m := by omega
    have ev : v = vAt f.oc R.M2 := by unfold vAt; omega
    rw [← ev] at X Y Z
    vc_call count_spec O size_zeros
    vc_call lagi_spec O (n := R.M2 + 1) size_zeros (by omega) h_j_count hy
    vc_call edot_spec O (n := R.M2 + 1) (ℓ := fun k => lag natE (List.range (R.M2 + 1)) k (R.coinAt cs (R.k + 4))) (by first | exact size_zeros | exact size_slice (by simp)) h_j_lagi X H.bsx en.2.2.2
    have e1 := h_j_edot
    vc_call edot_spec O (n := R.M2 + 1) (ℓ := fun k => lag natE (List.range (R.M2 + 1)) k (R.coinAt cs (R.k + 4))) (by first | exact size_zeros | exact size_slice (by simp)) h_j_lagi Y H.bsx en.2.2.2
    have e2 := h_j_edot
    vc_call (claim2_spec O H.bsx en.2.2.2 (v := fun j => R.layout.elt (R.layout.m2 j) s + R.s4 cs j) (by first | exact size_zeros | exact size_slice (by simp)) hy ⟨w5, w6⟩ h_j_count
      Z h20 h2).at _ (by rw [d7])
    have e3 := h_j_claim2.2
    have B := h_j_claim2.1.icok (oc := f.oc) (by omega)
    vc_call (blind_spec O B.bnd (by rw [B.size]; exact en.2.2.2) Md.P extOk_P (n := R.c1 - 12) (o := f.a) (f := fun n => s (.inl n)) (by rw [dimP]; first | exact size_zeros | exact size_slice (by simp)) hγ (.inl rfl)
      (by rw [dimP, show R.c1 - 12 + 12 = R.c1 by omega]; exact (G.out (px' := px) B).a hi) (by omega)).at _ (by rw [d0, n0])
    have e4 := h_j_blind
    rw [show eltAt XP (fun n => s (.inl n)) (R.c1 - 12) = R.layout.elt R.layout.eblind s by
      rw [elt_eq hk hp H.ok s (e := R.layout.eblind) (Nat.le_refl _), show R.c1 - 12 = R.nsm + 12 * (1944 + 2 * R.M2 + 3) by omega]; rfl] at e4
    have g5 := gate_p (cs := cs) (s := s) (u := u) hi
    dsimp only at g5
    rw [(xy2_eq hk hp H.ok s _ _ _ _).1, (xy2_eq hk hp H.ok s (R.coinAt cs R.k) _ _ _).2, z2_eq hk hp H.ok] at g5
    replace e1 : IsE XP _ (thru R.M2 _ _) := e1
    replace e2 : IsE XP _ (thru R.M2 _ _) := e2
    vc_call list_spec O (H.but B) hr h0 (v := R.gate i cs s u) (five e0 e1 e2 e3 e4 g5) eq (by simp only [Par.gate, if_pos hi, List.length_append, len_coordsP, len_coordsQ]; omega)
    vc
    exact ⟨B.trans (h_j_list.1.mono fun k h => by unfold Out; omega), h_j_list.2⟩
  · have hi : i ∉ R.D := fun c => hc (dl.2 c)
    have a0 : IsV a' (R.gate i cs s u).p.length (R.gate i cs s u).sec.p := by
      simp only [Par.gate, if_neg hi, List.append_nil, E2E.Vec.sec]; exact isE_list e0
    vc_call list_spec O H hr h0 (v := R.gate i cs s u) (by first | exact a0 | (rw [slice_splice_same sz_a' (by simp)]; exact a0)) eq
      (by simp only [Par.gate, if_neg hi, List.append_nil, len_coordsP, len_coordsQ]; omega)
    vc
    exact ⟨h_j_list.1.mono fun k h => by unfold Out; omega, h_j_list.2⟩

theorem rowsP {pl y inp ix i G len v} (L : Located pl y inp ix) (h : ∀ j ∈ G, len ≤ (pl.ent j).1) :
    Rows i G (fun j => (y.1.x.com.ents j).p) len v inp ix 8 0 0 0 0 := fun k hk =>
  ⟨by rw [(L.fits.2.2.2.2.1 G[k]).1.1]; exact h _ (List.getElem_mem hk), by
    rw [if_neg (by simp), ite_self, encZ_P]; exact (L.parts G[k]).1.1⟩
theorem rowsQ {pl y inp ix i v c a b} {G : List Place} (L : Located pl y inp ix) (h : ∀ k (hk : k < G.length), pl.ent G[k] = (if k < c then a else b, 32)) :
    Rows i G (fun j => (y.1.x.com.ents j).q) 32 v inp ix 8 c (lenP a) (lenP b) 0 := fun k hk => by
  have l := (L.fits.2.2.2.2.1 G[k]).1
  rw [h k hk] at l
  refine ⟨Nat.le_of_eq l.2.symm, ?_⟩
  have l1 : (y.1.x.com.ents G[k]).p.length = if k < c then a else b := l.1
  rw [if_neg (by simp), encZ_Q, ← apply_ite lenP, ← l1]; exact (L.parts G[k]).1.2
theorem fitsK {p : Nat} [FermatPrime p] (hp : Md p) {R : Par} {i hd r v inp ix pl y m lo c s1 s2 len e G} (H : Params R i hd) (ok : R.Ok) (hk : R.kind ≠ .reshare)
    (L : Located pl y inp ix) (eG : R.places.take m = G) (hm : R.f < m ∧ m ≤ R.places.length) (he : Rows i G e len v inp ix 8 c s1 s2 0) (hlo : lo % 2 = 0)
    (hn : lo + r.size ≤ len ∧ len < 2 ^ 30) : j_fits.Does O [8, 0, m, lo, c, s1, s2, 0, R.f, 0, p] [r, v, inp, ix, hd] fun b out =>
      b = bit (FitAll (ptZ p) R.f G e lo (lo + r.size)) ∧ Bnd (out 0) p ∧ (b = 1 → IsV (out 0) r.size fun t => valAt (ptZ p) G e (lo + t)) := by
  subst eG
  obtain ⟨-, -, -, -, l, nd, lt⟩ := dealer_iff H ok hk
  exact (fits_spec O hp H (o := 0) (y := 0) (by omega) (by omega) (by decide) L.size L.bnd L.small he
    (distinct_pt hp (nd.sublist (List.take_sublist ..)) (.inl fun j hj => lt j (List.mem_of_mem_take hj))) hlo hn.1 hn.2 hm.1 (by omega)).mono
    fun _ _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩
theorem c_andbit {p q : Prop} {_ : Decidable p} {_ : Decidable q} : bit p &&& bit q = bit (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
theorem isE_bnd {a : Vec} {o : Nat} (h : Bnd a Fields.P) (ho : o + 12 ≤ a.size) : IsE XP (slice a o 12) (eltAt XP (fun t => nat (rd a t)) o) :=
  IsE.of_isV (by rw [dimP]; exact (IsV.of_bnd rfl h).slice ho)
theorem elt_isV {a : Vec} {n o l : Nat} {g : Nat → FP} (h : IsV a n fun t => g (l + t)) (ho : o + 12 ≤ n) :
    eltAt XP (fun t => nat (rd a t)) o = eltAt XP g (l + o) :=
  XP.ofCoords_congr fun k hk => by rw [dimP] at hk; dsimp only; rw [h.get (by omega), nat_val, Nat.add_assoc]
theorem k7_spec {R : Par} {i hd inp ix pl y} (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (H : Params R i hd) (ok : R.Ok) (L : Located pl y inp ix)
    (he : ∀ j ∈ R.S, pl.ent j = (if j ∈ R.D then 60 else 12, 32)) : j_k7.Does O [] [hd, inp, ix] fun r _ =>
      let eP := fun j => (y.1.x.com.ents j).p
      r = bit (FitAll ptP R.f R.S eP 0 12 ∧ FitAll ptQ R.f R.S (fun j => (y.1.x.com.ents j).q) 0 32 ∧ FitAll ptP R.f R.D eP 12 60 ∧
        eltAt XP (valAt ptP R.D eP) 12 * eltAt XP (valAt ptP R.D eP) 24 = eltAt XP (valAt ptP R.D eP) 36) := by
  obtain ⟨-, -, eD, eS, -⟩ := dealer_iff H ok hk
  obtain ⟨-, -, f3, -, -, -, f7, -⟩ := H.par
  have sl := ok.S_len; have fl := ok.f_le; have sh := H.size; have si := L.size
  have pl' : R.S.length ≤ R.places.length := by rw [Par.places, List.length_append]; omega
  have dS : R.D = R.S.take (2 * R.f + 1) := if_neg hk
  have inD : ∀ k (h : k < R.S.length), R.S[k] ∈ R.D ↔ k < 2 * R.f + 1 := fun k h => by
    rw [dS, List.mem_take_iff_getElem]
    refine ⟨fun ⟨j, hj, e⟩ => Classical.byContradiction fun c => ?_, fun c => ⟨k, by omega, rfl⟩⟩
    have := List.pairwise_iff_getElem.1 ok.S_sorted j k (by omega) h (by omega)
    rw [e] at this; exact Nat.lt_irrefl _ this
  vc_start
  vc_step 1
  obtain rfl : R.f = f := by omega
  vc_call (fitsK O Md.P H ok hk L eS (by omega) (len := 12) (rowsP L fun j hj => by rw [he j hj]; split <;> decide) (lo := 0) rfl
    (by rw [size_zeros]; decide)).at _ (by rw [f7])
  have t1 := h_j_fits.1
  vc_call (fitsK O Md.q H ok hk L eS (by omega) (rowsQ L (a := 60) (b := 12) (c := 2 * R.f + 1) fun k h => by
    rw [he _ (List.getElem_mem h)]; simp only [inD k h]) (lo := 0) rfl (by rw [size_slice (by simp)]; decide)).at _ (by rw [f7]; try rfl)
  have t2 := h_j_fits.1
  vc_call (fitsK O Md.P H ok hk L eD (by omega) (len := 60) (rowsP L fun j hj => by
    rw [he j (by rw [dS] at hj; exact List.mem_of_mem_take hj), if_pos hj]) (lo := 12) rfl (by simp)).at _ rfl
  obtain ⟨t3, ba, va⟩ := h_j_fits
  vc_call (emul_spec O Md.P extOk_P (by rw [dimP]; exact size_zeros) (isE_bnd ba (by omega)) (isE_bnd ba (by omega))).at _ rfl
  have be : Bnd e (2 ^ 64) := (IsV.bnd h_j_emul).mono (by decide)
  have ba' : Bnd a (2 ^ 64) := ba.mono (by decide)
  have se : e.size = 12 := (isE_iff.1 h_j_emul).1
  have q := IsE.inj Md.P extOk_P h_j_emul (isE_bnd (o := 24) ba (by omega))
  rw [size_zeros] at t1
  rw [size_slice (by simp)] at t2
  simp only [size_splice, size_zeros] at t3 va
  vc
  subst t1 t2
  rw [h_j_same, bit_congr q]
  by_cases c3 : FitAll ptP R.f R.D (fun j => (y.1.x.com.ents j).p) 12 60
  · have v := va (t3.trans (bit_pos c3))
    rw [elt_isV v (by decide), elt_isV v (by decide), elt_isV v (by decide), t3]
    rw [c_andbit, c_andbit, c_andbit]; exact bit_congr (by rw [and_assoc, and_assoc])
  · rw [t3, c_andbit, c_andbit, c_andbit]; exact bit_congr ⟨fun c => absurd c.1.2 c3, fun c => absurd c.2.2.1 c3⟩
end Threshold.JPf
