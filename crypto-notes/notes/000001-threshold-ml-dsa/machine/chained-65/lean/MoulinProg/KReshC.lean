import MoulinProg.KReshB
/-! A resharing: the coin, the rows and Agree. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
namespace Resh
variable {R : Par} {i : Place} {o : Ops} {rid : Y} {key : E2E.Vec} {hd px a ks d inp ix res : Vec}
theorem rows_of {pl : Plan} {w : Got} (hl : Located pl w inp ix) {G : List Place} (hG : ∀ j ∈ G, pl.ent j = (16, 32)) (x : Vec) :
    Rows i G (fun j => (w.1.x.com.ents j).p) 16 x inp ix 8 0 0 0 0 ∧ Rows i G (fun j => (w.1.x.com.ents j).q) 32 x inp ix 8 0 0 72 0 := by
  have k : ∀ j ∈ G, (w.1.x.com.ents j).p.length = 16 ∧ (w.1.x.com.ents j).q.length = 32 := fun j hj => by
    have := (hl.fits.2.2.2.2.1 j).1
    rwa [hG j hj] at this
  constructor <;> intro n hn <;> have := k _ (List.getElem_mem hn) <;> have h := (hl.parts G[n]).1
  · exact ⟨Nat.le_of_eq this.1.symm, by rw [if_neg (by simp), if_neg (by omega), encZ_P]; exact h.1⟩
  · refine ⟨Nat.le_of_eq this.2.symm, ?_⟩
    rw [if_neg (by simp), if_neg (by omega), encZ_Q]
    have := h.2; rwa [show lenP _ = 72 by rw [(k _ (List.getElem_mem hn)).1]; rfl] at this
section
variable {p : Nat} [FermatPrime p] (hp : Md p)
include hp
theorem fitsAt (hh : Params R i hd) (hl : R.places.length ≤ 256) {G : List Place} {k m g len s2 : Nat} {e : Place → List (Zp p)} {x : Vec}
    (eG : (R.places.drop k).take m = G) (hm : k + m ≤ R.places.length) (hi : ix.size = 1288) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40)
    (he : Rows i G e len x inp ix 8 0 0 s2 0) (hG : Distinct (ptZ p) G) (hg : g < m) (hm' : m ≤ 128) (hn : len < 2 ^ 30)
    (r : Vec) (k' m' g' : Nat) (hr : r.size = len) (ek : k' = k) (em : m' = m) (eg : g' = g) :
    j_fits.Does O [8, k', m', 0, 0, 0, s2, 0, g', 0, p] [r, x, inp, ix, hd] fun b out => b = bit (FitAll (ptZ p) g G e 0 len) ∧
      (out 0).size = len ∧ Bnd (out 0) p ∧ (b = 1 → IsV (out 0) len (valAt (ptZ p) G e)) := by
  subst eG hr ek em eg
  have := fits_spec O hp hh hm hl (by decide) hi bi si he (r := r) (lo := 0) (g := g') (y := 0) hG rfl (by omega) hn hg hm'
  rw [zero_val hp] at this
  simp only [Nat.zero_add] at this
  exact this
variable {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E} (hX : ExtOk X)
include hX
theorem combAt {r g b : Vec} {x γ : E} {s n k : Nat} {f : Nat → Zp p} (hr : IsE X r x) (hg : IsE X g γ) (hs : s = 8 ∨ s = 4) (h : Wd s b k n f)
    (bb : Bnd b 256) (hn : n < 2 ^ 32) (k' l : Nat) (ek : k' = k) (el : l = s * n) :
    j_combw.Does O [0, s, p] [r, g, Lang.slice b k' l] fun _ out => IsE X (out 0) (MM.Reshare.cmb X n γ x f) := by
  subst ek el
  have := combw_spec O hp hX (e := 0) hr hg hs (size_slice h.1) (wd_cut h) bb.slice (by decide) hn
  simp only [Nat.zero_add] at this
  exact this
theorem agree_spec (F : ReshF R) (hh : Params R i hd) {e : Place → List (Zp p)} {x0 g b : Vec} {β γ : E} {s n k s2 : Nat} {f : Nat → Zp p}
    (hi : ix.size = 1288) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40) (h1 : Rows i R.S e X.dim g inp ix 8 0 0 s2 0)
    (h2 : Rows i R.N e X.dim g inp ix 8 0 0 s2 0) (hx : IsE X x0 β) (hg : IsE X g γ) (hs : s = 8 ∨ s = 4) (h : Wd s b k n f) (bb : Bnd b 256)
    (hn : n < 2 ^ 32) (y0 z0 : Vec) (k' l : Nat) (hy : y0.size = X.dim) (hz : z0.size = X.dim) (ek : k' = k) (el : l = s * n) :
    j_agree.Does O [s2, s, p] [x0, y0, z0, g, Lang.slice b k' l, hd, inp, ix] fun r out =>
      r = bit (FitAll (ptZ p) R.f R.S e 0 X.dim ∧ FitAll (ptZ p) R.f' R.N e 0 X.dim ∧
        X.ofCoords (valAt (ptZ p) R.S e) - X.ofCoords (valAt (ptZ p) R.N e) = MM.Reshare.cmb X n γ β f) := by
  have nS := F.nS; have nN := F.nN; have ln := F.len; have sh := hh.size
  obtain ⟨-, -, h3, h4, -, -, h7, h8, -⟩ := hh.par
  have dm : X.dim ≤ 32 := Nat.le_trans hX.le (by split <;> omega)
  have pp : p < 2 ^ 64 := by rcases hp with h | h <;> omega
  vc_start
  vc_call (fitsAt O hp hh (by omega) F.tS' (by omega) hi bi si h1 (distinct_pt hp F.ndS (.inl F.oS)) (g := R.f) (by omega) (by omega) (by omega))
  vc_call (fitsAt O hp hh (by omega) F.tN (by omega) hi bi si h2 (distinct_pt hp F.ndN (.inr F.oN)) (g := R.f') (by omega) (by omega) (by omega))
  obtain ⟨u1, u2, u3, u4⟩ := h_j_fits_0
  obtain ⟨v1, v2, v3, v4⟩ := h_j_fits
  vc_call (combAt O hp hX hx hg hs h bb hn k' l ek el)
  vc_call (vsub_spec O hp (IsV.of_bnd u2 u3) (IsV.of_bnd v2 v3))
  have C : IsV _ X.dim _ := h_j_combw
  vc_call (j_same.spec O _ _ (C.size.trans h_j_vsub.size.symm) (C.bnd.mono (Nat.le_of_lt pp)) (h_j_vsub.bnd.mono (Nat.le_of_lt pp)))
  have b1 : u ≤ 1 := u1 ▸ bit_le
  have b2 : v ≤ 1 := v1 ▸ bit_le
  vc
  rw [h_j_same, u1, v1, bit_and, bit_and]
  refine bit_congr ⟨fun ⟨⟨c1, c2⟩, c3⟩ => ⟨c1, c2, ?_⟩, fun ⟨c1, c2, c3⟩ => ⟨⟨c1, c2⟩, ?_⟩⟩
  all_goals
    have y1 : IsV _ X.dim _ := IsE.of_isV (u4 (u1.trans (bit_pos c1)))
    have z1 : IsV _ X.dim _ := IsE.of_isV (v4 (v1.trans (bit_pos c2)))
    have w := IsE.inj hp hX h_j_combw (IsE.sub hp hX (h_j_vsub.congr fun k hk => by rw [y1.get hk, z1.get hk, nat_val, nat_val]))
    first | exact (w.1 c3).symm | exact w.2 c3.symm
end
theorem isE_of {p : Nat} [FermatPrime p] {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E} {n : Nat} (e : X.dim = n) {x : Vec} {f : Nat → Zp p}
    (h : IsV x n f) : IsE X x (X.ofCoords f) := IsE.of_isV (e ▸ h)
theorem isV_of {p : Nat} [FermatPrime p] {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E} {n : Nat} (e : X.dim = n) {x : Vec} {z : E}
    (h : IsE X x z) : IsV x n (X.coord z) := e ▸ h
theorem dimP' : XP'.dim = 16 := spec_fields.2.2.1.1
theorem dimQ' : MM.XQ'.dim = 32 := spec_fields.2.2.2.1.1
theorem in_S (F : ReshF R) (hh : Params R i hd) : i ∈ R.S ↔ rd hd 10 < rd hd 7 := by
  rw [hh.par.2.2.2.2.2.2.2.2, hh.par.2.2.2.2.2.2.1, Par.places, List.idxOf_append]
  by_cases h : i ∈ R.S
  · simp [h, List.idxOf_lt_length_iff]
  · simp [h]
theorem send6 {vw : View} {rs : List Reply} {z : Reply} (h3 : rs.length = 3) : (R.sendR vw key i (rs ++ [z])).ent =
    ⟨tab 16 (XP'.coord (if i ∈ R.S then MM.Reshare.cmb XP' 2944 (R.coinP' z.com)
        (eltAt XP' (fun n => R.shP vw i rs (.inl n)) 16) (key.p.getD · 0) else MM.Reshare.cmb XP' 2944 (R.coinP' z.com)
        (eltAt XP' (fun n => R.shP vw i rs (.inr n)) 2944) fun n => R.shP vw i rs (.inr n))),
      tab 32 (MM.XQ'.coord (if i ∈ R.S then MM.Reshare.cmb MM.XQ' 1280 (R.coinQ' z.com) (eltAt MM.XQ' (fun n => R.shQ vw i rs (.inl n)) 32)
        (key.q.getD · 0) else MM.Reshare.cmb MM.XQ' 1280 (R.coinQ' z.com) (eltAt MM.XQ' (fun n => R.shQ vw i rs (.inr n)) 1280)
        fun n => R.shQ vw i rs (.inr n)))⟩ := by
  have hl : (rs ++ [z]).length = 4 := by simp [h3]
  have hc : (rs ++ [z]).getD 3 .nil = z := by rw [← h3]; simp
  have hs : R.shP vw i (rs ++ [z]) = R.shP vw i rs ∧ R.shQ vw i (rs ++ [z]) = R.shQ vw i rs := by
    cases rs with
    | nil => cases h3
    | cons a l => exact ⟨funext fun n => by cases n <;> rfl, funext fun n => by cases n <;> rfl⟩
  by_cases hi : i ∈ R.S <;> simp only [Par.sendR, hl, hc, hs.1, hs.2, hi, if_true, if_false, coords, dimP', dimQ']
theorem resh6_aux {vw : View} (hr : R.kind = .reshare) (hh : HdrK R i hd px a) (hk : Keys o R i rid vw.s key hd ks) (hd' : IsD R d)
    {rs : List Reply} {z : Reply} {w : Got} {rc t : Nat} (h3 : rs.length = 3) (hS : Shares R i (R.shP vw i rs) (R.shQ vw i rs) a)
    (hl : Located (runPlan R i 3 rc) w inp ix) (he : z.com.ents = w.1.x.com.ents) (h1 : res.size = 4) (ht : word hd 288 ≤ t ∧ t ≤ word hd 288 + 40000) :
    j_resh6.Does O [t] [px, a, res, hd, ks, inp, ix, d] fun r out => r = bit (R.testR (rs.map (·.com)) z.com) ∧
      Only px (out 0) [(219168, 219552)] ∧ Only a (out 1) [(0, 168), (t + 48, t + 216)] ∧
      (out 2).size = 4 ∧ rd (out 2) 1 = 216 ∧ rd (out 2) 2 = 16 ∧ rd (out 2) 3 = 32 ∧ (r = 1 →
        W8 (out 0) 219168 16 (XP'.coord (R.coinP' z.com)) ∧ Wd 8 (out 0) 219296 32 (MM.XQ'.coord (R.coinQ' z.com)) ∧
        let e := (R.sendR vw key i (rs ++ [z])).ent; e.Len (16, 32) ∧ Has (out 1) 0 (body e) ∧ Has (out 1) (t + 48) (body e)) := by
  have F := reshF hr hh.ok
  obtain ⟨-, -, -, -, l1, l2, l3, l4, l5, -⟩ := resh_lay hr hh
  obtain ⟨d9, d0, d1, d2, d3⟩ := resh_d hr hh hd'
  have sk := hk.size; have bk := hk.bnd; have ba := hh.bsx; have bp := hh.bpx; have sh := hh.size; have bh := hh.bnd
  have nS := F.nS; have nN := F.nN; have ln := F.len; have si := hl.size
  obtain ⟨-, -, f3, -, -, -, f7, -⟩ := hh.par
  have IS := in_S F hh.toParams
  obtain ⟨R1, R2⟩ := rows_of (i := i) hl (G := R.S) (fun j hj => by simp [runPlan, Par.lst, F.up, hr, on, hj]) (Lang.zeros 1)
  rw [← he] at R1 R2
  vc_start
  vc_call (fitsAt O Md.P hh.toParams (by omega) F.tS' (by omega) si hl.bnd hl.small R1 (distinct_pt Md.P F.ndS (.inl F.oS)) (g := R.f)
    (by omega) (by omega) (by decide))
  vc_call (fitsAt O Md.q hh.toParams (by omega) F.tS' (by omega) si hl.bnd hl.small R2 (distinct_pt Md.q F.ndS (.inl F.oS)) (g := R.f)
    (by omega) (by omega) (by decide))
  obtain ⟨u1, u2, u3, u4⟩ := h_j_fits_0
  obtain ⟨v1, v2, v3, v4⟩ := h_j_fits
  have G := IsV.of_bnd u2 u3
  have H := IsV.of_bnd v2 v3
  vc_call (fun (s : Vec) (hs : s.size = 8 * 16) => st_spec O Md.P G hs (by decide))
  vc_call (fun (s : Vec) (hs : s.size = 8 * 32) => st_spec O Md.q H hs (by decide))
  obtain ⟨x1, x2, x3⟩ := h_j_st_0
  obtain ⟨y1, y2, y3⟩ := h_j_st
  have G' := isE_of dimP' G
  have H' := isE_of dimQ' H
  vc_cut IsE XP' x (if i ∈ R.S then MM.Reshare.cmb XP' 2944 (XP'.ofCoords fun k => nat (rd g k)) (eltAt XP' (fun n => R.shP vw i rs (.inl n)) 16)
        (key.p.getD · 0) else MM.Reshare.cmb XP' 2944 (XP'.ofCoords fun k => nat (rd g k)) (eltAt XP' (fun n => R.shP vw i rs (.inr n)) 2944)
        fun n => R.shP vw i rs (.inr n)) ∧
      IsE MM.XQ' y (if i ∈ R.S then MM.Reshare.cmb MM.XQ' 1280 (MM.XQ'.ofCoords fun k => nat (rd h k))
        (eltAt MM.XQ' (fun n => R.shQ vw i rs (.inl n)) 32) (key.q.getD · 0) else
        MM.Reshare.cmb MM.XQ' 1280 (MM.XQ'.ofCoords fun k => nat (rd h k)) (eltAt MM.XQ' (fun n => R.shQ vw i rs (.inr n)) 1280)
        fun n => R.shQ vw i rs (.inr n))
  · vc_split
    · have hi := IS.2 (by omega)
      obtain ⟨A, B⟩ := resh_old hr hh hS hi
      obtain ⟨-, K1, K2⟩ := hk.share (by simp [hr]) hi
      vc_call (ldAt O Md.P (Wd.sub A (k := 16) (m := 16) (by decide)) ba (by decide))
      vc_call (ld4At O Md.q (Wd.sub B (k := 32) (m := 32) (by decide)) ba (by decide))
      vc_call (combAt O Md.P extOk_P' (isE_of dimP' h_j_ld) G' (.inl rfl) K1 bk (by decide))
      vc_call (combAt O Md.q extOk_Q' (isE_of dimQ' h_j_ld4) H' (.inr rfl) K2 bk (by decide))
      vc
      rw [if_pos hi, if_pos hi]
      exact ⟨h_j_combw_0, h_j_combw⟩
    · have hi : i ∉ R.S := fun h => by have := IS.1 h; omega
      obtain ⟨A, B⟩ := resh_new hr hh hS hi
      vc_call (ldAt O Md.P (Wd.sub A (k := 2944) (m := 16) (by decide)) ba (by decide))
      vc_call (ld4At O Md.q (Wd.sub B (k := 1280) (m := 32) (by decide)) ba (by decide))
      have A' : Wd 8 a 37120 2944 _ := ⟨by omega, fun k hk => A.2 k (by omega)⟩
      have B' : Wd 4 a 61056 1280 _ := ⟨by omega, fun k hk => B.2 k (by omega)⟩
      vc_call (combAt O Md.P extOk_P' (isE_of dimP' h_j_ld) G' (.inl rfl) A' ba (by decide))
      vc_call (combAt O Md.q extOk_Q' (isE_of dimQ' h_j_ld4) H' (.inr rfl) B' ba (by decide))
      vc
      rw [if_neg hi, if_neg hi]
      exact ⟨h_j_combw_0, h_j_combw⟩
  vc_call (entry_aux O ba l3 (isV_of dimP' hcut.1) (isV_of dimQ' hcut.2) h1 ⟨by omega, by omega⟩)
  have b1 : u ≤ 1 := u1 ▸ bit_le
  have b2 : v ≤ 1 := v1 ▸ bit_le
  vc
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h_j_entry
  have T : R.testR (rs.map (·.com)) z.com ↔ FitAll ptP R.f R.S (fun j => (z.com.ents j).p) 0 16 ∧ FitAll ptQ R.f R.S (fun j => (z.com.ents j).q) 0 32 := by
    simp [Par.testR, h3]
  rw [u1, v1, bit_and]
  refine ⟨bit_congr T.symm, ⟨by simp, (bp.splice x2).splice y2, fun n hn => ?_⟩, e1, e4, e5, e6, e7, fun c => ?_⟩
  · have := hn _ List.mem_cons_self
    dsimp only at this
    rw [rd_splice_out (by omega), rd_splice_out (by omega)]
  obtain ⟨c1, c2⟩ := bit_eq_one.1 c
  have g1 := isE_of dimP' (u4 (u1.trans (bit_pos c1)))
  have g2 := isE_of dimQ' (v4 (v1.trans (bit_pos c2)))
  have γ : (XP'.ofCoords fun k => nat (rd g k)) = R.coinP' z.com :=
    ((IsE.inj Md.P extOk_P' G' g1).1 rfl).trans (by simp only [Par.coinP', eltAt, Nat.zero_add])
  have δ : (MM.XQ'.ofCoords fun k => nat (rd h k)) = R.coinQ' z.com :=
    ((IsE.inj Md.q extOk_Q' H' g2).1 rfl).trans (by simp only [Par.coinQ', eltAt, Nat.zero_add])
  have G2 := isV_of dimP' G'; have H2 := isV_of dimQ' H'
  rw [γ] at G2; rw [δ] at H2; rw [γ, δ] at e2 e3
  refine ⟨((x3.splice (a := px) (u := 219168) (by omega)).keep size_splice fun k _ _ => rd_splice_out (.inl (by omega))).congr fun k hk => ?_,
    (y3.splice (u := 219296) (by simp; omega)).congr fun k hk => ?_, ?_⟩
  · rw [G2.get hk, nat_val]
  · rw [H2.get hk, nat_val]
  rw [send6 h3]
  exact ⟨⟨by simp [E2E.tab], by simp [E2E.tab]⟩, e2, e3⟩
theorem resh7_aux (hr : R.kind = .reshare) (hh : HdrK R i hd px a) {cs : List Common} {c : Common} {w : Got} {rc : Nat} (h4 : cs.length = 4)
    (hI : InvR R cs 4 px) (hl : Located (runPlan R i 4 rc) w inp ix) (he : c.ents = w.1.x.com.ents) :
    j_resh7.Does O [] [px, hd, inp, ix] fun r _ => r = bit (R.testR cs c) := by
  have F := reshF hr hh.ok
  obtain ⟨-, -, -, -, -, -, -, l4, l5, -⟩ := resh_lay hr hh
  have bp := hh.bpx; have sh := hh.size; have si := hl.size
  obtain ⟨D1, D2⟩ := hI.d (by decide)
  obtain ⟨C1, C2⟩ := hI.coin (by decide)
  have RS := rows_of (i := i) hl (G := R.S) fun j hj => by simp [runPlan, Par.lst, F.up, hr, on, hj, Par.places]
  have RN := rows_of (i := i) hl (G := R.N) fun j hj => by simp [runPlan, Par.lst, F.up, hr, on, hj, Par.places]
  rw [← he] at RS RN
  have D1' : Wd 8 px 32 2944 _ := ⟨by omega, fun k hk => D1.2 k (by omega)⟩
  have D2' : Wd 4 px 23712 1280 _ := ⟨by omega, fun k hk => D2.2 k (by omega)⟩
  have dP := dimP'; have dQ := dimQ'
  vc_start
  vc_call (ldAt O Md.P C1 bp (by decide))
  vc_call (ldAt O Md.P (Wd.sub D1 (k := 2944) (m := 16) (by decide)) bp (by decide))
  have G : IsE XP' _ _ := (dimP'.symm ▸ h_j_ld_0 : IsV _ XP'.dim _)
  vc_call (agree_spec O Md.P extOk_P' F hh.toParams si hl.bnd hl.small (dimP'.symm ▸ (RS _).1) (dimP'.symm ▸ (RN _).1) (isE_of dimP' h_j_ld) G
    (.inl rfl) D1' bp (by decide))
  vc_call (ld_spec O Md.q (by simp) (wd_cut C2) bp.slice (by decide))
  vc_call (ld4At O Md.q (Wd.sub D2 (k := 1280) (m := 32) (by decide)) bp (by decide))
  have H : IsE MM.XQ' _ _ := (dimQ'.symm ▸ h_j_ld : IsV _ MM.XQ'.dim _)
  vc_call (agree_spec O Md.q extOk_Q' F hh.toParams si hl.bnd hl.small (dimQ'.symm ▸ (RS _).2) (dimQ'.symm ▸ (RN _).2) (isE_of dimQ' h_j_ld4) H
    (.inr rfl) D2' bp (by decide))
  have b1 : u ≤ 1 := h_j_agree_0 ▸ bit_le
  have b2 : v ≤ 1 := h_j_agree ▸ bit_le
  vc
  rw [h_j_agree_0, h_j_agree, bit_and, dimP', dimQ']
  refine bit_congr ?_
  simp only [Par.testR, h4, eltAt, Nat.zero_add, Nat.reduceEqDiff, false_implies, true_and, true_implies, forall_const]
  exact ⟨fun ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ => ⟨a1, b1, a2, b2, a3, b3⟩, fun ⟨a1, b1, a2, b2, a3, b3⟩ => ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩⟩
end Resh
end Threshold.JPf
