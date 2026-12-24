import MoulinProg.CPC2
/-! Round 17 and its tests. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem dimQ : MM.XQ.dim = 32 := spec_fields.2.1.1
theorem RowsE.nil {a : Vec} {f} : RowsE a 0 f := ⟨Nat.zero_le _, fun z hz => absurd hz (by omega)⟩
theorem RowsE.snoc {a b : Vec} {n f} (h : RowsE a n f) (hb : IsE XP b (f n)) (o : Nat) (e : o = 12 * n) (ha : o + 12 ≤ a.size) :
    RowsE (splice a o b) (n + 1) f := by
  have sb : b.size = 12 := hb.1.trans dimP
  refine ⟨by rw [size_splice]; omega, fun z hz => ?_⟩
  by_cases c : z < o
  · rw [rd_splice_out (.inl c)]; exact h.2 z (by omega)
  · rw [rd_splice_in (by omega) (by omega) (by omega), hb.2 _ (by rw [dimP]; omega), show z / 12 = n by omega, show z % 12 = z - o by omega]
theorem IsEs.list {a : Vec} {n f} (h : IsEs a n f) (l : List Fq) :
    let v : E2E.Vec := ⟨(List.range n).flatMap fun j => coords XP (f j), l⟩; IsV a v.p.length v.sec.p ∧ v.p.length = 12 * n := by
  intro v
  have e : v.p = tab (12 * n) fun z => XP.coord (f (z / 12)) (z % 12) := flat_coords f n
  have e' : v.p.length = 12 * n := by rw [e]; simp [tab]
  refine ⟨?_, e'⟩
  rw [e']
  refine IsV.congr h fun z hz => ?_
  show _ = v.p.getD z 0
  rw [e]; simp [tab, hz]
theorem Wd.less {p : Nat} [FermatPrime p] {s o n m : Nat} {a : Vec} {f : Nat → Zp p} (h : Wd s a o n f) (e : m ≤ n) : Wd s a o m f :=
  ⟨Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) h.1, fun i hi => h.2 i (by omega)⟩
theorem isV_nil {p : Nat} [FermatPrime p] {b : Vec} {f : Nat → Zp p} (h : b.size = 0) : IsV b 0 f := ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx d : Vec} {f : OffP} {cs : List Common} {va vb : Nat → FP} {vu : Nat → Fq}
theorem counts_lt (hp : R.pk) (ok : R.Ok) : Packed.Lay.nS R.task < 2 ^ 32 ∧ Packed.Lay.nW R.task < 2 ^ 32 ∧ R.task.Kc ≤ 40 := by
  obtain ⟨s1, -, s3, s4, -, -, s7, s8, s9, -, -, s12, s13, s14, -, s16, -, s18, -⟩ := sizesP hp ok
  have pl : R.places.length ≤ 128 := by
    have h := (ok.P_ok hp).2.2
    have : ∀ j ∈ R.places, j.val < 128 := fun j hj => (List.mem_append.1 hj).elim (ok.S_old j) (h.2 j)
    have n : (R.places.map (·.val)).Nodup := (h.1.imp fun h => Fin.ne_of_lt h).map _ (fun _ _ h e => h (Fin.ext e))
    have := List.Nodup.length_le_of_subset n (l₂ := List.range 128) fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.2 (this j hj)
    simpa using this
  have cd : ∀ a b, Index.cdiv a b ≤ a + b := fun a b => Nat.le_trans (Nat.div_le_self ..) (by omega)
  have w : R.task.wd ≤ 128 := by unfold Index.Task.wd; omega
  have kc : R.task.Kc ≤ 40 := by unfold Index.Task.Kc Index.Task.Ka; omega
  have a1 : R.task.nmx ≤ 256 * 608 := Nat.mul_le_mul s9 (by have := cd (15 * R.task.K) R.task.wd; omega)
  have a2 : R.task.wd * R.task.nmx ≤ 128 * (256 * 608) := Nat.mul_le_mul w a1
  have a3 : 15 * R.task.c * R.task.Kc ≤ 3840 * 40 := Nat.mul_le_mul (by omega) kc
  have a4 : R.task.nun ≤ 175000 := by have := cd (15 * R.task.c * R.task.Kc + 246 * R.task.G) R.task.wd; unfold Index.Task.nun; omega
  have a5 : R.task.wd * R.task.κ * R.task.nun ≤ 128 * 63 * 175000 := Nat.mul_le_mul (Nat.mul_le_mul w (by omega)) a4
  have a6 : R.task.κ * R.task.b ≤ 63 * 122880 := Nat.mul_le_mul (by omega) s13
  refine ⟨?_, ?_, kc⟩
  · unfold Packed.Lay.nS Packed.Lay.base Packed.Lay.PM Index.Task.n0 Index.Task.R; omega
  · have := nExt_le (K := R.task.K) (w := R.task.w) (by have := R.task.hwm; omega)
    unfold Packed.Lay.nW Packed.Lay.baseW Index.Task.n1; omega
set_option maxRecDepth 4000 in
theorem p6_spec (C : Cx R i ep es mx hd px sx d f cs va vb vu) {res gam y gq : Vec} (hr : res.size = 4) (h0 : rd res 0 ≤ 40000)
    (hγ : IsE XP gam (R.lay cs).γ) (hy : IsE XP y (R.lay cs).γ2) (hq : IsE MM.XQ gq (R.pCoinQ cs)) (V : Vecs R i f va vb cs sx)
    (h2 : i ∈ R.S → WE sx f.oc 1 (fun _ => ((R.lay cs).P.h2 0).fn (Par.upE vb) (XP.emb (ptP i)) + (R.lay cs).s2 0) ∧
      WE sx (f.oc + 192) (2 * R.task.M2 - 1) fun j => ((R.lay cs).P.h2 (j + 2)).fn (Par.upE vb) (XP.emb (ptP i)) + (R.lay cs).s2 (j + 2)) :
    j_p6.Does O [] [sx, res, hd, gam, y, gq, d] fun _ out => But (fun n => n < 8192 ∨ f.oc ≤ n) sx (out 0) ∧
      Wrote { ent := R.gateP i cs va vb vu } [] (rd res 0) mx hd (out 0) (out 1) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24⟩ := C.nums
  obtain ⟨d', d0, d1, d2, d12, -, d14, d15, -, d21, d22, -, d24⟩ := C.offs
  obtain ⟨-, k2, -⟩ := dealer_iff C.H.toParams C.H.ok C.kind
  have bh := C.H.bnd
  have bs := C.H.bsx
  have sg1 : gam.size = 12 := hγ.1
  have sg3 : y.size = 12 := hy.1
  have sg4 : gq.size = 32 := hq.1
  obtain ⟨m1, m2, m3⟩ := counts_lt C.hp C.H.ok
  obtain ⟨V1, V2, V3⟩ := V
  let L := R.lay cs; let x0 := XP.emb (ptP i); let A := Par.upE va; let B := Par.upE vb
  let F : Nat → EP := fun j => [L.P.lx L.Φ A B L.ς L.γ L.γ1 L.γ2 x0, L.P.ly L.Φ A B L.ς L.γ L.γ1 L.γ2 x0,
    Packed.comb (fun _ => eltAt XP va (Packed.Lay.nS R.task)) (Packed.Lay.nS R.task) A L.γ x0, L.P.lx' L.Φ A B L.γ L.γ1 L.γ2 x0,
    L.P.ly' L.Φ A B L.γ L.γ1 L.γ2 x0, L.P.lz L.Φ A B L.ς L.γ L.γ1 L.γ2 L.s1 L.s2 x0,
    Packed.comb (fun _ => eltAt XP vb (Packed.Lay.nW R.task)) (Packed.Lay.nW R.task) B L.γ x0].getD j 0
  vc_start
  vc_step 2
  have em : R.task.M2 = m := by omega
  vc_call count_spec O size_zeros
  vc_call lagi_spec O (n := R.task.M2 + 1) (by rw [size_zeros]; omega) (by omega) ⟨sz_x, h_j_count.2⟩ hy
  have W := h_j_lagi
  vc_call fun r h => does1 O (edot_spec O (r := r) h W V1 bs n10)
  have A1 := (RowsE.nil (a := zeros 84) (f := F)).snoc h_j_edot 0 rfl (by simp)
  vc_call fun r h => does1 O (edot_spec O (r := r) h W V2 bs n10)
  have A2 := A1.snoc h_j_edot 12 rfl (by simp)
  vc_call fun r (h : r.size = 12) => does42 O (blind_spec O bs n10 Md.P extOk_P (r := r) (h.trans dimP.symm) hγ (.inl rfl)
    (n := Packed.Lay.nS R.task) (o := f.a) (dimP ▸ w8_iff.1 C.G.a) m1)
  have A3 := A2.snoc h_j_blind 24 rfl (by simp)
  vc_split
  · have hi := k2.1 hc
    obtain ⟨V3, V4, V5⟩ := V3 hi
    vc_call fun r h => does1 O (edot_spec O (r := r) h W V3 bs n10)
    have A4 := A3.snoc h_j_edot 36 rfl (by simp)
    vc_call fun r h => does1 O (edot_spec O (r := r) h W V4 bs n10)
    have A5 := A4.snoc h_j_edot 48 rfl (by simp)
    vc_call fun r h => does3 O (claim2_spec O bs n10 (z := r)
      (v := fun j => (L.P.h2 j).fn B x0 + L.s2 j) h hy ⟨n6, n7⟩ h_j_count V5 (h2 hi).1 (h2 hi).2)
    have A6 := A5.snoc h_j_claim2.2 60 rfl (by simp)
    have b1 := h_j_claim2.1
    have C1 := C.but b1 fun n hn => by unfold Ico at hn; omega
    vc_call fun r (h : r.size = 12) => does42 O (blind_spec O b1.bnd C1.H.eng.2.2.2 Md.P extOk_P (r := r) (h.trans dimP.symm) hγ (.inl rfl)
      (n := Packed.Lay.nW R.task) (o := f.b) (dimP ▸ w8_iff.1 (C1.G.b hi)) m2)
    have A7 := A6.snoc h_j_blind 72 rfl (by simp)
    vc_call does42 O (blind_spec O b1.bnd C1.H.eng.2.2.2 Md.q extOk_Q (r := zeros 32) (size_zeros.trans dimQ.symm) hq (.inr rfl)
      (n := 3840 * R.task.Kc) (o := f.q) ((w4_iff.1 (C1.G.q hi)).less (by rw [dimQ, Index.Task.n2]; omega)) (by omega))
    have g : R.gateP i cs va vb vu = ⟨(List.range 7).flatMap fun j => coords XP (F j), coords MM.XQ (eltAt MM.XQ vu (3840 * R.task.Kc) +
        lsum (List.range (3840 * R.task.Kc)) fun t => R.pCoinQ cs ^ (t + 1) * MM.XQ.emb (vu t))⟩ := by
      rw [Par.gateP, show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl]
      simp only [if_pos hi, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]
      rfl
    have I := (A7.slice (k := 0) (m := 7) (Nat.le_refl _)).congr (g := F) fun j _ => by rw [Nat.zero_add]
    rw [Nat.mul_zero, slice_all (by simp)] at I
    have lq : ∀ e : EQ, (coords MM.XQ e).length = MM.XQ.dim := fun e => by simp [coords, tab]
    rw [g]
    vc_call list_spec O C1.H hr h0 (I.list _).1 (by rw [lq]; exact IsE.coords.1 h_j_blind) ⟨Nat.le_of_eq (I.list _).2, by rw [lq, dimQ]⟩
    vc
    exact ⟨(b1.mono fun z hz => by unfold Ico at hz; omega).trans (h_j_list.1.mono fun z hz => by omega), h_j_list.2⟩
  · have hi : i ∉ R.S := fun c => hc (k2.2 c)
    have g : R.gateP i cs va vb vu = ⟨(List.range 3).flatMap fun j => coords XP (F j), []⟩ := by
      rw [Par.gateP, show List.range 3 = [0, 1, 2] from rfl]
      simp only [if_neg hi, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]
      rfl
    have I := (A3.slice (k := 0) (m := 3) (Nat.le_refl _)).congr (g := F) fun j _ => by rw [Nat.zero_add]
    rw [show 12 * 0 = 0 from rfl, show 12 * 3 = 36 from rfl] at I
    rw [g]
    vc_call fun b hb => list_spec O C.H hr h0 (b := b) (I.list []).1 (isV_nil hb) ⟨by rw [(I.list []).2]; decide, Nat.zero_le _⟩
    vc
    exact ⟨h_j_list.1.mono fun z hz => by omega, h_j_list.2⟩

variable {pl : Plan} {y : Got} {inp ix : Vec} (H : Params R i hd) (ok : R.Ok) (hk : R.kind ≠ .reshare) (L : Located pl y inp ix)
include H ok hk L
theorem fitP_spec {r v : Vec} {G : List Place} {n m lo g z : Nat} (hr : r.size = n) (hG : R.places.take m = G) (hm : m ≤ R.places.length) (hg : g < m)
    (hz : z < 4096) (hlo : lo % 2 = 0) (hl : ∀ j ∈ G, lo + n ≤ (y.1.x.com.ents j).p.length) (hs : lo + n ≤ 96) :
    j_fits.Does O [8, 0, m, lo, 0, 0, 0, 0, g, z, Fields.P] [r, v, inp, ix, hd] fun b out =>
      b = bit (FitAll ptP g G (fun j => (y.1.x.com.ents j).p) lo (lo + n)) ∧ Bnd (out 0) Fields.P ∧
      (b = 1 → IsV (out 0) n fun t => interp ptP G (fun j => ((y.1.x.com.ents j).p).getD (lo + t) 0) (nat z)) := by
  obtain ⟨-, -, -, -, e3, e4, e5⟩ := dealer_iff H ok hk
  subst hG hr
  have := fits_spec O Md.P (o := 0) (m := m) (base := 8) (c := 0) (s1 := 0) (s2 := 0) (own := 0) (len := lo + r.size) (r := r) (v := v) (lo := lo)
    (e := fun j => (y.1.x.com.ents j).p) H (by omega) (by omega) (by decide) L.size L.bnd L.small
    (fun k h => ⟨hl _ (List.getElem_mem h), by rw [if_neg (by omega), encZ_P]; simpa using (L.parts _).1.1⟩) (g := g) (y := nat z)
    (distinct_pt Md.P (e4.sublist (List.take_sublist ..)) (.inl fun j hj => e5 j (List.mem_of_mem_take hj))) hlo (Nat.le_refl _) (by omega) hg (by omega)
  rw [val_nat (by show z < 16291530649; omega)] at this
  exact this.mono fun _ _ h => ⟨h.1, h.2.2⟩
theorem fitQ_spec {r v : Vec} {G : List Place} {m s g : Nat} (hG : R.places.take m = G) (hm : m ≤ R.places.length) (hg : g < m) (hr : r.size = 32)
    (hl : ∀ j ∈ G, 32 ≤ (y.1.x.com.ents j).q.length ∧ lenP (y.1.x.com.ents j).p.length = s) :
    j_fits.Does O [8, 0, m, 0, 0, s, s, 0, g, 0, Fields.q] [r, v, inp, ix, hd] fun b out =>
      b = bit (FitAll ptQ g G (fun j => (y.1.x.com.ents j).q) 0 32) ∧ Bnd (out 0) Fields.P := by
  obtain ⟨-, -, -, -, e3, e4, e5⟩ := dealer_iff H ok hk
  subst hG
  have := fits_spec O Md.q (o := 0) (m := m) (base := 8) (c := 0) (s1 := s) (s2 := s) (own := 0) (len := 32) (r := r) (v := v) (lo := 0)
    (e := fun j => (y.1.x.com.ents j).q) H (by omega) (by omega) (by decide) L.size L.bnd L.small
    (fun k h => ⟨(hl _ (List.getElem_mem h)).1, by
      rw [if_neg (by omega), encZ_Q, ite_self, ← (hl _ (List.getElem_mem h)).2]; exact (L.parts _).1.2⟩) (g := g) (y := 0)
    (distinct_pt Md.q (e4.sublist (List.take_sublist ..)) (.inl fun j hj => e5 j (List.mem_of_mem_take hj))) rfl (by omega) (by omega) hg (by omega)
  rw [hr] at this
  exact this.mono fun _ _ h => ⟨h.1, h.2.2.1.mono (by decide)⟩
end
theorem c_isE_zero : IsE XP (zeros 12) 0 := isE_iff.2 ⟨size_zeros, fun k hk => by rw [rd_zeros, XP.coord_zero k (dimP ▸ hk)]; rfl⟩
theorem c_bit_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : bit p = bit q := by
  by_cases c : p
  · rw [bit_pos c, bit_pos (h.1 c)]
  · rw [bit_neg c, bit_neg (mt h.2 c)]
theorem c_bit_and {p q : Prop} [Decidable p] [Decidable q] : bit p &&& bit q = bit (p ∧ q) := by
  by_cases c : p <;> by_cases d : q <;> simp [bit, c, d]
theorem c_and_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : a &&& b = 1 ↔ a = 1 ∧ b = 1 := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals decide
theorem isE_self {x : Vec} (h : x.size = 12) (b : Bnd x Fields.P) : IsE XP x (XP.ofCoords fun z => nat (rd x z)) :=
  IsE.of_isV (IsV.of_bnd (h.trans dimP.symm) b)
theorem self_eq {a : Vec} {n o : Nat} {g : Nat → FP} (h : IsV a n g) (ho : o + 12 ≤ n) : (XP.ofCoords fun z => nat (rd (slice a o 12) z)) = eltAt XP g o :=
  XP.ofCoords_congr fun k hk => by
    rw [dimP] at hk
    rw [rd_slice_lt hk, h.get (by omega), nat_val]
/-- The tests on the lists of round 17. -/
def Gate (R : Par) (ς : EP) (e : Place → E2E.Vec) : Prop :=
  FitAll ptP R.task.fb R.places (fun j => (e j).p) 0 36 ∧ FitAll ptP R.f R.S (fun j => (e j).p) 36 84 ∧ FitAll ptQ R.f R.S (fun j => (e j).q) 0 32 ∧
    lsum (List.range R.kap) (fun h => ς ^ (h + 1) * (eltAt XP (fun n => interp ptP R.places (fun j => (e j).p.getD n 0) (slP h)) 0 *
        eltAt XP (fun n => interp ptP R.places (fun j => (e j).p.getD n 0) (slP h)) 12))
      + eltAt XP (valAt ptP R.S fun j => (e j).p) 36 * eltAt XP (valAt ptP R.S fun j => (e j).p) 48 = eltAt XP (valAt ptP R.S fun j => (e j).p) 60
theorem p7_spec {R : Par} {i : Place} {hd inp ix sg : Vec} {y : Got} {rc : Nat} {ς : EP} (hp : R.pk) (H : Params R i hd) (ok0 : R.Ok)
    (L : Located (runPlan R i 15 rc) y inp ix) (hς : IsE XP sg ς) :
    j_p7.Does O [] [hd, inp, ix, sg] fun r _ => r = bit (Gate R ς y.1.x.com.ents) := by
  have hk : R.kind ≠ .reshare := by rw [hp.1]; nofun
  obtain ⟨-, -, -, e2, e3, e4, e5⟩ := dealer_iff H ok0 hk
  obtain ⟨s1, s2, s3, -, -, -, -, s4, -⟩ := sizesP hp ok0
  obtain ⟨-, -, p3, -, -, p6, p7, p8, -⟩ := H.par
  have pk := (ok0.P_ok hp).2.1
  have k2' := (ok0.P_ok hp).1
  have sl := ok0.S_len
  have fb : R.task.fb = R.f + R.kap - 1 := by rw [Index.Task.fb, s2, s3]
  have ln : R.places.length = R.S.length + R.N.length := by rw [Par.places, List.length_append]
  have en : ∀ j ∈ R.places, (y.1.x.com.ents j).Len (if j ∈ R.S then (84, 32) else (36, 0)) := fun j hj => by
    have := (L.fits.2.2.2.2.1 j).1
    simpa [runPlan, Par.lst, hp, Par.lstP, on, hj] using this
  have eS : ∀ j ∈ R.S, (y.1.x.com.ents j).Len (84, 32) := fun j hj => by
    have := en j (List.mem_append_left _ hj); rwa [if_pos hj] at this
  have eA : ∀ j ∈ R.places, 36 ≤ (y.1.x.com.ents j).p.length := fun j hj => by
    have := (en j hj).1; split at this <;> omega
  have bh := H.bnd
  have sh := H.size
  have si := L.size
  have sg1 : sg.size = 12 := hς.1
  vc_start
  vc_step 2
  have tk : R.places.take m = R.places := List.take_of_length_le (by omega)
  have tS : R.places.take (rd hd 7) = R.S := p7 ▸ e2
  have gb : f + rd hd 6 - 1 = R.task.fb := by omega
  vc_call fun r h => fitP_spec O H ok0 hk L (r := r) (n := 36) h tk (by omega) (by omega) (by decide) rfl (fun j hj => eA j hj) (by decide)
  obtain ⟨f1, b1, -⟩ := h_j_fits
  rw [gb] at f1
  vc_for ok ≤ 1 ∧ (ok = 1 ↔ FitAll ptP R.task.fb R.places (fun j => (y.1.x.com.ents j).p) 0 36) ∧ Bnd a Fields.P ∧ ∃ E, IsE XP e E ∧
    (FitAll ptP R.task.fb R.places (fun j => (y.1.x.com.ents j).p) 0 36 → E = lsum (List.range g) fun h => ς ^ (h + 1) *
      (eltAt XP (fun n => interp ptP R.places (fun j => (y.1.x.com.ents j).p.getD n 0) (slP h)) 0 *
        eltAt XP (fun n => interp ptP R.places (fun j => (y.1.x.com.ents j).p.getD n 0) (slP h)) 12))
  · exact ⟨f1 ▸ bit_le, by rw [f1, bit_eq_one], (Bnd.zeros (by decide)).splice b1, 0, c_isE_zero, fun _ => rfl⟩
  · obtain ⟨i1, i2, i3, E, i4, i5⟩ := inv
    vc_call fun r h => fitP_spec O H ok0 hk L (r := r) (n := 24) h tk (by omega) (by omega) (by split <;> omega) rfl
      (fun j hj => by have := eA j hj; omega) (by decide)
    obtain ⟨c1, c2, c3⟩ := h_j_fits
    rw [gb] at c1
    have c0 : k ≤ 1 := c1 ▸ bit_le
    vc_step 1
    vc_call emul_spec O Md.P extOk_P (sz_t.trans dimP.symm) (isE_self (size_slice (by omega)) c2.slice) (isE_self (size_slice (by omega)) c2.slice)
    vc_call epow_spec O Md.P extOk_P (sz_u.trans dimP.symm) hς (by omega)
    vc_call eby_spec O Md.P extOk_P h_j_emul h_j_epow
    vc_call vadd_spec O Md.P i4 h_j_eby
    vc
    have k1 : FitAll ptP R.task.fb R.places (fun j => (y.1.x.com.ents j).p) 0 36 → k = 1 := fun F => by
      rw [c1, bit_eq_one]; exact fun n h1 h2 => F n h1 (by omega)
    refine ⟨by rw [hok]; exact Nat.le_trans Nat.and_le_left i1, ?_, i3.splice c2, _, IsE.add Md.P extOk_P h_j_vadd, fun F => ?_⟩
    · rw [hok, c_and_one i1 c0, i2]
      exact ⟨fun h => h.1, fun h => ⟨h, k1 h⟩⟩
    · rw [lsum_range_succ, ← i5 F, self_eq (c3 (k1 F)) (by decide), self_eq (c3 (k1 F)) (by decide), Lean.Grind.CommSemiring.mul_comm]
      simp only [Nat.zero_add]
      rfl
  · obtain ⟨i1, i2, i3, E, i4, i5⟩ := inv
    vc_call fun r h => fitQ_spec O H ok0 hk L (r := r) tS (by omega) (by omega) h fun j hj => ⟨Nat.le_of_eq (eS j hj).2.symm, by rw [(eS j hj).1]; rfl⟩
    obtain ⟨q1, -⟩ := h_j_fits
    vc_call fun r h => fitP_spec O H ok0 hk L (r := r) (n := 48) h tS (by omega) (by omega) (by decide) rfl
      (fun j hj => Nat.le_of_eq (eS j hj).1.symm) (by decide)
    obtain ⟨c1, c2, c3⟩ := h_j_fits
    vc_call emul_spec O Md.P extOk_P (sz_t.trans dimP.symm) (isE_self (size_slice (by omega)) c2.slice) (isE_self (size_slice (by omega)) c2.slice)
    vc_call vadd_spec O Md.P i4 h_j_emul
    have s1 := IsE.add Md.P extOk_P h_j_vadd
    have s2 : IsE XP (slice a 24 12) _ := isE_self (size_slice (by omega)) c2.slice
    have b3 : Bnd e (2 ^ 64) := (IsV.bnd s1).mono (by decide)
    have b4 : Bnd (slice a 24 12) (2 ^ 64) := c2.slice.mono (by decide)
    have z4 : (slice a 24 12).size = 12 := size_slice (by omega)
    vc
    rw [show f = R.f by omega] at q1 c1
    rw [p6] at i5
    have ek : ok = bit (FitAll ptP R.task.fb R.places (fun j => (y.1.x.com.ents j).p) 0 36) := by
      by_cases F : FitAll ptP R.task.fb R.places (fun j => (y.1.x.com.ents j).p) 0 36
      · rw [bit_pos F]; exact i2.2 F
      · rw [bit_neg F]; have := mt i2.1 F; omega
    rw [h_j_same, q1, c1, ek, c_bit_and, c_bit_and, c_bit_and]
    refine c_bit_iff ⟨fun ⟨⟨⟨F1, F2⟩, F3⟩, F4⟩ => ⟨F1, F3, F2, ?_⟩, fun ⟨F1, F3, F2, F4⟩ => ⟨⟨⟨F1, F2⟩, F3⟩, ?_⟩⟩
    all_goals
      have V := c3 (c1.trans (bit_pos F3))
      have ev : ∀ o, eltAt XP (fun t => interp ptP R.S (fun j => (y.1.x.com.ents j).p.getD (36 + t) 0) (nat 0)) o =
          eltAt XP (valAt ptP R.S fun j => (y.1.x.com.ents j).p) (36 + o) := fun o => by
        unfold eltAt valAt; simp only [Nat.add_assoc]; rfl
      have J := IsE.inj Md.P extOk_P s1 s2
      rw [self_eq V (by decide), self_eq V (by decide), self_eq V (by decide), ev, ev, ev, i5 F1] at J
    · exact J.1 F4
    · exact J.2 F4
end Threshold.JPf
