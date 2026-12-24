import MoulinProg.OPost4
/-! The reply to a Spread. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem tab_join {α : Type} {n m : Nat} (f : Nat → α) {l : List α} (h : l.length = m) (d : α) :
    tab (n + m) (fun i => if i < n then f i else l.getD (i - n) d) = tab n f ++ l := by
  refine List.ext_getElem (by simp [tab, h]) fun i h1 h2 => ?_
  simp only [tab, List.getElem_map, List.getElem_range, List.getElem_append, List.length_map, List.length_range] at h1 ⊢
  split
  · rfl
  · simp [List.getD_eq_getElem?_getD, show i - n < l.length by omega]
theorem tab_same {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) : tab n f = tab n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem addw_spec {px z : Vec} {n : Nat} {w v : Nat → Fq} (hn : n ≤ 32) (hw : W4 px 30752 (2048 * n) w) (bp : Bnd px 256) (hz : IsV z (2048 * n) v)
    (hs : px.size < 2 ^ 40) : j_addw.Does O [n] [px, z] fun _ out => (out 0).size = px.size ∧ Bnd (out 0) 256 ∧
      W4 (out 0) 30752 (2048 * n) (fun i => w i + v i) ∧ ∀ k, k < 30752 ∨ 292896 ≤ k → rd (out 0) k = rd px k := by
  have h1 := hw.1
  have sz := hz.size
  vc_start
  vc_for Bnd px 256 ∧ Wd 4 px 30752 (2048 * a) (fun i => w i + v i) ∧ ∀ k, k < 30752 ∨ 30752 + 8192 * a ≤ k → rd px k = rd px₀ k
  · exact ⟨bp, ⟨by omega, nofun⟩, fun _ _ => rfl⟩
  · obtain ⟨b1, w1, k1⟩ := inv
    have w2 : Wd 4 px (30752 + 4 * (2048 * a)) 2048 fun i => w (2048 * a + i) :=
      ((w4_iff.1 hw).sub (k := 2048 * a) (m := 2048) (by omega)).keep sz_px fun k _ _ => k1 k (by omega)
    vc_call ld4_spec O Md.q (n := 2048) sz_u (wd_part w2 0 2048 _ _ (by omega) (by omega) (by omega)) b1.slice (by decide)
    vc_call vadd_spec O Md.q h_j_ld4 (hz.slice (by omega))
    vc_call st4_spec O Md.q h_j_vadd (size_slice (by omega)) (by decide)
    obtain ⟨s1, s2, s3⟩ := h_j_st4
    vc
    refine ⟨b1.splice s2, ?_, fun k hk => (rd_splice_out (by omega)).trans (k1 k (by omega))⟩
    rw [Nat.mul_succ]
    refine Wd.join (w1.keep size_splice fun k _ _ => rd_splice_out (by omega)) ?_
    have := s3.splice (a := px) (u := 30752 + 8192 * a) (by omega)
    rw [show 30752 + 4 * (2048 * a) = 30752 + 8192 * a + 0 by omega]
    exact this.congr fun i _ => by simp only [Nat.zero_add]
  · vc
    exact ⟨sz_px, inv.1, inv.2.1, fun k hk => inv.2.2 k (by omega)⟩
theorem trim_spec {sx : Vec} {n : Nat} (hn : n ≤ 32) (bs : Bnd sx 256) (hs : 38912 + 51264 * n ≤ sx.size ∧ sx.size < 2 ^ 40) :
    j_trim.Does O [n] [sx] fun _ out => (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧
      ∀ k, (∀ a, a < n → k < 46080 + 35904 * n + 15360 * a ∨ 54272 + 35904 * n + 15360 * a ≤ k) → rd (out 0) k = rd sx k := by
  vc_start
  vc_for Bnd sx 256 ∧ ∀ k, (∀ b, b < n → k < 46080 + 35904 * n + 15360 * b ∨ 54272 + 35904 * n + 15360 * b ≤ k) → rd sx k = rd sx₀ k
  · exact ⟨bs, fun _ _ => rfl⟩
  · vc
    refine ⟨inv.1.splice (Bnd.zeros (by decide)), fun k hk => ?_⟩
    have := hk a (by omega)
    rw [rd_splice_out (by rw [size_zeros, size_slice (by omega)]; omega), inv.2 k hk]
  · vc
    exact ⟨sz_sx, inv⟩
variable {op : Ops} (T : Tied O op) {W : Num → Com} {U : Setup} {P : SP} {rid th : Y} {cs : List Common} {ep es mx : Nat} {pl : Plan} {y : Got}
  {rc : List Y} {px sx res kt hd ks inp ix : Vec} (F : Finds op W U P rid th cs ep es mx pl y px sx res kt hd ks inp ix)
include T F
attribute [local irreducible] plain splice slice wr zeros word lenP
set_option maxRecDepth 8000 in
theorem spread_spec (kg : P.hd.kind = .keygen) (cn : cs.length = 24) :
    j_spread.Does O [] [px, sx, res, hd, ks, inp, ix] fun r out => Spares hd sx (out 0) ∧ Hdr (U.par P.hd) P.i ep es mx hd px (out 0) ∧ (out 1).size = 4 ∧
      r = bit (Tests U P cs y.1) ∧ (Tests U P cs y.1 → Sends op U W P rid th (Next op U P rid cs y.1 { y.1.x.com with aux := [rc] } th)
        (cs.length + 1) (rd res 0) hd px (out 0) (out 1) kt) := by
  have h := F.c.hdr
  have e := h.eng
  have ep' := h.out
  have sh := h.size
  have bh := h.bnd
  have bs := h.bsx
  have bp := h.bpx
  have pr := h.par
  obtain ⟨r1, r3⟩ := F.res
  obtain ⟨sk, bk⟩ := F.c.ks_ok
  have e288 : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := post_word
  have G := old_of h.ok F.sorted (by simp [kg])
  have gl := G.len
  have sp : Spreads U P cs.length := .inl ⟨kg, cn⟩
  have hz := F.post.out (.inl ⟨kg, by omega⟩)
  obtain ⟨m, hm⟩ : ∃ m, m = groups (P.at U).f 2048 := ⟨_, rfl⟩
  have m1 : m ≤ 1024 := by rw [hm, G.f]; exact groups_half gl.2.2.1 (by omega)
  have pn : postLen U P cs.length = (0, m) := by simp [postLen, kg, cn, hm]
  have pq : pl = spreadPlan U P (0, m) 64 (listed U P.hd P.round).length := by
    have := F.plan
    simp [stepPlan, F.c.rid_eq.1, F.post.cs_eq, kg, cn] at this
    rw [← this, hm]
  subst pq
  obtain ⟨hA, hL, -⟩ := (hold_facts h).2.1 (show (U.par P.hd).kind ≠ .batch by rw [show (U.par P.hd).kind = .keygen from kg]; decide)
  have e8 : 8192 ≤ word hd 280 := by rw [e.1]; unfold outEnd extAt kitAt; split <;> omega
  have L := F.loc
  have si := L.size
  have te : Tests U P cs y.1 ↔ FitAll (ptZ Fields.q) (P.at U).f (P.at U).G (fun j => (postEnts U P cs.length y.1 j).q) 0 m := by
    rw [Tests, pn, fit_q]
    exact and_iff_left fun k1 k2 => by omega
  have lo := F.post.own
  have ow := F.own
  rw [hA] at ow
  rw [pn] at lo
  have eo : ownOf U P cs.length = postEnts U P cs.length y.1 P.i := by simp [ownOf, postEnts, sp]
  rw [eo] at lo ow
  rw [body, List.length_eq_zero_iff.1 lo.1, ← encZ_Q] at ow
  have ow : Has sx 0 (encZ (postEnts U P cs.length y.1 P.i).q) := ow
  have l0 : lenP 0 = 0 := by decide +kernel
  have l51 : lenP 88 = 396 := by decide +kernel
  vc_start
  vc_step 3
  obtain rfl : o = word hd 288 + rd res 0 := by omega
  obtain rfl : g = m := by rw [hg, hm, G.f, pr.2.2.1]; rfl
  have l3 : lenZ Fields.q g = 3 * g ∧ lenZ Fields.q (g + 86) = 3 * (g + 86) := ⟨lenZ_Q _, lenZ_Q _⟩
  vc_call unpack_spec O Md.q (n := g) size_zeros (by rw [size_slice (by omega), l3.1]) (Nat.le_of_eq lo.2.symm)
    (post_cut ow (by rw [length_encZ, lo.2, l3.1])) (by omega)
  vc_call fits_old O Md.q (e := fun j => (postEnts U P cs.length y.1 j).q) h.toParams G (by decide) si L.bnd L.small size_zeros
    (by omega) (fun k hk => by
      have mk := List.getElem_mem hk
      by_cases c : (P.at U).G[k] = P.i
      · rw [if_pos ⟨rfl, c⟩, c]
        exact ⟨Nat.le_of_eq lo.2.symm, Nat.le_of_eq h_j_unpack.size.symm, fun t ht => h_j_unpack.get ht⟩
      · have a := (L.fits.2.2.2.2.1 (P.at U).G[k]).2.2.2.1
        simp only [spreadPlan, on] at a
        rw [if_pos (List.mem_filter.2 ⟨mk, by simpa using c⟩)] at a
        have b := (L.parts (P.at U).G[k]).2.2.2.1.2
        rw [show _ = 0 from a.1, l0] at b
        simp only [postEnts, if_pos sp, if_neg c, c, and_false, if_false, ite_self, encZ_Q]
        exact ⟨Nat.le_of_eq a.2.symm, b⟩)
  obtain ⟨f1, f2, f3⟩ := h_j_fits
  have v1 := IsV.of_bnd (p := Fields.q) sz_v' f2
  have ev : Tests U P cs y.1 → tab g (fun i => (nat (rd v' i) : Fq)) = (valV (P.at U).G (postEnts U P cs.length y.1) (0, g)).q := fun t =>
    tab_same fun i hi => by rw [(f3 (f1.trans (bit_pos (te.1 t)))).get hi, nat_val]
  have se := F.post.seed kg (by omega) (by omega)
  have oz := outs_kg kg hz
  have ls : (sdOf U P cs).length = 12 := by simp [sdOf, valV, tab]
  vc_call ld_spec O Md.P size_zeros (wd_part (w8_iff.1 se.1) 0 12 47144 96 (by decide) rfl rfl) bp.slice (by decide)
  vc_call pack_spec O Md.P h_j_ld (by rw [size_zeros]; decide +kernel) (by decide)
  simp only [Nat.zero_add] at h_j_pack
  rw [tab_self ls, encZ_P] at h_j_pack
  vc_call tee_spec O T (k := P.share.sec) ⟨size_zeros, by first | exact size_zeros | exact size_slice (by simp; omega)⟩ oz bs (has_y F.c.rid_eq.2) ⟨h_j_pack, ls⟩
  rw [← se.2] at h_j_tee
  obtain ⟨V, hV⟩ : ∃ V, V = form op.E P.out P.share.sec (.tee (tieOf (cs.getD 23 .nil).word)) := ⟨_, rfl⟩
  rw [← hV] at h_j_tee
  obtain ⟨e1, e2⟩ := h_j_tee
  have lV : V.Len (88, 86) := by simp [hV, form, Vec.Len, tab]
  vc_call pack_spec O Md.P e1 (by rw [size_slice (by omega)]; decide +kernel) (by decide)
  have p1 := h_j_pack
  rw [tab_self lV.1] at p1
  have z1 := size_of_toList p1
  rw [length_encZ, lV.1, show lenZ Fields.P 88 = 396 by decide +kernel] at z1
  vc_call pack_spec O Md.q (n := g + 86) (f := fun i => if i < g then nat (rd v'_0 i) else V.q.getD (i - g) 0) ⟨size_slice (by simp; omega), fun i hi => by
    have s1 := e2.size
    rw [rd_slice_lt hi, Nat.zero_add]
    dsimp only
    split
    · next c => rw [rd_splice_out (by omega), rd_splice_in (by omega) (by omega) (by simp; omega), Nat.sub_zero]; exact v1.get c
    · rw [rd_splice_in (by omega) (by omega) (by simp; omega)]; exact e2.get (by omega)⟩
    (by rw [size_slice (by first | omega | (rw [size_splice]; omega)), l3.2]) (by omega)
  rw [tab_join _ lV.2] at h_j_pack
  have z2 := size_of_toList h_j_pack
  rw [length_encZ, List.length_append, lV.2, show (tab g _).length = g by simp [tab], l3.2] at z2
  have h' := h.resx ((size_splice (o := word hd 288 + rd res 0 + 460)).trans
    (size_splice (o := word hd 288 + rd res 0 + 64))) ((bs.splice (packed_bnd p1)).splice (packed_bnd h_j_pack))
  obtain ⟨X, hX⟩ : ∃ X : E2E.Vec, X = ⟨V.p, tab g (fun i => (nat (rd v'_0 i) : Fq)) ++ V.q⟩ := ⟨_, rfl⟩
  have lX : X.Len (88, g + 86) := by rw [hX]; exact ⟨lV.1, by simp [tab, lV.2]⟩
  vc_call say_spec O T (name := .T) (s := 0) (v := X) h' G ⟨sk, bk⟩ F.c.pk F.th_at ⟨rfl, trivial, by decide⟩ lX (by decide) nofun (fun _ => by omega) hA.symm rfl
    (by
      rw [hX, body, ← encZ_P, ← encZ_Q]
      refine Has.append.2 ⟨(put_has p1 (by omega)).keep size_splice fun k _ h2 => rd_splice_out (by rw [← p1, length_toList'] at h2; omega), ?_⟩
      rw [← p1, length_toList', z1, Nat.add_assoc (word hd 288 + rd res 0)]
      exact put_has h_j_pack (by rw [size_splice]; omega)) ⟨r1, rfl, r3⟩
  obtain ⟨a0, a1, a2, a3, a4⟩ := h_j_say
  simp only [Nat.zero_ne_one, if_false] at a4
  have l25 : (cs ++ [{ y.1.x.com with aux := [rc] }]).length = 25 := by simp [cn]
  have g1 : groups (P.at U).f 2048 = g := hm.symm
  vc
  refine ⟨fun n _ c => (c.elim (fun c => a3 n c (by omega)) (a0 n)).trans ((rd_splice_out (by omega)).trans (rd_splice_out (by omega))), h'.resx a1 a2, a4.res.1, f1.trans (bit_iff te.symm), fun t => ⟨{ P with
      cs := some (cs ++ [{ y.1.x.com with aux := [rc] }]), th := th, sent := X }, { ent := X }, tagsFor op U P th .T fun _ => X, none, _, by
      rw [hX, ev t, hV]; simp only [Next, kg, cn, g1, reduceCtorEq, Nat.reduceEqDiff, and_false, false_and, or_self, false_or, if_false, if_true] <;> rfl, rfl, rfl, List.length_append,
    by simp only [l25, ownOf, Spreads, kg, reduceCtorEq, Nat.reduceEqDiff, and_false, false_and, or_self, if_false]; exact a4,
    ⟨rfl, by simp only [kg, l25]; omega, ?_, by simp [l25, kg], fun _ => ((hz.stay h size_splice fun n _ _ => rd_splice_out (by omega)).stay
        (h.resx size_splice (bs.splice (packed_bnd p1))) size_splice fun n _ _ => rd_splice_out (by omega)).stay h' a1 (fun n _ c => a3 n c (by omega)), by simp [kg],
      fun _ _ _ => by rw [getD_append _ (by omega)]; exact F.post.sum kg (by omega) (by omega), fun _ _ _ => ?_, by simp [l25, kg]⟩, nofun⟩⟩
  · simp only [l25, ownOf, Spreads, postLen, kg, reduceCtorEq, Nat.reduceEqDiff, and_false, false_and, or_self, if_false, if_true]
    exact g1 ▸ lX
  · rw [sdOf, getD_append _ (by omega)]; exact se
set_option maxRecDepth 8000 in
theorem unload_spec (kb : P.hd.kind = .batch) (cn : cs.length = (U.par P.hd).k + 7) :
    j_unload.Does O [] [sx, res, hd, ks, inp, ix] fun r out => Spares hd sx (out 0) ∧ Hdr (U.par P.hd) P.i ep es mx hd px (out 0) ∧ (out 1).size = 4 ∧
      r = bit (Tests U P cs y.1) ∧ (Tests U P cs y.1 → Sends op U W P rid th (Next op U P rid cs y.1 { y.1.x.com with aux := [rc] } th)
        (cs.length + 1) (rd res 0) hd px (out 0) (out 1) kt) := by
  have H := F.c.hdr
  have e := H.eng
  have ep' := H.out
  have sh := H.size
  have bh := H.bnd
  have bs := H.bsx
  have bp := H.bpx
  have pr := H.par
  obtain ⟨r1, r3⟩ := F.res
  obtain ⟨sk, bk⟩ := F.c.ks_ok
  have e288 : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := post_word
  have G := old_of H.ok F.sorted (by simp [kb])
  have gl := G.len
  have sp : Spreads U P cs.length := .inr ⟨kb, cn⟩
  have hz := F.post.out (.inr kb)
  obtain ⟨hL, hA, hA', -, -, K32, -⟩ := (hold_facts H).2.2 kb
  have hA0 : 8192 ≤ holdAt hd := by rw [hA']; unfold extAt kitAt; omega
  have eK : (U.par P.hd).K = P.hd.K := rfl
  obtain ⟨m, hm⟩ : ∃ m, m = groups (P.at U).f 3840 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = groups (P.at U).f (2048 * P.hd.K) := ⟨_, rfl⟩
  have m1 : m ≤ 1920 := by rw [hm, G.f]; exact groups_half gl.2.2.1 (by omega)
  have u1 : u ≤ 32768 := by rw [hu, G.f]; exact groups_half gl.2.2.1 (by omega)
  have pn : postLen U P cs.length = (m, u) := by simp [postLen, kb, hm, hu]
  have pq : pl = spreadPlan U P (m, u) 64 (listed U P.hd P.round).length := by
    have := F.plan
    simp [stepPlan, F.c.rid_eq.1, F.post.cs_eq, kb, cn] at this
    rw [← this, hm, hu]
  subst pq
  have L := F.loc
  have si := L.size
  obtain ⟨e', he'⟩ : ∃ e', e' = postEnts U P cs.length y.1 := ⟨_, rfl⟩
  have te : Tests U P cs y.1 ↔ FitAll (ptZ Fields.P) (P.at U).f (P.at U).G (fun j => (e' j).p) 0 m ∧
      FitAll (ptZ Fields.q) (P.at U).f (P.at U).G (fun j => (e' j).q) 0 u := by
    rw [Tests, pn, ← he']
    exact and_iff_left fun k1 _ => by rw [kb] at k1; cases k1
  have lo := F.post.own
  have ow := F.own
  rw [pn] at lo
  have eo : ownOf U P cs.length = e' P.i := by simp [ownOf, postEnts, sp, he']
  rw [eo] at lo ow
  have lo1 : (e' P.i).p.length = m := lo.1
  have lo2 : (e' P.i).q.length = u := lo.2
  rw [body, ← encZ_P, ← encZ_Q] at ow
  obtain ⟨ow, owq⟩ := Has.append.1 ow
  rw [length_encZ, lo1, lenZ_P] at owq
  have lz : ∀ k, lenZ 16291530649 k = lenP k := lenZ_P
  have lp : lenP m ≤ 8640 := by unfold lenP; omega
  have l1 := lz m
  have other : ∀ k (hk : k < (P.at U).G.length), (P.at U).G[k] ≠ P.i → ((e' (P.at U).G[k]).p.length = m ∧ (e' (P.at U).G[k]).q.length = u) ∧
      HasV inp (rd ix (776 + (P.at U).G[k].val)) (e' (P.at U).G[k]) := fun k hk c => by
    have a := (L.fits.2.2.2.2.1 (P.at U).G[k]).2.2.2.1
    simp only [spreadPlan, on] at a
    rw [if_pos (List.mem_filter.2 ⟨List.getElem_mem hk, by simpa using c⟩)] at a
    simp only [he', postEnts, if_pos sp, if_neg c]
    exact ⟨a, (L.parts _).2.2.2.1⟩
  vc_start
  vc_step 2
  obtain rfl : o = word hd 288 + rd res 0 := by omega
  vc_call hold_spec O H
  subst h_j_hold
  vc_step 2
  obtain rfl : g = m := by rw [hg, hm, G.f, pr.2.2.1]; rfl
  obtain rfl : h = u := by rw [hh, hu, G.f, pr.2.2.1, pr.2.2.2.2.1]; rfl
  vc_step 1
  obtain ⟨rfl, -⟩ := h_j_bytes
  rw [l1]
  have lq : lenZ Fields.q h = 3 * h := lenZ_Q _
  have l3 : lenZ Fields.P g = lenP g := lenZ_P _
  vc_call unpack_spec O Md.P (n := g) size_zeros (by rw [size_slice (by omega), l3]) (Nat.le_of_eq lo1.symm)
    (post_cut ow (by rw [length_encZ, lo1, l3])) (by omega)
  vc_call fits_old O Md.P (e := fun j => (e' j).p) H.toParams G (by decide) si L.bnd L.small size_zeros
    (by omega) (fun k hk => by
      by_cases c : (P.at U).G[k] = P.i
      · rw [if_pos ⟨rfl, c⟩, c]
        exact ⟨Nat.le_of_eq lo1.symm, Nat.le_of_eq h_j_unpack.size.symm, fun t ht => h_j_unpack.get ht⟩
      · simp only [c, and_false, if_false, ite_self, encZ_P]
        exact ⟨Nat.le_of_eq (other k hk c).1.1.symm, (other k hk c).2.1⟩)
  obtain ⟨f1, f2, f3⟩ := h_j_fits
  have v1 := IsV.of_bnd (p := Fields.P) sz_v' f2
  generalize hA1 : (fun i => (nat (rd v' i) : Zp Fields.P)) = A1 at v1
  have ev : FitAll (ptZ Fields.P) (P.at U).f (P.at U).G (fun j => (e' j).p) 0 g → tab g A1 = (valV (P.at U).G e' (g, h)).p := fun t =>
    tab_same fun i hi => by rw [← hA1]; dsimp only; rw [(f3 (f1.trans (bit_pos t))).get hi, nat_val]
  vc_call pack_spec O Md.P v1 (by rw [size_slice (by omega), l3]) (by omega)
  have p1 := h_j_pack
  have z1 := size_of_toList p1
  rw [length_encZ, show (tab g _).length = g by simp [tab], l3] at z1
  vc_call unpack_spec O Md.q (n := h) (size_slice (by simp; omega)) (by rw [size_slice (by omega), lq]) (Nat.le_of_eq lo2.symm)
    (post_cut owq (by rw [length_encZ, lo2, lq])) (by omega)
  vc_call fits_old O Md.q (e := fun j => (e' j).q) H.toParams G (by decide) si L.bnd L.small (size_slice (by simp; omega))
    (by omega) (fun k hk => by
      by_cases c : (P.at U).G[k] = P.i
      · rw [if_pos ⟨rfl, c⟩, c]
        exact ⟨Nat.le_of_eq lo2.symm, Nat.le_of_eq h_j_unpack.size.symm, fun t ht => h_j_unpack.get ht⟩
      · simp only [c, and_false, if_false, ite_self, encZ_Q]
        exact ⟨Nat.le_of_eq (other k hk c).1.2.symm, (other k hk c).1.1 ▸ (other k hk c).2.2⟩)
  obtain ⟨f4, f5, f6⟩ := h_j_fits
  have v2 := IsV.of_bnd (p := Fields.q) sz_v' f5
  generalize hA2 : (fun i => (nat (rd v' i) : Zp Fields.q)) = A2 at v2
  have eq' : FitAll (ptZ Fields.q) (P.at U).f (P.at U).G (fun j => (e' j).q) 0 h → tab h A2 = (valV (P.at U).G e' (g, h)).q := fun t =>
    tab_same fun i hi => by rw [← hA2]; dsimp only; rw [(f6 (f4.trans (bit_pos t))).get hi, nat_val]
  subst f1 f4
  vc_call pack_spec O Md.q v2 (by rw [size_slice (by first | omega | (rw [size_splice]; omega)), lq]) (by omega)
  have p2 := h_j_pack
  have z2 := size_of_toList p2
  rw [length_encZ, show (tab h _).length = h by simp [tab], lq] at z2
  have H1 := H.resx (size_splice (o := word hd 288 + rd res 0 + 64)) (bs.splice (packed_bnd p1))
  have H2 := H1.resx (size_splice (o := word hd 288 + rd res 0 + 64 + lenP g)) (H1.bsx.splice (packed_bnd p2))
  obtain ⟨X, hX⟩ : ∃ X : E2E.Vec, X = ⟨tab g A1, tab h A2⟩ := ⟨_, rfl⟩
  have lX : X.Len (g, h) := by rw [hX]; exact ⟨by simp [tab], by simp [tab]⟩
  vc_call say_spec O T (name := .loaded) (s := 0) (v := X) H2 G ⟨sk, bk⟩ F.c.pk F.th_at ⟨rfl, trivial, by decide⟩ lX (by decide) nofun
    (fun _ => by omega) rfl rfl (by
      rw [hX, body, ← encZ_P, ← encZ_Q]
      refine Has.append.2 ⟨(put_has p1 (by omega)).keep size_splice fun k _ h2 => rd_splice_out (by rw [← p1, length_toList'] at h2; omega), ?_⟩
      rw [← p1, length_toList', z1]
      exact put_has p2 (by rw [size_splice]; omega)) ⟨r1, rfl, r3⟩
  obtain ⟨a0, a1, a2, a3, a4⟩ := h_j_say
  simp only [Nat.zero_ne_one, if_false] at a4
  have l8 : (cs ++ [{ y.1.x.com with aux := [rc] }]).length = (U.par P.hd).k + 8 := by simp [cn]
  have ns : ¬ Spreads U { P with cs := some (cs ++ [{ y.1.x.com with aux := [rc] }]), th := th, sent := X } ((U.par P.hd).k + 8) := by
    simp [Spreads, kb]
  obtain ⟨pv', k, kh, kp⟩ := F.post.kept kb
  vc
  refine ⟨fun n _ c => (c.elim (fun c => a3 n c (by omega)) (a0 n)).trans ((rd_splice_out (by omega)).trans (rd_splice_out (by omega))), H2.resx a1 a2, a4.res.1,
    Eq.trans ?_ (bit_iff te.symm), fun t => ⟨{ P with
      cs := some (cs ++ [{ y.1.x.com with aux := [rc] }]), th := th, sent := X }, { ent := X }, tagsFor op U P th .loaded fun _ => X, none, _, ?_, rfl, rfl,
    List.length_append, by simp only [l8, ownOf, if_neg ns, kb, reduceCtorEq, false_and, if_false]; exact a4,
    ⟨rfl, by simp only [kb, l8]; exact .inr trivial, ?_, by simp [l8, kb], fun _ => ((hz.stay H size_splice fun n _ _ => rd_splice_out (by omega)).stay
        H1 size_splice fun n _ _ => rd_splice_out (by omega)).hold H2 a1 fun n _ c d => a3 n (by omega) d,
      fun _ => ⟨pv', k, kh, kp.append op kb (by omega) _⟩, by simp [kb], by simp [kb], by simp [kb]⟩, nofun⟩⟩
  · first | rfl | (simp only [bit]; split <;> split <;> split <;> simp_all)
  · have eX : X = valV (P.at U).G e' (g, h) := by rw [hX, ev (te.1 t).1, eq' (te.1 t).2]
    rw [eX, he', hm, hu]
    simp only [Next, kb, cn, reduceCtorEq, Nat.reduceEqDiff, and_false, false_and, or_self, false_or, if_false, if_true] <;> rfl
  · simp only [l8, ownOf, if_neg ns, postLen, kb, reduceCtorEq, false_and, if_false]
    rw [hm, hu] at lX
    exact lX
end Threshold.JPf
