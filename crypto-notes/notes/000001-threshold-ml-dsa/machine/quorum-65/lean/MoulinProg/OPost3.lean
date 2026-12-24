import MoulinProg.OPost2
/-! The step that passes the commit point, and the replies to rounds 24 and 25 of key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem stop_kg {R : Par} (hk : R.kind = .keygen) (i : Place) : R.stop i = 22 := by
  have : R.lens.length = 14 := by rw [Par.lens, if_neg (by rw [hk]; decide), List.length_map]; rfl
  have p : ¬ R.pk := fun c => by have := c.1; rw [hk] at this; cases this
  rw [Par.stop, if_neg (by rw [hk]; decide), if_neg fun c => p c.1, Par.k, if_neg p, this]
theorem getD_end {cs : List Common} {n : Nat} (h : cs.length = n) (c : Common) : (cs ++ [c]).getD n .nil = c := by subst h; simp
theorem post_tab {α : Type} {n i : Nat} (f : Nat → α) (d : α) (h : i < n) : (tab n f).getD i d = f i := by simp [tab, List.getD_eq_getElem?_getD, h]
theorem tab_self {α : Type} {n : Nat} {l : List α} (h : l.length = n) (d : α) : tab n (l.getD · d) = l := by
  subst h; exact List.ext_getElem (by simp [tab]) fun i h1 h2 => by simp [tab, List.getD_eq_getElem?_getD, h2]
theorem post_cut {a : Vec} {x n : Nat} {b : Bytes} (h : Has a x b) (hn : n = b.length) : (slice a x n).toList <+: b := by
  subst hn; rw [h.slice]; exact List.prefix_refl _
theorem kind_of {U : Setup} {P : SP} {hd : Vec} (c : Params (U.par P.hd) P.i hd) : (rd hd 1 = 1 ↔ P.hd.kind = .keygen) ∧
    (rd hd 1 = 3 ↔ P.hd.kind = .reshare) ∧ (P.hd.kind = .batch → 17 + rd hd 1 / 2 ^ 1 = (U.par P.hd).k + 9) := by
  have k := fun h => k_plain (R := U.par P.hd) h
  rw [c.par.1, kindOf, show (U.par P.hd).kind = P.hd.kind from rfl] at *
  cases h : P.hd.kind
  · simp
  · rw [k h]; refine ⟨?_, ?_, fun _ => ?_⟩ <;> dsimp only <;> split <;> simp
  · simp
/-- Fit on the entries of S, and the values at 0. -/
theorem fits_old (hp : Md p) {U : Setup} {P : SP} {r v inp ix hd : Vec} {base s own n : Nat} {e : Place → List (Zp p)} (c : Params (U.par P.hd) P.i hd)
    (g : Old U P) (hb : base + 256 ≤ 1288) (hi : ix.size = 1288) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40) (hr : r.size = n) (hn : n < 2 ^ 30)
    (he : Rows P.i (P.at U).G e n v inp ix base 0 s s own) :
    j_fits.Does O [base, 0, rd hd 7, 0, 0, s, s, own, rd hd 3, 0, p] [r, v, inp, ix, hd] fun b out =>
      b = bit (FitAll (ptZ p) (P.at U).f (P.at U).G e 0 n) ∧ Bnd (out 0) p ∧ (b = 1 → IsV (out 0) n (valAt (ptZ p) (P.at U).G e)) := by
  have gl := g.len
  have eG : ((U.par P.hd).places.drop 0).take (U.par P.hd).S.length = (P.at U).G := by rw [List.drop_zero, g.take, g.G]
  have := fits_spec O hp c (o := 0) (m := (U.par P.hd).S.length) (r := r) (lo := 0) (by omega) (by omega) hb hi bi si (eG ▸ he) (g := (U.par P.hd).f)
    (y := 0) (by rw [eG, g.G]; exact g.dist hp) rfl (by omega) hn (by omega) (by omega)
  rw [eG, hr, ← g.f, Nat.zero_add, show (0 : Zp p).val = 0 from Zp.val_zero] at this
  rw [c.par.2.2.2.2.2.2.1, c.par.2.2.1, ← g.f]
  exact this.mono fun _ _ h => ⟨h.1, h.2.2.1, fun b => (h.2.2.2 b).congr fun i _ => by simp only [Nat.zero_add]; rfl⟩
theorem long_old (hp : Md p) {U : Setup} {P : SP} {r v inp ix hd : Vec} {n : Nat} {e : Place → List (Zp p)} (c : Params (U.par P.hd) P.i hd)
    (g : Old U P) (hi : ix.size = 1288) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40) (hr : r.size = n) (hn : n < 2 ^ 30)
    (he : Rows P.i (P.at U).G e (groups (P.at U).f n) v inp ix 8 0 0 0 0) (hf : FitAll (ptZ p) (P.at U).f (P.at U).G e 0 (groups (P.at U).f n)) :
    j_long.Does O [0, rd hd 3, p] [r, inp, ix, hd] fun _ out => IsV (out 0) n ((readLong (ptZ p) (P.at U).f (P.at U).G e n).getD · 0) := by
  have gl := g.len
  have eG : ((U.par P.hd).places.drop 0).take (U.par P.hd).S.length = (P.at U).G := by rw [List.drop_zero, g.take, g.G]
  subst hr
  rw [g.f] at he hf
  have := long_spec O hp c (o := 0) (m := (U.par P.hd).S.length) (r := r) (by omega) (by omega) hi bi si (eG ▸ he)
    (by rw [eG, g.G]; exact g.dist hp) (by omega) (by omega) hn
  rw [eG] at this
  rw [c.par.2.2.1, g.f]
  exact this.mono fun _ _ h => h.2.2 hf
theorem longq_old {U : Setup} {P : SP} {r v inp ix hd : Vec} {n s : Nat} {e : Place → List (Zp Fields.q)} (c : Params (U.par P.hd) P.i hd)
    (g : Old U P) (hi : ix.size = 1288) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40) (hr : r.size = n) (hn : n < 2 ^ 30)
    (he : Rows P.i (P.at U).G e (groups (P.at U).f n) v inp ix 8 0 s s 0) (hf : FitAll (ptZ Fields.q) (P.at U).f (P.at U).G e 0 (groups (P.at U).f n)) :
    j_longq.Does O [rd hd 3, s] [r, inp, ix, hd] fun _ out => IsV (out 0) n ((readLong (ptZ Fields.q) (P.at U).f (P.at U).G e n).getD · 0) := by
  have gl := g.len
  have eG : ((U.par P.hd).places.drop 0).take (U.par P.hd).S.length = (P.at U).G := by rw [List.drop_zero, g.take, g.G]
  subst hr
  rw [g.f] at he hf
  have := longq_spec O c (m := (U.par P.hd).S.length) (r := r) (by omega) (by omega) hi bi si (eG ▸ he)
    (by rw [eG, g.G]; exact g.dist Md.q) (by omega) (by omega) hn
  rw [eG] at this
  rw [c.par.2.2.1, g.f]
  exact this.mono fun _ _ h => h.2.2 hf
/-- The entries of an Echo as rows: the part modulo P up to m, and the part modulo q. -/
theorem rows_echo {U : Setup} {P : SP} {a b key rc m : Nat} {y : Got} {v inp ix : Vec} (h : Located (echoPlan U P (a, b) key rc) y inp ix) (hm : m ≤ a) :
    Rows P.i (P.at U).G (fun j => (y.1.x.com.ents j).p) m v inp ix 8 0 0 0 0 ∧
      Rows P.i (P.at U).G (fun j => (y.1.x.com.ents j).q) b v inp ix 8 0 (lenP a) (lenP a) 0 := by
  have l : ∀ j ∈ (P.at U).G, (y.1.x.com.ents j).Len (a, b) := fun j hj => by
    have := (h.fits.2.2.2.2.1 j).1; simpa only [echoPlan, on, if_pos hj] using this
  refine ⟨fun k hk => ⟨by rw [(l _ (List.getElem_mem hk)).1]; exact hm, ?_⟩, fun k hk => ⟨Nat.le_of_eq (l _ (List.getElem_mem hk)).2.symm, ?_⟩⟩
  · rw [if_neg (by omega), encZ_P, ite_self]; exact (h.parts _).1.1
  · rw [if_neg (by omega), encZ_Q, ite_self, ← show _ = a from (l _ (List.getElem_mem hk)).1]; exact (h.parts _).1.2
theorem fit_p {f : Nat} {G : List Place} {e : Place → E2E.Vec} {n : Nat} : FitV f G e (n, 0) ↔ FitAll (ptZ Fields.P) f G (fun j => (e j).p) 0 n :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ h => by omega⟩⟩
theorem fit_q {f : Nat} {G : List Place} {e : Place → E2E.Vec} {n : Nat} : FitV f G e (0, n) ↔ FitAll (ptZ Fields.q) f G (fun j => (e j).q) 0 n :=
  ⟨fun h => h.2, fun h => ⟨fun _ _ h => by omega, h⟩⟩
theorem bit_iff {a b : Prop} [Decidable a] [Decidable b] (h : a ↔ b) : bit a = bit b := ite_congr (propext h) (fun _ => rfl) fun _ => rfl

variable {op : Ops} (T : Tied O op) {W : Num → Com} {U : Setup} {P : SP} {rid th : Y} {cs : List Common} {ep es mx : Nat} {px sx res kt hd ks : Vec}
include T
attribute [local irreducible] plain splice slice wr zeros word lenP
set_option maxRecDepth 4000 in
/-- P is the process at the commit point, with cs, th and the outputs; first is the entry of round 24. -/
theorem pass_spec {rho : Vec} {v : View} {key first : E2E.Vec} (c : Ctx U P rid ep es mx hd px sx ks kt) (hs : (U.par P.hd).places.Pairwise (· < ·))
    (hw : Writes U W P) (hq : P.cs = some cs ∧ cs.length = (U.par P.hd).stop P.i ∧ (U.par P.hd).keeps P.i) (ht : Has hd 544 (bytesOf P.th))
    (hz : OutAt (U.par P.hd) P.out sx) (hk : P.hd.kind ≠ .keygen → ∃ k, P.hd.kh = some k ∧ Kept op (U.par P.hd) k cs px)
    (hg : P.hd.kind = .keygen → first = (U.par P.hd).conv v P.i P.out ∧ Keys op (U.par P.hd) P.i rid v.s key hd ks ∧
      Has ks 1192 P.sv ∧ P.sv.length = 64 ∧
      ∀ (n : Fin 2816) (u : Fin 21), v.blk 0 n u = ((op.ro (.key (derive op P.sv (.seed P.th P.i 0)) .wide)).2.2.2 (n, u)).val)
    (hb : P.hd.kind = .batch → Priv op U P rid ∧ ∃ k, P.hd.kh = some k ∧ rho.toList = rhoBytes k.ρ) (hrho : rho.size = 32)
    (hr : res.size = 4 ∧ rd res 0 ≤ 40000) :
    j_pass.Does O [] [px, sx, res, hd, ks, rho] fun _ out => Hdr (U.par P.hd) P.i ep es mx hd px (out 0) ∧
      Sends op U W P rid P.th (passed op U P cs first) cs.length (rd res 0) hd px (out 0) (out 1) kt := by
  have h := c.hdr
  have e := h.eng
  have sh := h.size
  have bh := h.bnd
  have bs := h.bsx
  have kd := kind_of h.toParams
  have e288 : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := post_word
  obtain ⟨r1, r3⟩ := hr
  obtain ⟨sk, bk⟩ := c.ks_ok
  vc_start
  vc_step 2
  obtain rfl : o = word hd 288 + rd res 0 := by omega
  vc_split
  · have kg : P.hd.kind = .keygen := kd.1.1 (by simpa using hc)
    obtain ⟨rfl, g2, g3, g4, g5⟩ := hg kg
    have h8 := (hold_zero h (show (U.par P.hd).kind ≠ .batch by simp [show (U.par P.hd).kind = .keygen from kg])).2.2.2
    have c22 : cs.length = 22 := by rw [hq.2.1, stop_kg kg]
    have oq : outP (U.par P.hd) = 4580 ∧ outQ (U.par P.hd) = 2902 := by simp [outP, outQ, show (U.par P.hd).kind = .keygen from kg]
    have z48 : (slice sx (word hd 288 + rd res 0) 64).size = 64 := size_slice (by omega)
    have ln : ((U.par P.hd).conv v P.i P.out).Len (2902, 2902) := by
      rw [Par.conv, if_pos (show (U.par P.hd).kind = .keygen from kg)]; simp [Vec.Len, addPad, tab]
    have lb := length_body ((U.par P.hd).conv v P.i P.out)
    rw [ln.1, ln.2] at lb
    vc_step 1
    rw [z48]
    vc_call conv_spec O T h.toParams h.ok kg g2 ht ⟨g3, g4⟩ g5 (hz.stay h size_splice fun n _ _ => rd_splice_out (by omega))
      (bs.splice (Bnd.zeros (by decide))) (by rw [size_splice]; omega)
    obtain ⟨k1, k2, k3⟩ := h_j_conv
    have tx := Has.append.2 ⟨(post_zeros (a := _) (x := word hd 288 + rd res 0) (n := 64) (by omega)).keep k1.1 fun k _ h2 => k1.2 k (by
      rw [List.length_replicate] at h2; omega), by rw [List.length_replicate]; exact k3⟩
    have lt : (plain ({ sum := (U.par P.hd).conv v P.i P.out }, []) []).length = 21829 := by
      rw [plain_sum, List.length_append, lb]; decide +kernel
    rw [← plain_sum] at tx
    have h0 := hold_zero h (show (U.par P.hd).kind ≠ .batch by simp [show (U.par P.hd).kind = .keygen from kg])
    have ow : ownOf U { P with sent := (U.par P.hd).conv v P.i P.out } cs.length = .nil := by simp [ownOf, Spreads, kg, c22]
    vc
    refine ⟨h.resx (k1.1.trans size_splice) k2, { P with sent := (U.par P.hd).conv v P.i P.out }, { sum := (U.par P.hd).conv v P.i P.out }, [],
      none, cs, by simp only [Spec.passed, kg], rfl, rfl, rfl, by rw [ow]; exact ⟨tx, ⟨h0.1 ▸ post_nil, Nat.zero_le _⟩, ⟨by simp [r1], by simp [rd_wr, r1], by simp [rd_wr, r1, lt], by simp [rd_wr, r1, Vec.nil],
        by simp [rd_wr, r1, Vec.nil]⟩, by omega⟩,
      ⟨hq.1, by simp only [kg]; omega, by rw [ow]; simp [postLen, kg, c22, Vec.Len, Vec.nil], by simp [kg, c22], fun _ =>
        hz.stay h (k1.1.trans size_splice) fun n _ _ => (k1.2 n (by omega)).trans (rd_splice_out (by omega)), by simp [kg], by simp [c22],
        by simp [c22], by simp [kg, c22]⟩, nofun⟩
  have n1 : P.hd.kind ≠ .keygen := mt kd.1.2 (by simpa using hc)
  obtain ⟨k, kh, kp⟩ := hk n1
  vc_split
  · have kr : P.hd.kind = .reshare := kd.2.1.1 (by simpa using hc)
    have kk := c.kt_ok.2.2 k kh
    vc_call write_spec O T (k := k) (d := (cs.getD 2 .nil).sum) h hs hw (by simp [kr]) ⟨sk, bk⟩ c.pk ht hz (by rw [if_pos kr]; exact kp.2 kr) kk.1 ⟨r1, r3⟩
    obtain ⟨-, a1, a2, a3, a4⟩ := h_j_write
    have ow : ownOf U { P with sent := .nil, key := some k } cs.length = .nil := by simp [ownOf, Spreads, kr]
    vc
    exact ⟨h.resx a1 a2, { P with sent := .nil, key := some k }, {}, tagsFor op U P P.th .stored fun _ => .nil,
      some ⟨P.th, k, stored P.hd.kind P.out (cs.getD 2 .nil).sum, fun j => if P.hd.kind = .reshare then P.pk (j + 128) else P.pk j⟩, cs, by simp only [Spec.passed, kr, kh, Spec.write] <;> rfl,
      rfl, rfl, rfl, by rw [ow]; exact a3,
      ⟨hq.1, by simp only [kr], by rw [ow]; simp [postLen, kr, Vec.Len, Vec.nil], by simp [kr], by simp [kr], by simp [kr], by simp [kr],
        by simp [kr], fun _ => ⟨k, rfl, kk⟩⟩, fun y hy => by cases hy; exact ⟨rfl, rfl, a4⟩⟩
  · have n3 : P.hd.kind ≠ .reshare := mt kd.2.1.2 (by simpa using hc)
    have kb : P.hd.kind = .batch := by cases z : P.hd.kind <;> simp_all
    have g := old_of h.ok hs n3
    have c7 : cs.length = (U.par P.hd).k + 7 := by
      rw [hq.2.1, Par.stop, if_neg (show ¬ (U.par P.hd).kind = .reshare from n3), if_neg hq.2.2.2]
    have kb' : (U.par P.hd).kind = .batch := kb
    have eK : (U.par P.hd).K = P.hd.K := rfl
    have oq : outP (U.par P.hd) = 2816 + 3464 * P.hd.K ∧ outQ (U.par P.hd) = 2816 * P.hd.K := by simp [outP, outQ, kb', eK]
    have hf := (hold_facts h).2.2 kb'
    have h5 : rd hd 5 = P.hd.K := h.par.2.2.2.2.1
    rw [eK] at hf
    obtain ⟨pv', k', kh', er⟩ := hb kb
    obtain rfl : k' = k := Option.some.inj (kh'.symm.trans kh)
    have hz' := hz
    rw [OutAt, if_pos kb', oq.1, oq.2] at hz'
    have w1 := wd_part (w8_iff.1 (c.share kb).2.1) 0 2816 46376 22528 (by decide) rfl rfl
    have w2 := wd_part (w8_iff.1 hz'.1) 0 2816 8192 22528 (by omega) rfl rfl
    vc_call ld_spec O Md.P size_zeros w1 bk.slice (by decide)
    have v1 := h_j_ld
    vc_call ld_spec O Md.P size_zeros w2 bs.slice (by decide)
    vc_call vsub_spec O Md.P v1 h_j_ld
    vc_call pack_spec O Md.P h_j_vsub (by rw [size_slice (by omega)]; decide +kernel) (by decide)
    obtain ⟨V, hV⟩ : ∃ V, V = form op.E P.out P.share.sec (.load k'.ρ P.hd.K) := ⟨_, rfl⟩
    have lV : V.Len (2816, 1536 * P.hd.K) := by
      rw [hV]; exact ⟨ot_length_tab .., by
        have : ∀ (F : Nat → Nat → Fq) (l : List Nat), (l.flatMap fun a => tab 1536 (F a)).length = 1536 * l.length := fun F l => by
          induction l with
          | nil => rfl
          | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, ot_length_tab, List.length_cons]; omega
        exact (this _ _).trans (by rw [List.length_range])⟩
    simp only [Nat.zero_add] at h_j_pack
    have sz := size_of_toList h_j_pack
    rw [length_encZ, show (tab 2816 _).length = 2816 by simp [tab], show lenZ Fields.P 2816 = 12672 by decide +kernel] at sz
    have h' := h.resx (size_splice (o := word hd 288 + rd res 0 + 64)) (bs.splice (packed_bnd h_j_pack))
    have hp := put_has (a := sx) (x := word hd 288 + rd res 0 + 64) h_j_pack (by omega)
    have fw := formw_spec O T (z := P.out) (key := P.share.sec) (x := word hd 288 + rd res 0 + 12736) hf.2.2.2.2.2.1 er
      (w4_iff.2 ((w4_iff.1 (show W4 sx (30720 + 27712 * P.hd.K) _ _ by
        rw [show 30720 + 27712 * P.hd.K = 8192 + 8 * (2816 + 3464 * P.hd.K) by omega]; exact hz'.2.2.1)).keep size_splice
          fun n _ _ => rd_splice_out (.inl (by omega)))) h'.bsx (by rw [size_splice]; omega)
    rw [← hV, ← h5] at fw
    vc_call fw
    obtain ⟨f1, f2, f3⟩ := h_j_formw
    rw [h5] at f1
    have h'' := h'.resx f1.1 f2
    have hb' : Has sx (word hd 288 + rd res 0 + 64) (body V) := by
      have ep : encP V.p = encZ (tab 2816 fun n => P.share.sec.p n - P.out.p n) := by rw [hV]; exact (encZ_P _).symm
      refine Has.append.2 ⟨?_, ?_⟩
      · rw [ep]
        refine hp.keep f1.1 fun n _ h2 => f1.2 n (.inl ?_)
        rw [length_encZ, show (tab 2816 _).length = 2816 by simp [tab], show lenZ Fields.P 2816 = 12672 by decide +kernel, Nat.add_assoc] at h2
        exact h2
      · rw [ep, length_encZ, show (tab 2816 _).length = 2816 by simp [tab], show lenZ Fields.P 2816 = 12672 by decide +kernel, Nat.add_assoc]
        exact f3
    have sy := say_spec O T (name := .load) (b := 9) (s := 1) (np := 2816) (nq := 1536 * P.hd.K) (v := V) (res := res) h'' g ⟨sk, bk⟩ c.pk ht ⟨rfl, trivial, by decide⟩
      lV (by decide) (fun _ => ⟨by decide, by omega, fun z => absurd kb z⟩) nofun rfl rfl hb' ⟨r1, rfl, r3⟩
    rw [← h5] at sy
    vc_call hold_spec O h''
    obtain rfl : _ = holdAt hd := h_j_hold
    vc_call sy
    obtain ⟨-, a1, a2, a3, a4⟩ := h_j_say
    simp only [if_true] at a4
    have ow : ownOf U { P with sent := V } cs.length = syms (P.at U).f V P.i := if_pos (.inr ⟨kb, c7⟩)
    have eV : form op.E P.out P.share.sec (.load (rhoAt P.hd.kh) P.hd.K) = V := by rw [hV, kh]; rfl
    vc
    exact ⟨h''.resx a1 a2, { P with sent := V }, { ent := V },
      tagsFor op U P P.th .load (syms (P.at U).f V), none, cs, by simp only [Spec.passed, kb, g.f, eV], rfl, rfl, rfl,
      by rw [ow]; exact a4,
      ⟨hq.1, by simp only [kb]; exact .inl c7, by
        have := syms_len (P.at U).f V P.i
        rw [lV.1, lV.2] at this
        rw [ow]; simp only [postLen, kb]; exact this,
        ⟨by simp [kb], fun _ _ => lV⟩, fun _ =>
        ((hz.stay h size_splice fun n _ _ => rd_splice_out (by omega)).stay h' f1.1 fun n _ _ => f1.2 n (by omega)).hold h'' a1
          fun n _ _ z => a3 n (by omega) z, fun _ => ⟨pv', k', kh, kp⟩, by simp [kb], by simp [kb], by simp [kb]⟩, nofun⟩
end Threshold.JPf
