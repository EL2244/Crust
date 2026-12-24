import MoulinProg.OTop
import MoulinProg.OLate
import MoulinProg.OForm3
import MoulinProg.OForm9
/-! The entry free. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem free_idle {pub sec inp msg priv coins : Vec} {R : Events → Prop} {u : Nat} (f : j_find.Does O [] [pub, inp] fun r _ => r = u)
    (h : u = 0 ∨ inp.size ≠ 48) (r : R [.commit (pub.toList, sec.toList), .reply [] []]) : j_free.Gives O [pub, sec, inp, msg, priv, coins] R := by
  vc_start
  vc_call f
  vc_step 1
  · vc
    exact r
  · omega
theorem j_free.none (o : Ops) (W : Num → Com) (U : Setup) (pub sec inp msg priv coins : Vec)
    (hr : Rep eng W U o Option.none (pub.toList, sec.toList)) :
    j_free.Gives O [pub, sec, inp, msg, priv, coins] fun tr => Idle (Rep eng W U o) (pub.toList, sec.toList) tr := by
  have h : pub.toList.headD 0 = 0 := hr.1
  have h0 : rd pub 0 = 0 := by rw [← getD_toList]; cases e : pub.toList <;> simp_all
  exact free_idle O (find_other O (by omega)) (.inl rfl) (idle_of (Rp := Rep eng W U o) (s := (pub.toList, sec.toList)) h hr)
theorem Rests.wide {R : Par} {as ts ns : List Nat} {sx sx' : Vec} (h : Rests R as ts ns 0 0 sx sx') (lo hi : Nat) : Rests R as ts ns lo hi sx sx' :=
  ⟨h.1, h.2.1, fun z a b c _ => h.2.2 z a b c (.inr (Nat.zero_le _))⟩
theorem key_eq {a b : Vec} {f : Nat → FP} {x : List FP} (ha : IsV a 10 f) (hx : x.length = 10) (hb : IsV b 10 (x.getD · 0)) : a = b ↔ x = tab 10 f := by
  constructor
  · rintro rfl
    refine List.ext_getElem (by simp [tab, hx]) fun n h1 h2 => ?_
    have e := (ha.get (show n < 10 by omega)).symm.trans (hb.get (show n < 10 by omega))
    simp only [tab, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at e
    exact (Fin.ext e).symm
  · rintro rfl
    refine vec_ext (ha.size.trans hb.size.symm) fun n hn => ?_
    have l : n < 10 := ha.size ▸ hn
    rw [ha.get l, hb.get l]; simp [tab, List.getD_eq_getElem?_getD, l]
theorem keyOf_tab (z : Sec) (n g : Nat) :
    tab 10 ((keyO z n (g / 2 ^ 1) (if g % 2 ^ 1 = 0 then 1 else if g % 2 ^ 1 = 1 then -1 else 0)).getD · 0) = keyOf z n g := by
  rw [show (if g % 2 ^ 1 = 0 then (1 : FP) else if g % 2 ^ 1 = 1 then -1 else 0) = if g % 2 = 0 then 1 else -1 by
    rw [Nat.pow_one]
    by_cases c : g % 2 = 0
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c, if_pos (by omega)], Nat.pow_one]
  unfold keyOf keyO tab
  refine List.map_congr_left fun i hi => ?_
  simp [List.getD_eq_getElem?_getD, List.mem_range.1 hi]
theorem free_core {os : Ops} (T : Tied O os) {U : Setup} {Q : SP} {V : List Nat} {rid : Y} {p0 s0 inp msg priv coins : Vec} {t : Nat} {φ : RPhase}
    (sh : Shown U Q V p0) (sz : Sizes U Q p0 s0) (fx : FCtx os U Q rid (hdOf p0) (sxOf s0) (ksOf s0) (word p0 9024)) (bp : Bnd p0 256)
    (bs : Bnd s0 256) (bi : Bnd inp 256) (hφ : Q.phases[t]? = Option.some φ ∧ φ.over = false) (ats : ∀ a ∈ nonces φ.I, Att Q a (sxOf s0) 0)
    (i48 : inp.size = 48) (f : j_find.Does O [] [p0, inp] fun r _ => r = t + 1) (R : Events → Prop)
    (r0 : (∀ x, valsRead 10 (inp.toList.drop 3) = Option.some x → rd inp 2 ≤ 1 → rd inp 1 < 2 * (nonces φ.I).length ∧ φ.r ≠ 3) →
      R [.commit (p0.toList, s0.toList), .reply [] []])
    (r1 : ∀ x, valsRead 10 (inp.toList.drop 3) = Option.some x → rd inp 2 ≤ 1 →
      (∀ pub' sec', 2 * (nonces φ.I).length ≤ rd inp 1 → PhAfter U Q { Q with phases := Q.phases.set t { φ with over := true } } V
        (nonces φ.I) (kitsOf V φ.I) [phNo φ.I] p0 s0 pub' sec' → R [.commit (pub'.toList, sec'.toList), .reply [] []]) ∧
      (∀ z : Vec, (∀ n, rd z n = 0) → rd inp 1 < 2 * (nonces φ.I).length → φ.r = 3 → x ≠ keyOf Q.out (phNo φ.I) (rd inp 1) →
        R [.reveal [0], .commit ((wr p0 0 6).toList, z.toList), .reply [] []]) ∧
      ∀ pub' sec' m (rv : List (List Nat)), rd inp 1 < 2 * (nonces φ.I).length → φ.r = 3 → x = keyOf Q.out (phNo φ.I) (rd inp 1) →
        m = (if rd inp 2 = 1 then shutOf os Q φ.I (.encResp (rd inp 1) (φ.picks.getD (rd inp 1) 0)) else []) → rv <+: [[1], m] →
        PhAfter U Q { Q with phases := Q.phases.set t { φ with over := true }, unused := returns (used Q) Q.unused φ.I (rd inp 1) } V
          (burnt Q φ.I (rd inp 1)) [] [] p0 s0 pub' sec' → R (rv.map .reveal ++ [.commit (pub'.toList, sec'.toList), .reply m []])) :
    j_free.Gives O [p0, s0, inp, msg, priv, coins] R := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, -⟩ := id sz
  have hx := fx.toHCtx
  have pa := sh.phases.2 _ φ hφ.1
  obtain ⟨-, t21, -, -, en⟩ := sh.place z1 ⟨by omega, bp⟩ hφ.1
  have lp : lenP 10 = 45 := rfl
  have zx := size_sxOf (show 85672 ≤ s0.size by omega)
  have sx : ∀ {s s' : Vec}, s.size = s0.size → s'.size = s0.size - 85672 → sxOf (splice s 85672 s') = s' := fun a b => by
    rw [sxOf, size_splice, a]; exact slice_splice_same b (by omega)
  have sr : (slice inp 3 45).toList = inp.toList.drop 3 := rest_slice i48
  vc_start
  vc_call f
  subst h_j_find
  vc_step 1
  · omega
  vc_step 1
  vc_call JPf.j_okp.spec O (slice inp 3 45) 10 0 16291530649 (size_slice (by omega)) (by omega) bi.slice (Nat.le_refl _)
  rw [bit_inst (d' := propDecidable _), segP_vals (s := slice inp 3 45) (n := 10) (size_slice (by omega)), sr] at h_j_okp
  vc_step 1
  · vc
    refine r0 fun x hk b => ?_
    rw [bit_pos ⟨x, hk⟩] at h_j_okp
    omega
  obtain ⟨κ, hk⟩ : ∃ x, valsRead 10 (inp.toList.drop 3) = Option.some x := Classical.byContradiction fun n => hc (.inr (by rw [h_j_okp]; exact bit_neg n))
  have b1 : rd inp 2 ≤ 1 := by omega
  obtain ⟨E1, E2, E3⟩ := r1 κ hk b1
  obtain ⟨l0, -, -, lq, -⟩ := pa.live hφ.2
  have l2 := pa.set.1
  have l3 := pa.set.2.1
  have n4 := en.shape.2.2.1
  have p24 := en.small.2.2
  clear r1 hc h_j_okp
  vc_step 3
  have ee : entry t = e := by rw [he, entry]; omega
  rw [ee] at l0 l2 l3 en
  rw [← hg] at E1 E2 E3 r0
  have ea := en.at'
  vc_step 2
  · vc_call Does.args O (erase_spec O hx en) _ _ rfl (by first | rfl | simp only [sxOf, hdOf])
    vc
    have so := sh.over (pub₁ := p0) z1 hφ.1 hφ.2 (by omega) ⟨rfl, fun _ _ => rfl⟩
    rw [ee] at so
    exact E1 _ _ (by omega) ⟨⟨size_wr, bp.wr (by decide)⟩, ⟨size_splice, bs.splice h_j_erase.2.1⟩, fun z hz => rd_wr_ne (by omega),
      fun z hz => rd_splice_out (.inl hz), so, by rw [sx rfl sz_sec']; exact h_j_erase.wide _ _⟩
  have hj : g < 2 * (nonces φ.I).length := by omega
  vc_step 2
  · vc
    exact r0 fun y _ _ => ⟨hj, by omega⟩
  have r3 : φ.r = 3 := by omega
  clear r0 E1
  have kx := valsRead_some.1 hk
  vc_step 2
  vc_call Does.args O (unpack_spec O Md.P (a := zeros 10) (s := slice inp 3 45) (l := κ) (n := 10) size_zeros (size_slice (by omega)) (by omega)
    (by rw [sr, encZ_P, kx.2]; exact List.prefix_refl _) (by decide)) _ _ rfl rfl
  vc_call Does.args O (owns_spec O T (a := zeros 7680) (y := zeros 128) fx ⟨size_zeros, Bnd.zeros (by decide)⟩ size_zeros p24) _ _
    (by rw [l3]) (by first | rfl | simp only [ksOf, hdOf])
  have xi : IsV (slice a 0 60) 60 (xiAt Q.out (phNo φ.I)) :=
    ⟨size_slice (by omega), fun n hn => by rw [rd_slice_lt hn, Nat.zero_add]; exact h_j_owns.2.2.2.1 n hn⟩
  clear h_j_owns
  vc_call Does.args O (key_spec O (y := zeros 10) (j := g / 2 ^ 1) (s := g % 2 ^ 1) size_zeros xi (by omega) (by omega)) _ _ (by rfl) (by rfl)
  have c1 : Bnd key (2 ^ 64) := h_j_key.bnd.mono (by decide)
  have c2 : Bnd x (2 ^ 64) := h_j_unpack.bnd.mono (by decide)
  vc_call j_same.spec O _ _ (h_j_key.size.trans h_j_unpack.size.symm) c1 c2
  have ke : key = x ↔ κ = keyOf Q.out (phNo φ.I) g := (key_eq h_j_key kx.1 h_j_unpack).trans (Iff.of_eq (congrArg (κ = ·) (keyOf_tab _ _ _)))
  rw [bit_inst (d' := propDecidable _), ke] at h_j_same
  vc_step 2
  · vc
    rw [hc]
    exact E2 _ (fun n => by first | exact rd_zeros | exact rd_wiped (by first | omega | (rw [size_slice (by omega)]; omega) | simp) n) hj r3
      fun q => by rw [@bit_pos _ (_) q] at h_j_same; omega
  have ex : κ = keyOf Q.out (phNo φ.I) g := Classical.byContradiction fun q => hc (h_j_same.trans (@bit_neg _ (_) q))
  rw [@bit_pos _ (_) ex] at h_j_same
  subst h_j_same
  clear E2 c1 c2 h_j_key h_j_unpack ke
  generalize em : (if rd inp 2 = 1 then shutOf os Q φ.I (.encResp g (φ.picks.getD g 0)) else []) = m at E3
  vc_step 2
  have e2 : load64_r = word p0 9008 := h_load64.1.trans word_slice
  vc
  vc_cutE (∃ rv : List (List Nat), tr = rv.map .reveal ∧ rv <+: [[1], m]) ∧ Bnd pub 256 ∧ Bnd sec 256 ∧ (∀ z, z < w → rd pub z = rd p0 z) ∧
    (l = m.length ∧ Has pub w m) ∧ (∀ z, z < 85672 → rd sec z = rd s0 z) ∧ Keeps (sxOf s0) (sxOf sec) (word p0 9024) (word p0 9024 + 32640)
  · vc_split
    · rw [if_pos (by omega)] at em
      vc_step 1
      have e3 : o = word p0 9024 := h_load64.1.trans word_slice
      have q := lq (by omega)
      have g6 : 1 * 2 ^ g < 256 := by
        have : 2 ^ g ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      vc_call Does.args O (encResps_spec O T (at0 := word p0 9024) (heads := 0) fx en ⟨q.1, q.2.1, q.2.2, z4⟩ ats xi ⟨Nat.le_refl _, by omega⟩ ⟨g6, by omega⟩) _ _
        (by rw [e3, data, show 24832 + 2048 * (t + 1) = 26880 + 2048 * t by omega, Nat.one_mul]) (by first | rfl | simp only [sxOf, ksOf, hdOf])
      have k1 : m.length = 5440 := by rw [← em]; exact encResp_len ..
      try dsimp only at h_j_encResps
      rw [Nat.one_mul, Nat.mul_zero, encResps_one (by omega), em] at h_j_encResps
      obtain ⟨-, -, k2, k3, k4⟩ := h_j_encResps
      have el : l = m.length := by omega
      have k5 : (slice sec' o l).toList = m := by rw [e3, el]; exact k4.slice
      vc
      refine ⟨⟨[[1], m], by first | (rw [k5]; rfl) | simp [k5], List.prefix_refl _⟩, bp.splice k3.slice, bs.splice k3, fun z hz => rd_splice_out (.inl hz),
        ⟨el, ?_⟩, fun z hz => rd_splice_out (.inl hz), by rw [sx rfl sz_sec']; exact k2⟩
      exact Has.of_slice' (n := l) (by rw [size_splice]; omega) (by rw [slice_splice_same (size_slice (by omega)) (by omega), k5])
    · rw [if_neg (by omega)] at em
      subst em
      vc
      exact ⟨⟨[[1]], rfl, [_], rfl⟩, bp, bs, fun _ _ => rfl, ⟨by show l = 0; omega, has_iff.2 ⟨by show w + 0 ≤ _; omega, nofun⟩⟩, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨⟨rv, rfl, pr⟩, a1, a2, a3, ⟨a4, a5⟩, a6, a7⟩ := hcut
  have sh' := sh.keep z1 sz_pub fun z hz => a3 z (by omega)
  have ss : (sxOf sec).size = (sxOf s0).size := a7.1
  have a8 := a5.1
  vc_call Does.args O (return_spec O (j := g) (hx.keep ⟨ss, a2.slice⟩) sh' ⟨by omega, a1⟩ hφ (by omega)) _ _ (by rw [ee]; try rfl)
    (by simp only [sxOf, hdOf, sz_sec])
  obtain ⟨q1, q2, q3, q4, q5⟩ := h_j_return
  have so := sh'.back z1 hφ.1 hφ.2 (by omega) ⟨q1, q3, q4⟩
  rw [ee] at so
  have hm : (slice pub w l).toList = m := by rw [a4]; exact (a5.keep q1 fun z _ _ => q3 z (by omega)).slice
  have z := E3 (wr pub (e + 1) 1) (splice sec 85672 sec') m rv hj r3 ex rfl pr ⟨⟨size_wr.trans (by omega), q2.wr (by decide)⟩, ⟨size_splice.trans sz_sec, a2.splice q5.2.1⟩,
    fun z hz => (rd_wr_ne (by omega)).trans ((q3 z (by omega)).trans (a3 z (by omega))),
    fun z hz => (rd_splice_out (.inl hz)).trans (a6 z hz), so, by
      rw [sx sz_sec (by omega)]
      exact ⟨q5.1.trans ss, q5.2.1, fun z b c d u => (q5.2.2 z b c d (.inr (Nat.zero_le _))).trans (a7.2 z (by omega))⟩⟩
  vc
  simpa only [hm, List.append_assoc, List.cons_append, List.nil_append] using z
end Threshold.JPf
