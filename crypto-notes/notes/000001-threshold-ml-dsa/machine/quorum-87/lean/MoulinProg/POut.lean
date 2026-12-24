import MoulinProg.POut1
/-! The packed batch: the Words of rounds 7 and 11, and the outputs. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem pwpub_spec {px inp : Vec} {o n : Nat} {l : List Fq} (bp : Bnd px 256) (sp : 292896 ≤ px.size) (sp' : px.size < 2 ^ 40) (bi : Bnd inp 256)
    (si : inp.size < 2 ^ 40) (hg : Has inp o (encQ l)) (hn : l.length = n) (h : n ≤ 65536) :
    j_pwpub.Does O [o, n] [px, inp] fun _ out => But (Ico 30752 292896) px (out 0) ∧ W4 (out 0) 30752 n (l.getD · 0) := by
  have hl : (encQ l).length = 3 * n := by rw [← encZ_Q, length_encZ, lenZ_Q, hn]
  have g1 := hg.1
  vc_start
  vc_for But (Ico 30752 292896) px₀ px ∧ W4 px 30752 t (l.getD · 0)
  · exact ⟨but_refl bp, by omega, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  · have e0 := (hg.get (k := 3 * t + 0) (by omega)).trans (encQ_getD (by omega) (by omega))
    have e1 := (hg.get (k := 3 * t + 1) (by omega)).trans (encQ_getD (by omega) (by omega))
    have e2 := (hg.get (k := 3 * t + 2) (by omega)).trans (encQ_getD (by omega) (by omega))
    have e3 : (l.getD t 0).val < 8380417 := val_lt _
    vc_call (ld3N O (slice inp (o + 3 * t) 3) (size_slice (by omega)) bi.slice).mono (P' := fun r _ => r = (l.getD t 0).val) fun r _ g => by
      rw [g, rd_slice_lt (by omega), rd_slice_lt (by omega), rd_slice_lt (by omega), Nat.add_assoc o, Nat.add_assoc o, Nat.add_assoc o, e0, e1, e2]
      omega
    subst h_j_ld3
    vc
    have b1 : Bnd px' 256 := Bnd.of_lt (by decide) fun i hi => by
      rw [rd_of_toList h_store32, List.getD_eq_getElem?_getD, tab, List.getElem?_map, List.getElem?_range (by omega)]
      exact Nat.mod_lt _ (by decide)
    have b2 := but_splice (o := 30752 + 4 * t) inv.1.bnd b1 (by omega)
    rw [sz_px'] at b2
    refine ⟨but_trans inv.1 b2 fun y hy => by unfold Ico at *; omega, wd_push (s := 4) inv.2 b2 (by omega) ?_⟩
    rw [le_same (c := px'.toList) (p := 0) fun k hk => by rw [getD_toList, getD_toList, rd_splice_add (by omega) (by omega), Nat.zero_add], h_store32]
    show 0 + (l.getD t 0).val / 256 ^ 0 % 256 * 256 ^ 0 + (l.getD t 0).val / 256 ^ 1 % 256 * 256 ^ 1 + (l.getD t 0).val / 256 ^ 2 % 256 * 256 ^ 2 +
      (l.getD t 0).val / 256 ^ 3 % 256 * 256 ^ 3 = _
    omega
    all_goals omega
  · vc
    exact inv
variable {R : Par} (hp : R.pk) (hR : R.Ok) {e me : Nat} {z sx inp : Vec} (hz : Dims R.task e me z) {cs : List Common} {o : Nat} {l : List FP}
include hp hR hz
section
variable (bi : Bnd inp 256) (si : inp.size < 2 ^ 40) (hg : Has inp o (encP l)) (hn : l.length = 248 * R.task.G * R.kap)
  (hw : (cs.getD 9 .nil).word = .vals l)
include bi si hg hn hw
theorem pbits_spec {px : Vec} (bp : Bnd px 256) (sp : 293408 ≤ px.size) (sp' : px.size < 2 ^ 40) : j_pbits.Does O [o] [px, z, inp] fun r out =>
    r = bit (∀ j, j < 2 * R.task.G → ∀ h, h < R.kap → R.opened cs j h = 0 ∨ R.opened cs j h = 1) ∧
    But (· < 80) px (out 0) ∧ ∀ a, a < R.T → rd (out 0) a = bit (R.cand cs a).isSome := by
  obtain ⟨-, g1, g2, g3, -, -, -, g7, g8, -, g10, -, -, g13, -, -, -, -, -, -, -, -, -, -, g26, -, g28, g29, -⟩ := hz.get
  obtain ⟨-, p36, p37, -, p39, -, -, p42, p43, p44, p45, p46, -⟩ := hz.places
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := sized hz
  obtain ⟨-, -, -, -, v0, v1, v2, v3, -, v4, v5, -⟩ := hz.vals
  obtain ⟨v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17⟩ := lay R.task e
  obtain ⟨-, vf, vk, vK, -⟩ := task_eq hp hR
  have sz := hz.size
  have bz := hz.bnd
  have v20 : rd z 7 ≤ 256 := by omega
  have v21 : 0 < rd z 7 := by omega
  have v22 : rd z 10 ≤ 122880 := by omega
  have v23 : rd z 3 ≤ 32 := by omega
  have v24 : rd z 2 ≤ 63 := by omega
  have v25 : rd z 13 ≤ 40 := by omega
  have v26 : rd z 8 ≤ 80 := by omega
  have c0 : R.task.κ * (248 * R.task.G) = l.length := by rw [hn, vk, Nat.mul_comm]
  have c1 : 2 * rd z 8 * rd z 2 = R.kap * (2 * R.task.G) := by rw [g8, g2, vk, Nat.mul_comm]
  have c2 : R.kap * (2 * R.task.G) ≤ l.length := by rw [← c0, vk]; exact Nat.mul_le_mul_left _ (by omega)
  have v27 : 0 < rd z 2 := by omega
  have eT : R.T = 80 := rfl
  have eN : nKit R.task.K = 80 := rfl
  vc_start
  vc
  vc_for ok = bit (∀ x, x < j → (l.getD x 0).val ≤ 1)
  · exact (bit_pos fun x hx => absurd hx (by omega)).symm
  · vc_call pgetN O hg (show j < l.length by omega) bi si _ rfl
    subst h_j_pget
    vc
    · exact (bit_neg fun h => absurd (h j (by omega)) (by omega)).symm
    · rw [inv]
      exact bit_iff (by rw [forall_lt_succ']; exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩)
  have hok := inv
  clear inv
  vc_for But (· < 80) px₀ px ∧ ∀ n, n < a → rd px n = bit (R.cand cs n).isSome
  · exact ⟨but_refl bp, fun n hn => absurd hn (by omega)⟩
  · have a0 : a < R.T := by omega
    have a1 : a / R.kap < R.task.G := Index.div_lt_of_lt_mul' (by have := R.task.coverT; rw [← vk]; omega)
    have a2 : a % R.kap < R.kap := Nat.mod_lt _ (by omega)
    have a3 := Index.divmod_lt a2 (show 2 * (a / R.kap) < 2 * R.task.G by omega)
    have a4 := Index.divmod_lt a2 (show 2 * (a / R.kap) + 1 < 2 * R.task.G by omega)
    have a5 := cand_val (R := R) hw a0
    have a6 : rd z 2 = R.kap := by omega
    have a7 : R.kap * (2 * (a / R.kap) + 1) = R.kap * (2 * (a / R.kap)) + R.kap := Nat.mul_succ ..
    have a8 : a / rd z 2 ≤ 80 := Nat.le_trans (Nat.div_le_self ..) (by omega)
    have a9 : a % rd z 2 ≤ 63 := by rw [a6]; omega
    have sq := inv.1.size
    vc
    rw [a6] at ht
    vc_call pgetN O hg (show R.kap * (2 * (a / R.kap)) + a % R.kap < l.length by omega) bi si _ ht
    vc_call pgetN O hg (show R.kap * (2 * (a / R.kap) + 1) + a % R.kap < l.length by omega) bi si _ (by omega)
    subst h_j_pget h_j_pget_0
    vc
    have e1 := bit_le (p := (R.cand cs a).isSome)
    rw [bit_iff a5.symm]
    refine ⟨but_wr inv.1 hi_a (by omega), fun n hn => ?_⟩
    by_cases h : n = a
    · rw [h, rd_wr_same (by omega)]
    · rw [rd_wr_ne h]; exact inv.2 n (by omega)
    all_goals omega
  · vc
    refine ⟨hok.trans (bit_iff ⟨fun h j hj g hg => ?_, fun h x hx => ?_⟩), inv.1, fun a ha => inv.2 a (by omega)⟩
    · rw [opened_eq hw, ← val_le_one]
      exact h _ (c1 ▸ Index.divmod_lt hg hj)
    · have := h (x / R.kap) (Index.div_lt_of_lt_mul' (c1 ▸ hx)) (x % R.kap) (Nat.mod_lt _ (by omega))
      rwa [opened_eq hw, Nat.div_add_mod, ← val_le_one] at this
theorem ptd_spec {b : Nat → FP} (hr : Room R.task e sx) (hb : W8 sx (xB R.task e) (nW R.task + 12) b) : j_ptd.Does O [o] [sx, z, inp] fun _ out =>
    But (Ico (xD R.task e) (xC R.task e)) sx (out 0) ∧ W8 (out 0) (xD R.task e) (R.kap * (248 * R.task.G)) fun n =>
      evA b ((R.lay cs).tdA (n % (248 * R.task.G)) (n / (248 * R.task.G))) := by
  obtain ⟨-, g1, g2, g3, -, -, -, g7, g8, -, g10, -, -, g13, -, -, -, -, -, -, -, -, -, -, g26, -, g28, g29, -⟩ := hz.get
  obtain ⟨-, p36, p37, -, p39, -, -, p42, p43, p44, p45, p46, -⟩ := hz.places
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := sized hz
  obtain ⟨-, -, -, -, v0, v1, v2, v3, -, v4, v5, -⟩ := hz.vals
  obtain ⟨v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17⟩ := lay R.task e
  obtain ⟨-, vf, vk, vK, -⟩ := task_eq hp hR
  have sz := hz.size
  have bz := hz.bnd
  have ss := hr.small
  have st := hr.top
  have v20 : rd z 7 ≤ 256 := by omega
  have v21 : 0 < rd z 7 := by omega
  have v22 : rd z 10 ≤ 122880 := by omega
  have v23 : rd z 3 ≤ 32 := by omega
  have v24 : rd z 2 ≤ 63 := by omega
  have v25 : rd z 13 ≤ 40 := by omega
  have v26 : rd z 8 ≤ 80 := by omega
  have c0 : R.task.κ * (248 * R.task.G) = l.length := by rw [hn, vk, Nat.mul_comm]
  vc_start
  vc_for But (Ico (xD R.task e) (xC R.task e)) sx₀ sx ∧ W8 sx (xD R.task e) (248 * R.task.G * g) fun n =>
    evA b ((R.lay cs).tdA (n % (248 * R.task.G)) (n / (248 * R.task.G)))
  · exact ⟨but_refl hr.bnd, w8_nil (by omega)⟩
  · vc_for But (Ico (xD R.task e) (xC R.task e)) sx_0 sx ∧ W8 sx (xD R.task e) (248 * R.task.G * g + j) fun n =>
      evA b ((R.lay cs).tdA (n % (248 * R.task.G)) (n / (248 * R.task.G)))
    · exact inv
    · have c1 : j < 248 * R.task.G := by omega
      have c2 : g < R.task.κ := by omega
      have c3 := Index.divmod_lt c2 c1
      have c4 := Index.divmod_lt c1 c2
      have c5 := Nat.mul_comm (248 * R.task.G) R.task.κ
      have bg : g < 63 := by omega
      have bj : j < 19840 := by omega
      have c6 : evA b ((R.lay cs).tdA ((248 * R.task.G * g + j) % (248 * R.task.G)) ((248 * R.task.G * g + j) / (248 * R.task.G))) =
          if j < 2 * R.task.G then l.getD (R.task.κ * j + g) 0 else b (R.task.un (R.task.n11 j) g) + l.getD (R.task.κ * j + g) 0 := by
        rw [Index.divmod_mod _ c1, Index.divmod_div _ c1, td_val, lay_word, opened_eq hw, vk]
      vc_call pgetN O hg (show R.task.κ * j + g < l.length by omega) bi si _ (by rw [g2])
      subst h_j_pget
      vc_split
      · vc_call pushN O inv ss (by omega) (fun y h1 h2 => by unfold Ico; omega) _ _ _ p46 (by rw [g8]) (by rw [c6, if_pos (by omega)])
        vc
        exact h_j_pput
        all_goals first | omega | (simp only [Ico]; omega) | (simp only [g2, g3, g7, g8, g10, g13]; omega)
      · have c7 : R.task.n11 j < R.task.wd * R.task.nun := by have := R.task.nun_cover; unfold Index.Task.n11; omega
        have c8 := R.task.un_lt c7 c2
        vc_call punN O hz c7 c2 _ _ (by rw [g7, g13, g8]; rfl) rfl
        subst h_j_pun
        vc_call pwN O (wd_but (s := 8) hb inv.1 fun x h1 h2 => by unfold Ico; omega) inv.1.bnd (by omega) (show _ < nW R.task + 12 by omega) _ _ p36 rfl
        subst h_j_pw
        vc_call addN O _ _ _ _ rfl rfl
        subst h_j_add
        vc_call pushN O inv ss (by omega) (fun y h1 h2 => by unfold Ico; omega) _ _ _ p46 (by rw [g8]) (by rw [c6, if_neg (by omega)])
        vc
        exact h_j_pput
        all_goals first | omega | (simp only [Ico]; omega) | (simp only [g2, g3, g7, g8, g10, g13]; omega)
      all_goals first | omega | (simp only [Ico]; omega) | (simp only [g2, g3, g7, g8, g10, g13]; omega)
    · vc
      rw [g8] at inv
      exact inv
  · vc
    rw [g2, Nat.mul_comm, vk] at inv
    exact inv
end
theorem pout_spec {b : Nat → FP} {u : Nat → Fq} {lv cd : Vec} (he : e = eOf R) (hr : Room R.task e sx) (hb : W8 sx (xB R.task e) (nW R.task + 12) b)
    (hq : W4 sx (xQ R.task e) R.task.n2 u) (hn : Nonces R e cs b sx)
    (hu : W8 sx (xU R.task e) (648 * R.K) fun t => b (oU R.task + t) + Par.uSum cs t)
    (ht : W8 sx (xD R.task e) (R.kap * (248 * R.task.G)) fun n => evA b ((R.lay cs).tdA (n % (248 * R.task.G)) (n / (248 * R.task.G))))
    (hl : R.task.Live (R.live cs)) (h1 : lv.size = 32) (h2 : ∀ a, a < R.K → rd lv a = R.live cs a) (h3 : cd.size = 80) (h4 : Bnd cd 256)
    (h5 : ∀ a, a < R.T → rd cd a = bit (R.cand cs a).isSome) :
    j_pout.Does O [] [sx, z, lv, cd] fun _ out => But (Ico 8192 e) sx (out 0) ∧ OutAt R (R.outP cs b u) (out 0) := by
  obtain ⟨-, g1, g2, g3, -, -, -, g7, g8, -, g10, -, -, g13, -, -, -, -, -, -, -, -, -, -, g26, -, g28, g29, -⟩ := hz.get
  obtain ⟨-, p36, p37, -, p39, -, -, p42, p43, p44, p45, p46, -⟩ := hz.places
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := sized hz
  obtain ⟨-, -, -, -, v0, v1, v2, v3, -, v4, v5, -⟩ := hz.vals
  obtain ⟨v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17⟩ := lay R.task e
  obtain ⟨-, vf, vk, vK, -⟩ := task_eq hp hR
  have sz := hz.size
  have bz := hz.bnd
  have ss := hr.small
  have st := hr.top
  have v20 : rd z 7 ≤ 256 := by omega
  have v21 : 0 < rd z 7 := by omega
  have v22 : rd z 10 ≤ 122880 := by omega
  have v23 : rd z 3 ≤ 32 := by omega
  have v24 : rd z 2 ≤ 63 := by omega
  have v25 : rd z 13 ≤ 40 := by omega
  have v26 : rd z 8 ≤ 80 := by omega
  obtain ⟨-, m2, -⟩ := hz.more
  have vW : R.task.w = R.S.length := (task_eq hp hR).2.2.2.2.1
  have hm := hz.hm
  have hwm := R.task.hwm
  have eT : R.T = 80 := rfl
  have eN : nKit R.task.K = 80 := rfl
  have m5 : nExt R.K R.S.length ≤ 192850 := nExt_le (by omega)
  have eX : nExt R.task.K R.task.w = nExt R.K R.S.length := by rw [vK, vW]
  have eU : kitAt R = 38912 + 51264 * R.K := by simp only [kitAt, outP, outQ, hp.1]; omega
  have eK : 38912 + 51264 * R.K + 1968 * R.T + 8 * nExt R.K R.S.length ≤ eOf R := by simp only [eOf, outEnd, extAt, eU, hp.1, if_true]; omega
  have eX' : oX R.task = oU R.task + 648 * R.task.K := rfl
  have a9 : ∀ a, a < R.K → rd lv a < R.task.Kc := fun a a0 => by rw [h2 a a0]; exact hl.lt a (by omega)
  refine (pout_gen O (K := R.K) (X := nExt R.K R.S.length) (zp := (R.outP cs b u).p) (zn := fun a n => (R.outP cs b u).p (E2E.base a + n))
    (zt := fun t n => (R.outP cs b u).p (E2E.base t + 4488 + n)) (zx := fun n => (R.outP cs b u).p (E2E.xb + 8192 * (n / xs R) + n % xs R))
    (zq := (R.outP cs b u).q) hr.bnd ss sz bz (g3.trans vK) (by omega) (by omega) v24 v26 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) h1 (fun a a0 => by have := a9 a a0; omega) h3 h4 ?_ ?_ (fun a a0 hc => ?_) (fun a a0 hc => ?_)
    fun a a0 => ?_).mono fun _ out g => ⟨g.1, ?_⟩
  · rw [p36, g28]
    refine (Wd.sub (s := 8) hb (k := oS R.task) (m := 3840) (by omega)).congr fun k hk => ?_
    simp only [Par.outP]
    rw [if_pos hk]
  · rw [p36, g29, ← vK, ← eX', vK]
    exact (Wd.sub (s := 8) hb (k := oX R.task) (m := nExt R.K R.S.length) (by omega)).congr fun k hk => (out_x b u hk (by omega)).symm
  · have ec : R.candP cs a = none := by
      have a7 := h5 a a0
      rw [hc] at a7
      exact Option.not_isSome_iff_eq_none.1 (bit_eq_zero.1 a7.symm)
    exact fun m hm => by rw [out_t b u a0 hm, ec]
  · have a1 : a / R.kap < R.task.G := Index.div_lt_of_lt_mul' (by have := R.task.coverT; rw [← vk]; omega)
    have a2 : a % R.kap < R.task.κ := by rw [vk]; exact Nat.mod_lt _ (by omega)
    have ec : R.candP cs a = some (2 * (a / R.kap)) := by
      cases ec : R.candP cs a with
      | none => exact absurd ((h5 a a0).trans (bit_neg (by rw [Par.cand, ec]; nofun))) hc
      | some t => rw [cand_eq ec]
    have c1 := row_le (n := 248 * R.task.G) a2
    rw [p46, g8, g2, vk]
    refine (Wd.sub (s := 8) ht (m := 246) (by rw [← vk]; rw [← vk] at c1 a1; omega)).congr fun k hk => ?_
    have c5 : 2 * R.task.G + 246 * (a / R.kap) + k < 248 * R.task.G := by omega
    rw [out_t b u a0 hk, ec]
    dsimp only
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (2 * R.task.G), Index.divmod_mod _ c5, Index.divmod_div _ c5,
      show 123 * (2 * (a / R.kap)) = 246 * (a / R.kap) by omega]
  · refine ⟨fun s hs i x hi hx => (ppolyx_spec O hp hR hz (room_but hr hs) hx (wd_but (s := 8) hn hs fun x h1 h2 => by unfold Ico; omega) a0 hi).mono
      fun _ _ g => IsV.congr g fun j hj => ?_, ?_, ?_⟩
    · rw [out_p b u a0 (by omega) (by omega)]; exact (if_pos (by omega)).symm
    · rw [p44, show 5184 * a = 8 * (648 * a) by omega]
      refine (Wd.sub (s := 8) hu (k := 648 * a) (m := 648) (by omega)).congr fun k hk => ?_
      rw [out_p b u a0 (by omega) (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    · have := a9 a a0
      rw [p37, show 15360 * rd lv a = 4 * (3840 * rd lv a) by omega]
      refine (Wd.sub (s := 4) hq (m := 3840) (by omega)).congr fun k hk => ?_
      rw [out_q b u a0 hk, ← h2 a a0]
  · obtain ⟨-, o1, o2, o3, o4, o5⟩ := g
    simp only [OutAt, hp.1, if_true, extAt, eU, outP, outQ]
    rw [show 8192 + 8 * (3840 + 4488 * R.K) = 38912 + 35904 * R.K by omega, eT]
    exact ⟨o1, o2, o3, o4, o5⟩
omit hz in
/-- The private values lie beyond all places of OutAt. -/
theorem outAt_priv {z : Sec} {v : View} {i : Place} {sx : Vec} (h : OutAt R z sx) : OutAt R (z.add (R.priv v i)) sx := by
  have k := (hR.K_ok hp.1).1
  have hT : R.T = 80 := rfl
  have hS : R.S.length ≤ 128 := by have := task_eq hp hR; have := R.task.hwm; omega
  have p0 : ∀ n, n < pv → (z.add (R.priv v i)).p n = z.p n := fun n hn => by
    simp only [Sec.add, Par.priv, privAt]; rw [if_pos hp.1, if_pos hn]; grind
  have q0 : (z.add (R.priv v i)).q = z.q := funext fun n => by simp only [Sec.add, Par.priv]; grind
  have e : pv = 673664 := rfl
  have x0 : E2E.xb = 411520 := rfl
  simp only [OutAt, hp.1, if_true] at h ⊢
  obtain ⟨o1, o2, o3, o4, o5⟩ := h
  refine ⟨Wd.congr (s := 8) o1 fun n hn => (p0 _ (by omega)).symm, fun a ha => Wd.congr (s := 8) (o2 a ha) fun n hn => (p0 _ (by unfold E2E.base; omega)).symm,
    q0 ▸ o3, fun a ha => Wd.congr (s := 8) (o4 a ha) fun n hn => (p0 _ (by unfold E2E.base; omega)).symm, Wd.congr (s := 8) o5 fun n hn => (p0 _ ?_).symm⟩
  have s0 : 0 < xs R := by unfold xs; omega
  have s1 : n % xs R < xs R := Nat.mod_lt _ s0
  have s2 : n / xs R < 24 := (Nat.div_lt_iff_lt_mul s0).2 hn
  have s3 : xs R = 10 := rfl
  omega
omit hz in
/-- The outputs read the replies up to round 11 only. -/
theorem out_congr {o : Ops} {k : Key} {v : View} {i : Place} {tr : List Reply} (h : 10 ≤ tr.length) (l : List Reply) {px sx : Vec}
    (ho : OutAt R (R.outP (tr.map (·.com)) (R.onW (vw v.s) i tr) (R.onQ (vw v.s) i tr)) sx) : OutAt R (R.out v i (tr ++ l)) sx := by
  have a : (tr ++ l).headD .nil = tr.headD .nil := by cases tr with | nil => cases h | cons _ _ => rfl
  have c : (tr ++ l).getD 4 .nil = tr.getD 4 .nil := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  have e1 : R.onW v i (tr ++ l) = R.onW (vw v.s) i tr := funext fun n => by simp only [Par.onW, a, c, vw]
  have e2 : R.onQ v i (tr ++ l) = R.onQ (vw v.s) i tr := funext fun n => by simp only [Par.onQ, a, vw]
  have e3 : R.out v i (tr ++ l) = (R.outP ((tr ++ l).map (·.com)) (R.onW v i (tr ++ l)) (R.onQ v i (tr ++ l))).add (R.priv v i) := by
    simp only [Par.out, hp.1]
  rw [e3, e1, e2, (late_congr (com_append (by omega)) (com_append (by omega)) (com_append (by omega))).2]
  exact outAt_priv hp hR ho
omit hz in
theorem kept_of {o : Ops} {k : Key} {tr : List Reply} (h : 10 ≤ tr.length) (l : List Reply) {px : Vec}
    (h1 : ∀ a, a < R.T → rd px a = bit (R.cand (tr.map (·.com)) a).isSome)
    (h2 : W4 px 30752 (2048 * R.K) fun n => wpub (fun _ _ => 0) R (tr.map (·.com)) (n / 2048) (n % 2048)) :
    Kept o R k ((tr ++ l).map (·.com)) px := by
  refine ⟨fun _ => ⟨fun a ha => ?_, Wd.congr (s := 4) h2 fun n _ => ?_⟩, fun e => absurd (hp.1.symm.trans e) nofun⟩
  · rw [h1 a ha, Par.cand, Par.cand,
      (late_congr (R := R) (com_append (tr := tr) (l := l) (by omega)) (com_append (by omega)) (com_append (by omega))).1]
  · simp only [wpub, com_append (l := l) (show 5 < tr.length by omega)]
end Threshold.JPf.Pk
