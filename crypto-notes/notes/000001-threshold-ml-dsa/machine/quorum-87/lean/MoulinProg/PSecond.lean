import MoulinProg.PSecond2
/-! The packed batch: the nonces and the second list of products. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

/-- The shares of the nonces stand slot by slot. -/
abbrev Nonces (R : Par) (e : Nat) (cs : List Common) (b : Nat → FP) (sx : Vec) : Prop :=
  W8 sx (xN R.task e) (R.kap * R.task.b) fun n => evA b ((R.lay cs).ncA (n % R.task.b) (n / R.task.b))
variable {R : Par} (hp : R.pk) (hR : R.Ok) {e me : Nat} {z sx : Vec} (hz : Dims R.task e me z) (hr : Room R.task e sx) {cs : List Common}
  {b : Nat → FP} (hb : W8 sx (xB R.task e) (nW R.task + 12) b)
include hp hR hz hr hb

theorem phat_spec : j_phat.Does O [] [sx, z] fun _ out => But (Ico (xH R.task e) (xX R.task e)) sx (out 0) ∧
    W8 (out 0) (xH R.task e) (3840 * R.task.Kc) fun n => b (R.xAt n) := by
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
  vc_start
  vc_for But (Ico (xH R.task e) (xX R.task e)) sx₀ sx ∧ W8 sx (xH R.task e) (256 * u) fun n => b (R.xAt n)
  · exact ⟨but_refl hr.bnd, w8_nil (by omega)⟩
  · have bu : u < 600 := by omega
    vc_for But (Ico (xH R.task e) (xX R.task e)) sx_0 sx ∧ W8 sx (xH R.task e) (256 * u + j) fun n => b (R.xAt n)
    · exact inv
    · have c1 : R.task.c * u + j % R.task.c < R.task.wd * R.task.nun := by
        have a1 := Index.divmod_lt (Nat.mod_lt j R.task.c_pos) (show u < 15 * R.task.Kc by omega)
        have a2 := R.task.nun_cover
        have a3 : R.task.c * (15 * R.task.Kc) = 15 * R.task.c * R.task.Kc := by grind
        omega
      have c2 : j / R.task.c < R.task.κ := Index.div_lt_of_lt_mul' (by have := R.task.cover; rw [Nat.mul_comm]; omega)
      have c3 := R.task.un_lt c1 c2
      have c4 : R.xAt (256 * u + j) = R.task.un (R.task.c * u + j % R.task.c) (j / R.task.c) := by
        simp only [Par.xAt, Index.Task.crd]
        rw [show 15 * ((256 * u + j) / 3840) + (256 * u + j) % 3840 / 256 = u by omega, show (256 * u + j) % 3840 % 256 = j by omega]
      vc_call punN O hz c1 c2 _ _ (by rw [g7]) (by rw [g7])
      subst h_j_pun
      vc_call pwN O (wd_but (s := 8) hb inv.1 fun x h1 h2 => by unfold Ico; omega) inv.1.bnd (by omega) (show _ < nW R.task + 12 by omega) _ _ p36 rfl
      subst h_j_pw
      vc_call pushN O inv ss (by omega) (fun y h1 h2 => by unfold Ico; omega) _ _ _ p39 rfl (by rw [c4])
      vc
      exact h_j_pput
      all_goals first | omega | (simp only [Ico]; omega) | (simp only [g2, g3, g7, g8, g10, g13]; omega)
    · vc
      exact inv
  · vc
    rw [show 3840 * R.task.Kc = 256 * (15 * rd z 13) by omega]
    exact inv
theorem pnc_spec {lv : Vec} (hl : R.task.Live (R.live cs)) (hv : lv.size = 32) (he : ∀ t, t < R.task.K → rd lv t = R.live cs t) :
    j_pnc.Does O [] [sx, z, lv] fun _ out => But (Ico (xN R.task e) (xD R.task e)) sx (out 0) ∧ Nonces R e cs b (out 0) := by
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
  vc_start
  vc_for But (Ico (xN R.task e) (xD R.task e)) sx₀ sx ∧ W8 sx (xN R.task e) (R.task.b * g) fun n => evA b ((R.lay cs).ncA (n % R.task.b) (n / R.task.b))
  · exact ⟨but_refl hr.bnd, w8_nil (by omega)⟩
  · vc_for But (Ico (xN R.task e) (xD R.task e)) sx_0 sx ∧
      W8 sx (xN R.task e) (R.task.b * g + p) fun n => evA b ((R.lay cs).ncA (n % R.task.b) (n / R.task.b))
    · exact inv
    · have c0 : p < R.task.b := by omega
      have c2 : g < R.task.κ := by omega
      have c1 : R.task.n6 (R.live cs) p < R.task.wd * R.task.nun := by
        have := R.task.n6_lt hl c0; have := R.task.nun_cover; omega
      have c3 := R.task.un_lt c1 c2
      have c5 := Index.divmod_lt c2 c0
      have c6 := Index.divmod_lt c0 c2
      have c7 := Nat.mul_comm R.task.b R.task.κ
      have hb' := wd_but (s := 8) hb inv.1 fun x h1 h2 => by unfold Ico; omega
      have bg : g < 63 := by omega
      have bp : p < 122880 := by omega
      vc_call (pn6_spec O hz hl hv he c0).mono fun r _ h => h.1
      subst h_j_pn6
      vc_call punN O hz c1 c2 _ _ rfl rfl
      subst h_j_pun
      vc_call pwN O hb' inv.1.bnd (by omega) (show _ < nW R.task + 12 by omega) _ _ p36 rfl
      subst h_j_pw
      vc_call pwN O hb' inv.1.bnd (by omega) (show baseW R.task + R.task.κ * p + g < nW R.task + 12 by omega) _ _ p36 (by rw [g26, g2])
      subst h_j_pw
      vc_call addN O _ _ _ _ rfl rfl
      subst h_j_add
      vc_call pushN O inv ss (by omega) (fun y h1 h2 => by unfold Ico; omega) _ _ _ p45 (by rw [g10])
        (by rw [Index.divmod_mod _ c0, Index.divmod_div _ c0, nc_val]; rfl)
      vc
      exact h_j_pput
      all_goals first | omega | (simp only [Ico]; omega) | (simp only [g2, g3, g7, g8, g10, g13]; omega)
    · vc
      rw [g10] at inv
      exact inv
  · vc
    rw [g2, Nat.mul_comm, vk] at inv
    exact inv
omit hb in
theorem ppolyx_spec {x : Vec} {a k : Nat} (hx : x.size = 256) (hn : Nonces R e cs b sx) (ha : a < R.K) (hk : k < 15) :
    j_ppolyx.Does O [15 * a + k] [x, sx, z] fun _ out =>
      IsP (out 0) 256 fun j => evA b ((R.lay cs).ncA (R.task.crd a (256 * k + j)).1 (R.task.crd a (256 * k + j)).2) := by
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
  vc_start
  vc_for Fill x x₀ (fun j => (evA b ((R.lay cs).ncA (R.task.crd a (256 * k + j)).1 (R.task.crd a (256 * k + j)).2)).val) j
  · exact Fill.start
  · have c0 : (R.task.crd a (256 * k + j)).1 < R.task.b := R.task.crd_lt (show a < R.task.K by omega) (by omega)
    have c2 := R.task.crd_slot_lt a (256 * k + j)
    have c6 := Index.divmod_lt c0 c2
    have c7 : R.kap * R.task.b = R.task.b * R.task.κ := by rw [Nat.mul_comm, vk]
    have c8 : R.task.crd a (256 * k + j) = (R.task.c * (15 * a + k) + j % R.task.c, j / R.task.c) := by
      rw [Index.Task.crd, show (256 * k + j) / 256 = k by omega, show (256 * k + j) % 256 = j by omega]
    have ba : a < 32 := by omega
    have bj : j / rd z 7 ≤ 256 := Nat.le_trans (Nat.div_le_self ..) (by omega)
    vc_call pwN O hn hr.bnd ss (c7 ▸ c6) _ _ p45 (by rw [g10, g7, c8, Nat.add_assoc])
    subst h_j_pw
    vc
    refine inv.wr (by omega) ?_
    rw [Index.divmod_mod _ c0, Index.divmod_div _ c0]
    all_goals first | omega | (simp only [Ico]; omega) | (simp only [g2, g3, g7, g8, g10, g13]; omega)
  · vc
    exact inv.is (by omega)
theorem plogu_spec (hn : Nonces R e cs b sx) : j_plogu.Does O [] [sx, z] fun _ out => But (Ico (xX' R.task e) (xU R.task e)) sx (out 0) ∧
    W8 (out 0) (xX' R.task e) (9720 * R.K) (fun t => ((prods2 (R.lay cs) b).getD t (0, 0)).1) ∧
    W8 (out 0) (xY' R.task e) (9720 * R.K) fun t => ((prods2 (R.lay cs) b).getD t (0, 0)).2 := by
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
  rw [← vK]
  exact plogu_gen O hr.bnd ss sz bz g3 l7 p36 g28 p42 p43 v12 v13 (by omega) hb (by omega)
    (fun s hs a i x ha hi hx => ppolyx_spec O hp hR hz (room_but hr hs) hx (wd_but (s := 8) hn hs fun x h1 h2 => by unfold Ico; omega) (vK ▸ ha) hi)
    fun a k i ha hk hi => by rw [prods2_get cs b ha hk hi]; exact ⟨rfl, rfl⟩
theorem psumu_spec {o : Ops} (hO : Tied O o) {i : Place} {rid : Y} {s : Strm} {key : E2E.Vec} {hd ks : Vec} {x : Nat} (hh : Params R i hd)
    (hk : Keys o R i rid s key hd ks) (hi : i ∈ R.D) (hx : W8 sx (xX' R.task e) (9720 * R.K) fun t => ((prods2 (R.lay cs) b).getD t (0, 0)).1)
    (hy : W8 sx (xY' R.task e) (9720 * R.K) fun t => ((prods2 (R.lay cs) b).getD t (0, 0)).2) (h1 : top R.task e ≤ x) (h2 : x + 2916 * R.K ≤ sx.size) :
    j_psumu.Does O [x] [sx, z, hd, ks] fun _ out => But (fun y => Ico (xU R.task e) (xN R.task e) y ∨ Ico x (x + 2916 * R.K) y) sx (out 0) ∧
      Has (out 0) x (encP (addPad s.p (.show 7) R.D i (tab (648 * R.task.K) fun t =>
        R.wt ptP i * ((R.lay cs).C.uval t (fun n _ => b n) 0 - b (oU R.task + t))))) := by
  obtain ⟨xo, rfl⟩ : ∃ xo, xo = x := ⟨x, rfl⟩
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
  obtain ⟨em, -, -, -, -, hm, -, -, eD, -, hn, h128, -⟩ := task_eq hp hR
  obtain ⟨-, -, -, -, hpt⟩ := pos_iff hp hR hh.me
  have hw := R.task.hw
  have hwm := R.task.hwm
  have bf : rd z 1 ≤ 128 := by omega
  vc_start
  vc_call args (wt_spec O Md.P hh (n := 2 * R.f + 1) (by omega) (by omega) hn
    (distinct_pt Md.P (hn.sublist (List.take_sublist ..)) (.inl fun j hj => h128 j (List.mem_of_mem_take hj)))) (by rw [g1, vf])
  rw [← eD] at h_j_wt
  vc_for But (Ico (xU R.task e) (xN R.task e)) sx₀ sx ∧ W8 sx (xU R.task e) t fun t =>
    R.wt ptP i * ((R.lay cs).C.uval t (fun n _ => b n) 0 - b (oU R.task + t))
  · exact ⟨but_refl hr.bnd, w8_nil (by omega)⟩
  · have bt : t < 20736 := by omega
    vc_call (fun (v : Vec) (hv : v.size = 15) => args (ldN O Md.P _ 15 _ _ (15 * t) sx v (slice sx (rd z 42 + 120 * t) 120) hv
      (wd_but (s := 8) hx inv.1 fun x h1 h2 => by unfold Ico; omega) inv.1.bnd (by omega) (by rw [p42, show 120 * t = 8 * (15 * t) by omega]) (by decide)) rfl)
    vc_call (fun (v : Vec) (hv : v.size = 15) => args (ldN O Md.P _ 15 _ _ (15 * t) sx v (slice sx (rd z 43 + 120 * t) 120) hv
      (wd_but (s := 8) hy inv.1 fun x h1 h2 => by unfold Ico; omega) inv.1.bnd (by omega) (by rw [p43, show 120 * t = 8 * (15 * t) by omega]) (by decide)) rfl)
    vc_call dotU O h_j_ld_0 h_j_ld (by decide)
    rw [uval_eq cs b (by omega)] at h_j_dot1
    vc_call upN O _ _ h_j_dot1
    rw [sc_inv] at h_j_up
    vc_call pwN O (wd_but (s := 8) hb inv.1 fun x h1 h2 => by unfold Ico; omega) inv.1.bnd (by omega)
      (show oU R.task + t < nW R.task + 12 by omega) _ _ p36 (by rw [g29])
    vc_call subN O _ _ _ _ h_j_up h_j_pw
    vc_call montN O _ (R.wt ptP i) _ _ h_j_sub h_j_wt
    vc_call pushN O inv ss (by omega) (fun y h1 h2 => by unfold Ico; omega) _ _ _ p44 rfl h_j_mont
    vc
    exact h_j_pput
    all_goals first | omega | (simp only [Ico]; omega) | (simp only [g2, g3, g7, g8, g10, g13]; omega)
  · rw [g3] at inv
    have w0 := Wd.slice (s := 8) inv.2 (u := xU R.task e) (l := 5184 * R.task.K) (Nat.le_refl _) (by omega) (by omega)
    rw [Nat.sub_self, ← p44, ← g3] at w0
    vc_call args (padw_spec O hO Md.P hh hk.rid_at hk.size hk.bnd (n := 2 * R.f + 1) (by omega) (by omega)
      (hk.pads (l := .show 7) (fun j hj => hpt j (List.mem_of_mem_take hj)) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨7, by decide, rfl⟩))).1
      (by rw [size_slice (by omega)]; omega) inv.1.bnd.slice w0 (by omega)) (by rw [g1, vf]; try rfl)
    obtain ⟨k1, k2, k3⟩ := h_j_padw
    have k4 : lenZ Fields.P (648 * rd z 3) = 2916 * R.K := by rw [lenZ_P, lenP]; omega
    vc_call args (packw_spec O Md.P (d := xo) (k3.splice (a := sx) (u := rd z 44) (by omega)) (inv.1.bnd.splice k2) (by rw [size_splice]; omega)
      (by omega) (by rw [size_splice]; omega)) (by rfl)
    vc
    rw [k4] at h_j_packw
    refine ⟨but_trans (but_trans inv.1 (but_splice inv.1.bnd k2 (by omega)) (q'' := Ico (xU R.task e) (xN R.task e)) fun y hy => ?_)
      (but_keeps h_j_packw.2.1 h_j_packw.2.2) fun y hy => hy, ?_⟩
    · unfold Ico at *; omega
    · rw [addPad_eq, eD, ← encZ_P, ← g3]
      exact h_j_packw.1
    all_goals first | omega | (simp only [Ico]; omega) | (simp only [g2, g3, g7, g8, g10, g13]; omega)
theorem pup_spec {inp : Vec} {o : Nat} {l : List FP} (bi : Bnd inp 256) (si : inp.size < 2 ^ 40) (hg : Has inp o (encP l)) (hn : l.length = 648 * R.K) :
    j_pup.Does O [o] [sx, z, inp] fun _ out => But (Ico (xU R.task e) (xN R.task e)) sx (out 0) ∧
      W8 (out 0) (xU R.task e) (648 * R.K) fun t => b (oU R.task + t) + l.getD t 0 := by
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
  vc_start
  vc_for But (Ico (xU R.task e) (xN R.task e)) sx₀ sx ∧ W8 sx (xU R.task e) t fun t => b (oU R.task + t) + l.getD t 0
  · exact ⟨but_refl hr.bnd, w8_nil (by omega)⟩
  · vc_call pwN O (wd_but (s := 8) hb inv.1 fun x h1 h2 => by unfold Ico; omega) inv.1.bnd (by omega)
      (show oU R.task + t < nW R.task + 12 by omega) _ _ p36 (by rw [g29])
    subst h_j_pw
    vc_call pgetN O hg (show t < l.length by omega) bi si _ rfl
    subst h_j_pget
    vc_call addN O _ _ _ _ rfl rfl
    subst h_j_add
    vc_call pushN O inv ss (by omega) (fun y h1 h2 => by unfold Ico; omega) _ _ _ p44 rfl rfl
    vc
    exact h_j_pput
    all_goals first | omega | (simp only [Ico]; omega) | (simp only [g2, g3, g7, g8, g10, g13]; omega)
  · vc
    rw [g3, vK] at inv
    exact inv
end Threshold.JPf.Pk
