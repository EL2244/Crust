import MoulinProg.KStepGF
/-! Key generation: the step. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {o : Ops} {rid : Y} {vw : View} {key : E2E.Vec} {k : Key} {hd px a ks d inp ix res : Vec} {cs : List Common}
theorem map_tabG {α β : Type} {l : List α} {f : α → β} {g : Nat → α} {n : Nat} {x : α} (hl : l.length = n) (h : ∀ j, j < n → g j = l.getD j x) :
    l.map f = tab n fun k => f (g k) := by
  subst hl
  refine List.ext_getElem (by rw [List.length_map, kl_length_tab']) fun j _ hj => ?_
  rw [kl_length_tab'] at hj
  simp only [tab, List.getElem_map, List.getElem_range, h j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
theorem keyStep_aux (hO : Tied O o) (kb : KB R) (hh : HdrK R i hd px a) (hk : Keys o R i rid vw.s key hd ks) (hd' : IsD R d)
    {tl : List Reply} {y : Got} {rc t : Nat} {cm : Common} {w : Priv} (hs : StepIn o R i rid vw tl y rc cm cs hd inp ix res t)
    (h1 : 1 ≤ tl.length) (hr : tl.length < R.k) (hS : Shares R i (R.shP vw i tl) (R.shQ vw i tl) a)
    (hI : InvK o R i k (R.shP vw i tl) (R.shQ vw i tl) cs tl.length px a) (hg : R.kind = .keygen) :
    j_keyStep.Does O [t] [px, a, res, hd, ks, inp, d] fun r out => StepOut o R i vw key k tl ⟨cm, w⟩ cs hd px a ks t r (out 0) (out 1) (out 2) := by
  obtain ⟨sd, d1, d3, d4, d5, d6, d11⟩ := dG hg hd'
  obtain ⟨hw, s1, s2, ba, p1, p2, bp⟩ := sizeG hg hh
  obtain ⟨hA, hB, hQ, hX, hY, hZ, hN, hC, -, c0, c1, c2, -⟩ := placesG hg
  have ok' := hh.ok
  obtain ⟨k15, -, -, n1, n2, n3, n5⟩ := numG hg ok'
  obtain ⟨-, -, -, hD0, -, -, hD, hP⟩ := places_small kb.unpacked.1 ok' hh.toParams
  obtain ⟨hD1, hD2⟩ := hP kb.unpacked.2
  have rv0 : R.recv false = R.D := by simp only [Par.recv, hg, reduceCtorEq, if_false, Bool.false_eq_true]
  have rv1 : i ∈ R.recv true := by simpa only [Par.recv, hg, reduceCtorEq, if_false, if_true, ← hD2] using hh.me
  obtain ⟨sB, sQ⟩ := hS.b rv1
  rw [hB, c1] at sB
  rw [hQ, c2] at sQ
  have h15 : tl.length < 15 := k15 ▸ hr
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := sumG hg ok' hs h1 h15
  unfold InvK at hI
  have h9 := hs.round
  have hlt := hr
  have st := hs.start
  have sh := hh.size
  have bh := hh.bnd
  have sk := hk.size
  have sr := hs.res
  have bi := hs.loc.bnd
  have f3 := hh.par.2.2.1
  have O0 := Only.refl ba [(8192, 68728), (625320, 1413128), (t, a.size)]
  have none : ∀ {b e}, e = t → t ≤ b.size → i ∉ R.D → Text b t e (if i ∈ R.D then encP (addPad vw.s.p (.show (tl.length + 1 + 2)) R.D i
      (tab (R.lens.getD (tl.length + 1 - 1) 0) fun j => R.wt ptP i * relAt (R.shP vw i tl) R cs (rel0 R (tl.length + 1) + j))) else []) :=
    fun e h hi => by rw [if_neg hi]; exact ⟨⟨h, by simp [cut]⟩, e⟩
  vc_start
  vc_step 3
  have er : r = tl.length := by omega
  vc_split
  · have e1 : tl.length = 1 := by omega
    have T : TestG (R.zp cs) tl.length := ⟨by omega, by omega⟩
    have H : HeldG 14 R (R.shP vw i tl) (R.shQ vw i tl) cs (tl.length + 1) px a := ⟨by omega, by omega, by omega⟩
    vc_split
    · have hi : i ∈ R.D := hD.2 (by omega)
      rw [e1] at l1 l3
      rw [n2 0 (by decide)] at l1 l3
      rw [n1 1 (by decide)] at l3
      rw [if_pos e1] at l5
      have ln : (encP (cm.sum.p.map LK.lowRoot)).length = 101826 := by rw [kl_length_encP, List.length_map, l1]; rfl
      have i1 := l5.1
      have zz : ∀ j, j < 22628 → R.zp cs j = cm.sum.p.getD j 0 := fun j hj => by rw [← l3 j hj]; exact congrArg _ (Nat.zero_add j).symm
      have rt : Roots (slice inp 8 101826) 22628 (R.zp cs) := by
        refine ⟨?_, size_slice (by omega), fun j hj => ?_⟩
        · rw [← ln, l5.slice, map_tabG l1 zz]; exact List.prefix_refl _
        · rw [zz j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < cm.sum.p.length by rw [l1]; exact hj)]
          exact l6 e1 _ (List.getElem_mem _)
      obtain ⟨sA, -⟩ := hS.a (rv0 ▸ hi)
      rw [hA, c0] at sA
      vc_call key4_spec O hg hh hd' rt bi.slice (by rw [hA]; exact (sA.part 0 22628 _ (by decide) rfl).cong fun _ _ => by rw [Nat.zero_add])
      simp only [hX, hY, hZ, hN, hC] at h_j_key4
      obtain ⟨o1, z1, k1, b1, x1, y1, t1⟩ := h_j_key4
      have pp := (prodK cs (R.shP vw i tl) hg ok').1
      have F : FormedG R cs (R.shP vw i tl) 2 (pEnd R 2) (rel0 R 2) (rel0 R (2 + 1)) (maskK R 2).1 (maskK R 2).2.2 a_0 a := by
        rw [n1 2 (by decide), n1 (2 + 1) (by decide), n3 2 (by decide) (by decide)]
        simp only [pEnd]
        refine ⟨o1, ⟨o1.w8 sA (by decide), o1.w8 sB (by decide), x1.cong fun n hn => by rw [pp n hn], y1.cong fun n hn => by rw [pp n hn],
          z1.cong fun n hn => ?_⟩, fun n a b c => ?_, fun _ _ => b1, nofun, nofun, nofun, nofun, fun _ => t1⟩
        rotate_left
        · have a' : 22628 ≤ n := a
          have c' : n < 29128 := by revert b c; show n < 30692 → n < 29128 ∨ 29128 + 1564 ≤ n → _; omega
          refine (k1.each (k := n - 22628) (by omega) (by omega)).cong fun _ _ => ?_
          rw [← (linK cs (R.shP vw i tl) hg ok').1 (n - 22628) (by omega), show 22628 + (n - 22628) = n by omega]
        have := (squares cs (R.shP vw i tl) kb ok' (n := n) (by rw [(placesG hg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hn)).2.1
        rw [linAt] at this
        rw [zOf, this, (log_R cs (R.shP vw i tl) kb ok').2.2]; grind
      vc_call lastG O hg hs h1 h15 hO hk hd' (r := 2) (k := k) (px := px) (w := w) (by omega) (by decide) hi (hh.only o1) O0 F ⟨nofun, nofun, nofun⟩ T
      vc
      exact h_j_reveal
    · vc
      have hi : i ∉ R.D := fun h => by have := hD.1 h; omega
      exact finishG hg ok' hs h1 h15 hh O0 (by omega) (.inr rfl) ⟨fun _ => T, fun _ => rfl⟩ fun _ =>
        ⟨invG_of hg (fun h => absurd h hi) H, fun _ => none rfl (by omega) hi⟩
  subst er
  vc_step
  have ec : c = cm.sum.p.length := by rw [hc, n5 _ (by omega) (by omega), l1]
  obtain ⟨z1, z2, z3, z4, z5⟩ := rowsG hg ok' h1 h15
  have c3 : c ≤ 8064 := by rw [ec, l1]; exact z4 hc_0
  rw [if_neg hc_0] at l5
  have i1 := l5.1
  have ln : lenZ 16291530649 c = (encP cm.sum.p).length := by rw [kl_length_encP, ec]; exact lenZ_P _
  have i2 := l5.slice
  vc_step
  obtain ⟨q1, -⟩ := h_j_bytes
  rw [ln] at q1
  vc_call unpack_spec O Md.P (l := cm.sum.p) (n := c) size_zeros ((size_slice (by omega)).trans (q1.trans ln.symm))
    (Nat.le_of_eq ec) (by rw [q1, i2, encZ_P]; exact List.prefix_refl _) (by omega)
  have hz : OpenedG (splice (zeros 8064) 0 z') (R.zp cs) (rel0 R tl.length) (R.lens.getD (tl.length - 1) 0) :=
    ⟨size_splice.trans size_zeros, fun j hj => by
      have := rd_splice_add (a := zeros 8064) (o := 0) (b := z') (j := j) (by omega) (by rw [size_zeros]; omega)
      rw [Nat.zero_add] at this
      rw [this, l3 j hj]; exact h_j_unpack.2 j (by omega)⟩
  generalize splice (zeros 8064) 0 z' = zz at hz ⊢
  have sz := hz.1
  vc_call keyHold_spec O hg hh hd' (u := R.shQ vw i tl) (by omega) (by omega) size_zeros (Bnd.zeros (by decide)) hz sB sQ hI.held
  obtain ⟨v1, v2, op, o1, sg, g1, H⟩ := h_j_keyHold
  have hh1 := (hh.only o1).onlyP op
  have O1 := O0.step o1 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega)
  have e1 := o1.1
  vc_step
  vc_split
  rotate_left
  · vc
    refine finishG hg ok' hs h1 h15 hh1 O1 (by omega) (by omega) ⟨fun h => v2.1 (by omega), fun h => by have := v2.2 h; omega⟩ fun h => ?_
    have hi : i ∉ R.D := fun h => by have := hD.1 h; omega
    exact ⟨invG_of hg (fun h => absurd h hi) (H (by omega)), fun _ => none rfl (by omega) hi⟩
  have hi : i ∈ R.D := hD.2 (by omega)
  have T := v2.1 (by omega)
  have H1 := H (by omega)
  obtain ⟨sA, -⟩ := hS.a (rv0 ▸ hi)
  rw [hA, c0] at sA
  have L := hI.log hi (by omega)
  have far : ∀ {x : Nat}, 68728 ≤ x → ∀ n, ∀ r ∈ [(8192, 68728)], x + n ≤ r.1 ∨ r.2 ≤ x := fun h n r hr => by rw [List.mem_singleton.1 hr]; exact .inr h
  have L1 : LogTo R cs (R.shP vw i tl) tl.length _ := ⟨o1.w8 L.x (far (by omega) _), o1.w8 L.y (far (by omega) _), o1.w8 L.z (far (by omega) _),
    fun h => o1.w8 (L.lin h) (far (by omega) _)⟩
  vc_step
  obtain ⟨q2, -⟩ := h_j_bytes
  rw [ln] at q2
  have tk := took_spec O kb hh1 hd' (t := slice inp 8 (encP cm.sum.p).length) (by omega) hlt L1 (by rw [l2]; exact i2) (by rw [l2]; exact l1)
  rw [hZ, ← q2] at tk
  vc_call tk
  obtain ⟨o2, w2⟩ := h_j_took
  have e2 := o2.1
  have O2 := O1.step o2 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega)
  have K2 : KeepG R cs (R.shP vw i tl) (pEnd R tl.length) (rel0 R (tl.length + 1)) _ :=
    have K1 : KeepG R cs (R.shP vw i tl) (pEnd R tl.length) 0 _ :=
      ⟨o1.w8 sA (by decide), o1.w8 sB (by decide), hX ▸ L1.x, hY ▸ L1.y, by omega, nofun⟩
    have K := K1.only o2 z1 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega)
    ⟨K.A, K.B, K.x, K.y, w2⟩
  have R2 := ((hI.rest hg hi).only o1 (by simp)).only o2 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega)
  have H2 := H1.only hg o2 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega)
  have hh2 := hh1.only o2
  vc_split
  · vc_call keyForm_spec O hg hh2 hd' (by omega) (by omega) K2 R2 hz sg (fun e => g1 e (by omega)) H2
    have x := lastG O hg hs h1 h15 hO hk hd' (r := tl.length + 1) (k := k) (px := px) (w := w) rfl (by omega) hi (hh2.only h_j_keyForm.only) O2 h_j_keyForm H2 T
    rw [show tl.length + 1 - 2 = tl.length - 1 by omega] at x
    vc_call x
    vc
    rw [show v = 2 by omega]
    exact h_j_reveal
  · vc
    have e14 : tl.length = 14 := by omega
    refine finishG hg ok' hs h1 h15 hh2 O2 (by omega) (by omega) ⟨fun _ => T, fun _ => by omega⟩ fun _ => ⟨invG_of hg (fun _ => ?_) H2, by omega⟩
    have p15 : pEnd R (tl.length + 1) = pEnd R tl.length := by rw [e14]; rfl
    refine ⟨⟨by rw [hX, p15]; exact K2.x, by rw [hY, p15]; exact K2.y, by rw [hZ]; exact K2.z, fun _ => ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩
    rw [e14, (lensK hg ok').1]
    exact ⟨by show _ + 0 ≤ _; rw [e14] at z2; omega, nofun⟩
end Threshold.JPf
