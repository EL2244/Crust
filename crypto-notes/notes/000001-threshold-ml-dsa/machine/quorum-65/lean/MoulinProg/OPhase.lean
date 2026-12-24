import MoulinProg.OPhase1
import MoulinProg.OUnseal
import MoulinProg.OCheck
import MoulinProg.OTop
/-! The entry phase. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem phase_idle {pub sec inp msg priv coins : Vec} {R : Events → Prop} (f : j_find.Does O [] [pub, inp] fun r _ => r = 0)
    (r : R [.commit (pub.toList, sec.toList), .reply [] []]) : j_phase.Gives O [pub, sec, inp, msg, priv, coins] R := by
  vc_start
  vc_call f
  vc_step 1
  · vc
    exact r
  · omega
theorem j_phase.none (o : Ops) (W : Num → Com) (U : Setup) (pub sec inp msg priv coins : Vec)
    (hr : Rep eng W U o Option.none (pub.toList, sec.toList)) :
    j_phase.Gives O [pub, sec, inp, msg, priv, coins] fun tr => Idle (Rep eng W U o) (pub.toList, sec.toList) tr := by
  have h : pub.toList.headD 0 = 0 := hr.1
  have h0 : rd pub 0 = 0 := by rw [← getD_toList]; cases e : pub.toList <;> simp_all
  exact phase_idle O (find_other O (by omega)) (idle_of (Rp := Rep eng W U o) (s := (pub.toList, sec.toList)) h hr)
theorem phase_live {os : Ops} (T : Tied O os) {W : Num → Com} {U : Setup} {Q : SP} {rid : Y} {cs : List Common} {k : Key} {φ : RPhase} {t : Nat}
    {p0 s0 inp msg priv coins : Vec} (up : Up W U os Q rid p0 s0) (ec : Q.cs = Option.some cs ∧ Q.hd.kh = Option.some k)
    (hφ : Q.phases[t]? = Option.some φ ∧ φ.over = false) (ep : phNo φ.I = rd inp 0) (i3 : 3 ≤ inp.size) (bi : Bnd inp 256)
    (f : j_find.Does O [] [p0, inp] fun r _ => r = t + 1) :
    j_phase.Gives O [p0, s0, inp, msg, priv, coins]
      (Acts W (Rep eng W U os) .phase (p0.toList, s0.toList) (steps os U Q rid cs k φ t (rd inp 1) (inp.toList.drop 2))) := by
  obtain ⟨z1, z2, z3, z4, -⟩ := up.st.sizes
  obtain ⟨_, cs', k', e1, -, -, sh, -⟩ := up.ready.batch
  have bp := up.st.base.bnd.1
  obtain ⟨-, t24, ra, rb, en⟩ := sh.place z1 ⟨by omega, bp⟩ hφ.1
  have pa := sh.phases.2 _ φ hφ.1
  have l0 : rd p0 (14336 + 256 * (t + 1)) = φ.r := by rw [show 14336 + 256 * (t + 1) = entry t by unfold entry; omega]; exact (pa.live hφ.2).1
  have l2 : rd p0 (14338 + 256 * (t + 1)) = (nonces φ.I).length := by rw [show 14338 + 256 * (t + 1) = entry t + 2 by unfold entry; omega]; exact pa.set.1
  have n3 := en.shape.2.2.1
  have hx := up.st.hctx Q.phases Q.unused Q.pk
  have ml : (mates U Q.hd Q.i).length + 1 = (U.par Q.hd).S.length := top_mates hx
  obtain ⟨-, -, -, n7, -, -, m2, m3, -⟩ := hx.nums
  rw [rd_hdOf (by omega)] at n7 m2 m3
  have n7 : rd p0 6567 = (mates U Q.hd Q.i).length + 1 := n7.trans ml.symm
  have m2 : rd p0 6567 ≤ 128 := m2
  have m3 : 3 ≤ rd p0 6567 := m3
  have ld : (inp.toList.drop 2).length = inp.size - 2 := by rw [List.length_drop, length_toList']
  have hb : (inp.toList.drop 2).headD 255 = rd inp 2 := headD_drop (by omega)
  have tl : (inp.toList.drop 2).tail = inp.toList.drop 3 := List.tail_drop
  have st := did_still (a := .phase) up
  clear pa en sh hx ml
  generalize eR : steps os U Q rid cs k φ t (rd inp 1) (inp.toList.drop 2) = R
  unfold steps at eR
  dsimp only at eR
  rw [ld, hb, tl] at eR
  vc_start
  vc_call f
  subst h_j_find
  vc_step 1
  · omega
  vc
  have eg : g = (mates U Q.hd Q.i).length := by omega
  rw [l0] at hturn
  rw [l2] at hn
  rw [← hr, ← hb] at eR
  vc_cutE Did W U os .phase R p0 pub sec l tr
  · vc_split
    · rw [if_pos hc] at eR
      vc_split
      · vc_call shows_args O (unseal_spec O T up hφ (y := slice inp 2 (64 * g)) (by omega) ⟨by rw [size_slice (by omega), eg], bi.slice⟩) _ _
          (by rw [Nat.add_sub_cancel]) (by simp only [hdOf])
        rw [if_pos (by omega), ← rest_slice (m := 64 * g) (by omega)] at eR
        vc
        first | exact eR ▸ h_j_unseal | (subst eR; simpa only [List.nil_append] using h_j_unseal)
      · vc
        have : R = Spec.still Q := by
          rw [← eR]; split
          · exact if_pos (by omega)
          · rfl
        exact this ▸ st
    rw [if_neg hc] at eR
    vc_split
    · rw [if_pos hc] at eR
      vc_call j_lenp.spec O _ (by omega)
      have lb : j_lenp_r < 2 ^ 20 := by rw [h_j_lenp]; unfold lenP; omega
      rw [← eg] at eR
      vc_split
      · have sl : (slice inp 3 (inp.size - 3)).size = lenP (11 * g) := by rw [size_slice (by omega)]; omega
        have sr : (slice inp 3 (inp.size - 3)).toList = inp.toList.drop 3 := rest_slice (by omega)
        have es : 3 + j_lenp_r - 3 = inp.size - 3 := by omega
        vc_call Does.args O (JPf.j_okp.spec O (slice inp 3 (inp.size - 3)) (11 * g) 0 16291530649 sl (by omega) bi.slice (Nat.le_refl _)) _ _
          (by rfl) (by rw [es])
        rw [bit_inst (d' := propDecidable _), segP_vals sl, sr] at h_j_okp
        vc_split
        · obtain ⟨ys, hy⟩ := bit_eq_one.1 (h_j_okp.symm.trans hc)
          have v := valsRead_some.1 hy
          rw [hy] at eR
          vc_call shows_args O (check_spec O T up hφ (y := slice inp 3 (inp.size - 3)) (j := b) (ys := ys) ⟨by omega, by omega⟩
            ⟨eg ▸ v.1, sr.trans v.2.symm⟩) _ _ (by rw [ep]) (by simp only [hdOf, es])
          vc
          first | exact eR ▸ h_j_check | (subst eR; simpa only [List.nil_append] using h_j_check)
        · vc
          have : R = Spec.still Q := by
            rw [← eR]; split
            · next ys hy => exact absurd (h_j_okp.trans (bit_pos ⟨ys, hy⟩)) hc
            · rfl
          exact this ▸ st
      · vc
        have : R = Spec.still Q := by
          rw [← eR]; split
          · next ys hy =>
            have := valsRead_len hy
            rw [List.length_drop, length_toList'] at this
            exact if_pos (by omega)
          · rfl
        exact this ▸ st
    rw [if_neg hc] at eR
    have p4 : b / 2 ^ (2 * n) = 0 ↔ b < 4 ^ (nonces φ.I).length := by
      rw [Nat.pow_mul, hn]; exact Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))
    vc_split
    · have r2 : r = 1 ∨ r = 2 := by omega
      have sr : (slice inp (r + 1) (inp.size - r - 1)).toList = (inp.toList.drop 2).drop (r - 1) := by
        rw [rest_slice (by omega), List.drop_drop]; exact congrArg (List.drop · _) (by omega)
      rw [if_neg (by omega), ← sr] at eR
      vc_call shows_args O (reply_spec O T up hφ (y := slice inp (r + 1) (inp.size - r - 1)) (lk := b) ec (by omega) bi.slice (by omega)) _ _
        (by rw [show φ.r = r by omega, Nat.add_sub_cancel]) (by simp only [hdOf])
      vc
      first | exact eR ▸ h_j_reply | (subst eR; simpa only [List.nil_append] using h_j_reply)
    · vc
      rw [if_pos (by omega)] at eR
      exact eR ▸ st
  have a := hcut.acts (sec := s0)
  have c := hcut.2.2.1.1
  rw [← hcut.2.1] at c
  vc_step 1
  have e2 : load64_r = word p0 6832 := h_load64.1.trans word_slice
  vc
  simpa only [hw, e2, List.append_assoc, List.cons_append, List.nil_append] using a
theorem j_phase.some {o : Ops} (T : Tied O o) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (h : State eng W U o P pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_phase.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U o) .phase (pub.toList, sec.toList) (call o U P .phase inp.toList msg.toList) tr := by
  obtain ⟨rp, p0⟩ := state_rep h
  by_cases h4 : rd pub 0 = 4
  case neg =>
    rw [(h.still4 h4 _ _).2.1]
    exact phase_idle O (find_other O h4) (acts_still rp)
  obtain ⟨s4, hs⟩ := h.four h4
  have sp : 104704 ≤ pub.size ∧ Bnd pub 256 := ⟨s4.base.size.1, s4.base.bnd.1⟩
  rcases hs with ⟨lv, rid, ky, rdy⟩ | ⟨dd, al, -, V, un, sh⟩
  case inr =>
    have f := find_spec O sh s4.sizes.1 sp h4 bi
    rw [show phaseAt { P with phases := [], unused := un } (rd inp 0) = Option.none from rfl] at f
    rw [over_of_dead dd]
    exact phase_idle O (by simpa using f) (acts_still rp)
  obtain ⟨_, cs, k, ec, lc, ek, sh, -⟩ := rdy.batch
  have f := find_spec O sh s4.sizes.1 sp h4 bi
  have ce : call o U P .phase inp.toList msg.toList = match phaseAt P (inp.toList.headD 255) with
      | Option.some x => steps o U P rid cs k x.1 x.2 (inp.toList.getD 1 255) (inp.toList.drop 2)
      | Option.none => Spec.still P := by
    unfold call; dsimp only; rw [if_neg (by rw [lv.alive.1]; nofun), ec, ek, ky.rid_eq.1]
    cases phaseAt P (inp.toList.headD 255) <;> rfl
  rw [ce]
  by_cases i3 : 3 ≤ inp.size
  · rw [if_pos i3] at f
    rw [show inp.toList.headD 255 = rd inp 0 from headD_drop (n := 0) (by omega), getD_any (by omega)]
    cases e : phaseAt P (rd inp 0) with
    | none => rw [e] at f; exact phase_idle O f (acts_still rp)
    | some x => rw [e] at f; exact phase_live O T ⟨s4, lv, ky, rdy⟩ ⟨ec, ek⟩ (phaseAt_some e).1 (phaseAt_some e).2 i3 bi f
  · rw [if_neg i3] at f
    have hx := s4.hctx P.phases P.unused P.pk
    have a : (mates U P.hd P.i).length + 1 = (U.par P.hd).S.length := top_mates hx
    have b := hx.ok.S_len
    have c := hx.ok.f_pos
    rw [List.drop_eq_nil_of_le (by rw [length_toList']; omega)]
    refine phase_idle O f ?_
    split
    · rw [steps_nil (by dsimp only at b c; omega)]; exact acts_still rp
    · exact acts_still rp
end Threshold.JPf
