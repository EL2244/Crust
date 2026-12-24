import NistP.Models.Link.ReplaySound
import NistP.Models.P521Ifma256.MulDefs
import NistP.Scalar.RecodeThm
import NistP.Spec.Module
/-! # P-521, IFMA on 256-bit registers: [k]P -/
namespace NistP.Models.P521Ifma256
open NistP.Sched NistP.Link NistP.Arith.Net

theorem mulSel_eval {k : Nat} (hk : k < params521.n) {s : Sel} (hs : selOk s = true) :
    (mulSel (makeShort 520 params521.n k).2 ((makeShort 520 params521.n k).1.testBit 0) s).eval
      ((makeShort 520 params521.n k).1 / 2) = s.eval (mulX k) := by
  have hK := (makeShort_spec (t := 520) (by decide +kernel) hk).1
  have low : ∀ i < 520, (mulX k).testBit i = (makeShort 520 params521.n k).1.testBit i := fun i hi => by
    rw [mulX, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (lt_trans hK (Nat.pow_lt_pow_right (by omega) (by omega))), ite_eq_left (by omega)]
  have top : (mulX k).testBit 584 = (makeShort 520 params521.n k).2 := by
    rw [mulX, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (lt_trans hK (Nat.pow_lt_pow_right (by omega) (by omega))), ite_eq_right (by omega),
      Nat.testBit_shiftRight]
    have : k < 2 ^ 521 := lt_trans hk (by decide +kernel)
    unfold makeShort
    split
    · exact Nat.testBit_lt_two_pow ‹_›
    · exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) this
  have sel : ∀ b x, (selOf b).eval x = b := fun b x => by cases b <;> rfl
  have key : ∀ i, (i < 520 ∨ i = 584) → (mulX k).testBit i = if i = 0 then (makeShort 520 params521.n k).1.testBit 0
      else if i = 584 then (makeShort 520 params521.n k).2 else ((makeShort 520 params521.n k).1 / 2).testBit (i - 1) := by
    rintro i (h | rfl)
    · rw [low i h]
      split
      · subst i; rfl
      · rw [ite_eq_right (by omega), Nat.testBit_div_two]; congr 1; omega
    · exact top
  generalize makeShort 520 params521.n k = K at *
  generalize mulX k = X at *
  cases s with
  | bit i =>
    simp only [selOk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    simp only [mulSel, Sel.eval, key i hs]
    split_ifs <;> first | exact sel _ _ | rfl
  | nbit i =>
    simp only [selOk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    simp only [mulSel, Sel.eval, key i hs]
    split_ifs <;> first | exact sel _ _ | rfl
  | one => rfl
  | zero => rfl

theorem mulRules_sound {S : Stages} {R} {k x : Nat} {flip odd : Bool} (hS : S.Meet mulX R)
    (hf : ∀ l ∈ S.index, ∀ s ∈ l, (mulSel flip odd s).eval x = s.eval (mulX k)) :
    (mulCfg S flip odd).Sound (interp (mulExt k)) x R := by
  refine ⟨List.forall_iff_forall_mem.1 ⟨digitSpec_sound hS hf, Spec.Sound.mono pickStage_sound hS.pick,
    Spec.Sound.mono pickStage_sound hS.pick, Spec.Sound.mono pickStage_sound hS.pick, rawPick_sound, rawSigns_sound, rawSign1_sound,
    rawSign2_sound, pickConst_sound, pickConst_sound,
    pickConst_sound (by cases flip <;> cases odd <;> decide) (by intro _; cases flip <;> cases odd <;> rfl),
    pickConst_sound (by cases flip <;> cases odd <;> decide) (by intro _; cases flip <;> cases odd <;> rfl),
    Specs.aff_jacN.sound _ _ _, Specs.jacN_jacUVF.sound _ _ _, Specs.dbl_uvf_frame.sound _ _ _,
    Specs.madd_uvf_frame.sound _ _ _, Specs.p521_ifma256_windows_tables.sound _ _ _,
    Specs.difference_on_frame_signed.sound _ _ _,
    mkTab_sound (e := E.jac P521), mkTab_sound (e := E.jac P521), lookBy_sound (e := E.jac P521),
    lookBy_sound (e := E.jac P521), resign'_sound (jac_odd _), resign'_sound (jac_odd _),
    scaleBy_sound, scaleBy_sound, scaleBy_sound, scaleBy_sound, resignBy_sound (jacN_odd _),
    resignBy_sound (jacN_odd _), ofTw_sound (e := E.jacN P521), ofTw_sound (e := E.jacN P521),
    Specs.jacN_neg.sound _ _ _, Specs.jacN_jac.sound _ _ _, Specs.jac_diff_signed.sound _ _ _, values_sound,
    values_sound, Specs.lift_on_frame.sound _ _ _⟩, hS.progs⟩

/-- STATUS: P-521, IFMA on 256 bits, variable base: if the stages meet their relations and the sequence of steps passes
`mulCheck`, then for `1 ≤ k < n` and a finite point `P` the results are Jacobian coordinates of `k P`, `Z ≠ 0`. -/
theorem mul_sound {S : Stages} {fs res R} (h : mulCheck S fs res = true) (hS : S.Meet mulX R)
    {a b : List P521.F} (ha : a.length = 3) (hab : Rel R fs res a b) (h0 : 0 < (a.getD 0 0).val)
    (hk : (a.getD 0 0).val < P521.n) {P : P521.Point} (hP : IsAff P (a.getD 1 0) (a.getD 2 0)) :
    Rep.jac ((a.getD 0 0).val • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨v, hv, hs, rfl⟩ := hab
  rw [ha] at hv
  subst hv
  set k := (v 0).val with hk0
  change 0 < k at h0
  change k < params521.n at hk
  change IsAff P (v 1) (v 2) at hP
  simp only [mulCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hi, c1⟩, c2⟩, c3⟩, c4⟩ := h
  obtain ⟨hK, hK0, hd⟩ := makeShort_spec (t := 520) (by decide +kernel) hk
  have hf := fun l hl s hs => mulSel_eval hk (hi l hl s hs)
  generalize makeShort 520 params521.n k = Kf at *
  obtain ⟨K, flip⟩ := Kf
  simp only at hK hK0 hd hf
  have hc : mulCase S fs res flip (K.testBit 0) = true := by
    cases flip <;> cases K.testBit 0
    exacts [c1, c2, c3, c4]
  have hb : K = 2 * (K / 2) + (K.testBit 0).toNat := by
    rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one K with h | h <;> simp [h] <;> omega
  have i0 : Has (interp (mulExt k)) (E.scalar k) := rfl
  have i1 : Has (interp (mulExt k)) (E.aff P521) := rfl
  have init : ∀ f ∈ (mulJob flip (K.testBit 0) res).init,
      f.Holds (interp (mulExt k)) (K / 2) [P] ((List.range 3).map v) :=
    List.forall_iff_forall_mem.1 ⟨i0.intro (l' := [v 0]) rfl rfl hk0.symm,
      i1.intro (Q' := P) (l' := [v 1, v 2]) (by simp [Sched.Lin.eval]) rfl ⟨_, _, hP, rfl, rfl⟩⟩
  have hlo : (if K.testBit 0 then 0 else 1) ≤ K / 2 := by
    revert hb; cases K.testBit 0 <;> simp <;> omega
  have hhi : K / 2 ≤ 2 ^ 519 - 1 := by
    rw [show 520 = 519 + 1 from rfl, pow_succ] at hK
    generalize 2 ^ 519 = T at *
    omega
  have := Job.passes_sound (x := K / 2) hc (laws (mulExt k) rfl rfl rfl) (mulRules_sound hS hf) hs
    (P521.addOrderOf_eq hP.ne_zero) hP.ne_zero init hlo hhi List.not_mem_nil
  have e : (sgn flip * 2 * ((K / 2 : ℕ) : ℤ) + sgn flip * ((K.testBit 0).toNat : ℕ)) • P = k • P := by
    rw [← natCast_zsmul, Curve.zsmul_eq_zsmul_iff hP.ne_zero]
    have e : sgn flip * 2 * ((K / 2 : ℕ) : ℤ) + sgn flip * ((K.testBit 0).toNat : ℕ) = sgn flip * K := by
      conv_rhs => rw [hb]
      push_cast; ring
    rw [e]
    exact (Int.modEq_iff_dvd.2 hd).symm
  rw [e] at this
  exact jac_of_pred this

end NistP.Models.P521Ifma256
