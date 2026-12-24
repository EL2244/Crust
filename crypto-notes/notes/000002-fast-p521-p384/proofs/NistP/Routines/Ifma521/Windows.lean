import NistP.Routines.Ifma521.WindowsDefs
import NistP.Cores.P521Ifma256.ScaledLink
/-! # [k]P on P-521 by paired windows: from the steps to the point -/
namespace NistP.Routines.Ifma521
open NistP.Sched NistP.Link NistP.Arith.Net NistP.Models.P521Ifma256

variable {I : Interp P521.Point P521.F} {x : Nat}

theorem exchange_sound (ha : Has I (E.pickAt P521) := by rfl) (hc : Has I (E.csign P521) := by rfl) : Lemma I x exchange := by
  refine .of rfl rfl rfl fun a P y _ _ hpre => ?_
  obtain ⟨p0, p1, p2, p3⟩ := List.forall_iff_forall_mem.2 hpre
  have q0 : a.getD 2 0 = [a.getD 4 0, a.getD 5 0, a.getD 5 0, a.getD 4 0].getD (binary [y.testBit 0, y.testBit 1]) 0 := ha.elim p0 rfl rfl
  have q1 : a.getD 3 0 = [a.getD 5 0, a.getD 4 0, a.getD 4 0, a.getD 5 0].getD (binary [y.testBit 0, y.testBit 1]) 0 := ha.elim p1 rfl rfl
  have q2 : a.getD 0 0 = [a.getD 2 0, -a.getD 2 0].getD (binary [y.testBit 1]) 0 := ha.elim p2 rfl rfl
  have q3 : a.getD 1 0 = [a.getD 3 0, -a.getD 3 0].getD (binary [y.testBit 1]) 0 := ha.elim p3 rfl rfl
  refine List.forall_iff_forall_mem.1 ⟨hc.intro rfl rfl ?_, hc.intro rfl rfl ?_, hc.intro rfl rfl ?_⟩
  · show _ * (a.getD 1 0 - a.getD 0 0) = if parity [y.testBit 0] then _ * (a.getD 4 0 - a.getD 5 0) else -(_ * (a.getD 4 0 - a.getD 5 0))
    rw [q2, q3, q0, q1]; cases y.testBit 0 <;> cases y.testBit 1 <;> simp [binary, parity, -mul_eq_mul_left_iff] <;> ring
  · show _ * (a.getD 0 0 - a.getD 1 0) = if parity [y.testBit 0] then _ * (a.getD 5 0 - a.getD 4 0) else -(_ * (a.getD 5 0 - a.getD 4 0))
    rw [q2, q3, q0, q1]; cases y.testBit 0 <;> cases y.testBit 1 <;> simp [binary, parity, -mul_eq_mul_left_iff] <;> ring
  · show _ * (a.getD 0 0 + a.getD 1 0) = if parity [y.testBit 1, true] then _ * (a.getD 4 0 + a.getD 5 0) else -(_ * (a.getD 4 0 + a.getD 5 0))
    rw [q2, q3, q0, q1]; cases y.testBit 0 <;> cases y.testBit 1 <;> simp [binary, parity, -mul_eq_mul_left_iff] <;> ring

theorem lowest_sound (ha : Has I (E.pickAt P521) := by rfl) (he : Has I (E.eq P521) := by rfl) (hj : Has I (E.jacN P521) := by rfl) : Lemma I x lowest := by
  refine .of rfl rfl rfl fun a P y _ hP hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hP
  obtain ⟨p0, p1, p2, p3⟩ := List.forall_iff_forall_mem.2 hpre
  have q0 : a.getD 0 0 = [a.getD 2 0, -a.getD 2 0].getD (binary [y.testBit 0]) 0 := ha.elim p0 rfl rfl
  have q1 : a.getD 1 0 = [a.getD 3 0, -a.getD 3 0].getD (binary [y.testBit 0]) 0 := ha.elim p1 rfl rfl
  have q2 : a.getD 5 0 = ((2 ^ 520 : ℤ) : P521.F) * (a.getD 2 0 - a.getD 3 0) := he.elim p2 rfl rfl
  have q3 : Rep.jacN B (a.getD 4 0) (a.getD 5 0) (a.getD 6 0) := hj.elim p3 (by simp [Sched.Lin.eval]) rfl
  refine hj.intro (Q' := if y.testBit 0 then B else -B) (l' := [a.getD 4 0, if y.testBit 0 then a.getD 5 0 else -a.getD 5 0, a.getD 6 0]) ?_ ?_ ?_
  · simp [lowest, Sched.Lin.eval, Look.val, Sel.eval, Table.entry, signedSum]
  · show [_, _ * (a.getD 1 0 - a.getD 0 0), _] = _
    rw [q0, q1, q2]; generalize ((2 ^ 520 : ℤ) : P521.F) = h
    cases y.testBit 0 <;> simp [binary, Expr.eval, -mul_eq_mul_left_iff] <;> ring
  · cases y.testBit 0
    exacts [Lemmas.jacN_opp q3, q3]

theorem halfSel_eval {s : Sel} (h : aboveZero s = true) (X : Nat) : (halfSel s).eval (X / 2) = s.eval X := by
  cases s with
  | bit i | nbit i => simp only [aboveZero, decide_eq_true_eq] at h; simp only [halfSel, Sel.eval, Nat.testBit_div_two, Nat.sub_add_cancel h]
  | _ => rfl

theorem timesRules_sound {S : Stages} {R} {k : Nat} (hS : S.Meet oddNum R) (hi : S.index.all (·.all aboveZero) = true) :
    (timesCfg S).Sound (interp (timesExt k)) (oddNum k / 2) R :=
  ⟨List.forall_mem_append.2 ⟨List.forall_iff_forall_mem.1 ⟨Specs.jacN_diff.sound _ _ _, Specs.jacN_reframe.sound _ _ _, Specs.frame_add.sound _ _ _,
      Specs.frame_sub.sound _ _ _, Specs.frame_add_sym.sound _ _ _, Specs.frame_sub_sym.sound _ _ _, Specs.jac_jacN.sound _ _ _, Specs.jacN_jac.sound _ _ _,
      Specs.jacN_neg.sound _ _ _, Specs.jacN_over.sound _ _ _, Specs.jacN_xyzz.sound _ _ _⟩,
    List.forall_iff_forall_mem.1 ⟨digitSpec_sound hS fun l hl s hs => halfSel_eval (List.all_eq_true.1 (List.all_eq_true.1 hi l hl) s hs) _,
      Spec.Sound.mono pickStage_sound hS.pick, Spec.Sound.mono pickStage_sound hS.pick, Spec.Sound.mono pickStage_sound hS.pick, rawPick_sound,
      Specs.jacN_jacUVF.sound _ _ _, Specs.dbl_uvf_frame.sound _ _ _, Specs.madd_uvf_frame.sound _ _ _, Specs.jacUVF_turn.sound _ _ _, Specs.jacN_opp.sound _ _ _,
      mkTab_sound (e := E.jacN P521), mkTab_sound (e := E.jacN P521), lookBy_sound (e := E.jacN P521), lookBy_sound (e := E.jacN P521), exchange_sound, lowest_sound,
      resignBy_sound (jacN_odd _), resignBy_sound (jacN_odd _), ofTw_sound (e := E.jacN P521), ofTw_sound (e := E.jacN P521), Specs.jacN_doubled.sound _ _ _, values_sound⟩⟩,
    hS.progs⟩

theorem oddNum_spec {k : Nat} (h0 : 0 < k) (hk : k < params521.n) : lo ≤ oddNum k / 2 ∧ oddNum k / 2 ≤ hi ∧
    (params521.n : ℤ) ∣ 2 * ((oddNum k / 2 : ℕ) : ℤ) + (1 - 2 ^ 521) - k := by
  have a : params521.n % 2 = 1 := by decide +kernel
  have b : params521.n < 2 ^ 521 := by decide +kernel
  have c : 2 ^ 521 % 2 = 0 := by decide +kernel
  have d : (2 : ℤ) ^ 521 = ((2 ^ 521 : ℕ) : ℤ) := by push_cast; rfl
  unfold lo hi oddNum
  rw [d]
  generalize 2 ^ 521 = T at *
  generalize params521.n = n at *
  split
  · exact ⟨by omega, by omega, 0, by omega⟩
  · exact ⟨by omega, by omega, -1, by omega⟩

/-- If the stages meet their relations and the steps pass `timesCheck`, the results are Jacobian coordinates of `k P`. -/
theorem times_sound {S : Stages} {fs res R} (h : timesCheck S fs res = true) (hS : S.Meet oddNum R)
    {a b : List P521.F} (ha : a.length = 4) (hab : Rel R fs res a b) (h0 : 0 < (a.getD 0 0).val)
    (hk : (a.getD 0 0).val < P521.n) {P : P521.Point} (hP : Rep.jac P (a.getD 1 0) (a.getD 2 0) (a.getD 3 0)) :
    Rep.jac ((a.getD 0 0).val • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨v, hv, hs, rfl⟩ := hab
  rw [ha] at hv
  subst hv
  set k := (v 0).val with hk0
  change 0 < k at h0
  change k < params521.n at hk
  change Rep.jac P (v 1) (v 2) (v 3) at hP
  have h0P : P ≠ 0 := by obtain ⟨_, _, h, _⟩ := hP; exact h.ne_zero
  simp only [timesCheck, Bool.and_eq_true] at h
  obtain ⟨l, u, d⟩ := oddNum_spec h0 hk
  have i0 : Has (interp (timesExt k)) (E.scalar k) := rfl
  have i1 : Has (interp (timesExt k)) (E.jac P521) := rfl
  have init : ∀ f ∈ timesJob.init, f.Holds (interp (timesExt k)) (oddNum k / 2) [P] ((List.range 4).map v) :=
    List.forall_iff_forall_mem.1 ⟨i0.intro (l' := [v 0]) rfl rfl hk0.symm, i1.intro (Q' := P) (l' := [v 1, v 2, v 3]) (by simp [Sched.Lin.eval]) rfl hP⟩
  have := Job.passes_sound (x := oddNum k / 2) h.2 (laws (timesExt k) rfl rfl rfl) (timesRules_sound hS h.1) hs
    (P521.addOrderOf_eq h0P) h0P init l u List.not_mem_nil
  have e : (2 * ((oddNum k / 2 : ℕ) : ℤ) + (1 - 2 ^ 521)) • P = k • P := by
    rw [← natCast_zsmul, Curve.zsmul_eq_zsmul_iff h0P]
    exact (Int.modEq_iff_dvd.2 d).symm
  rw [e] at this
  exact jac_of_pred this

open Isa NistP.Arith NistP.Arith.Glue NistP.Cores NistP.Cores.P521Ifma256 in
theorem times_of {specs progs steps res} {g : List W → List W}
    (hm : Meets params521.p (scaledIn params521.p params521.n fmt521) (looseOut 3 fmt521) g (Net.Rel (withPick (stageRel
      (fun a b => b = specs.map fun l => (bitsNum (oddNum (a.getD 0 0).val) l : ZMod params521.p)) progs)) steps res))
    (hl : progs.length < 2 ^ 20) (hc : timesCheck (stagesOf (pickId 0 64) specs progs) steps res = true) : CoreScaled P521 fmt521 g := fun x hx =>
  ⟨(hm x hx).1, fun _ hP => times_sound hc (meet_stages hl) rfl (hm x hx).2 (scaledIn_scalar hx).1 (scaledIn_scalar hx).2 hP⟩

end NistP.Routines.Ifma521
