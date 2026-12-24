import NistP.Models.Link.ReplaySound
import NistP.Models.P521Ifma512.MulDefs
import NistP.Spec.Module
/-! # P-521, IFMA on 512-bit registers: `[k]P` -/
namespace NistP.Models.P521Ifma512
open NistP.Link NistP.Sched NistP.Arith.Net

/-- The relations of the stages. -/
structure MulStages (code : Code) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  progs : ∀ e ∈ code.progs, ∀ a b, a.length = e.2.nIn → R e.1 a b → e.2.eval a = b
  odd : ∀ u b, R 1 [u] b → b = [((choose u.val).1 : P521.F), ((choose u.val).2.toNat : P521.F)]
  digits : ∀ u b, R 3 [u] b → b = (List.range 280).map fun j => (steerVal (u.val / 2) j : P521.F)
  pick16 : ∀ a b, R pick16 a b → BitPick 0 4 a b
  pick2 : ∀ a b, R pick2 a b → BitPick 63 1 a b

theorem mulRules_sound {code : Code} {R} (h : MulStages code R) {k : Nat} (hk : k < P521.p)
    (hK : (choose k).1 < P521.p) (H : P521.Point) (more : List (Entry P521)) :
    ∀ r ∈ mulRules (choose k).2, r.Sound (interp (commonEntries P521 H ++ (mulEntries k (choose k).1 ++ more)))
      ((choose k).1 / 2) R :=
  List.forall_iff_forall_mem.1 ⟨
    oddSpec_sound (k := k) (K := (choose k).1) fun b hb => by rw [h.odd _ b hb, ZMod.val_natCast_of_lt hk],
    digitSpec_sound fun b hb => by rw [h.digits _ b hb, ZMod.val_natCast_of_lt hK],
    Spec.Sound.mono (pickAgain_sound (by decide) (by decide +kernel)) h.pick16,
    Spec.Sound.mono (pickIdx_sound (by decide) (by decide +kernel)) h.pick16,
    Spec.Sound.mono (maskAgain_sound (by decide +kernel) (by decide)) h.pick2,
    Spec.Sound.mono (pickMask_sound (by decide +kernel) (by decide)) h.pick2, selSign_sound,
    Specs.jacN_jacW3.sound _ _ _, Specs.dbl_modified_third_4m4s.sound _ _ _, Specs.jacW3_jacN.sound _ _ _,
    Specs.jacN_ord.sound _ _ _, Specs.slope_add.sound _ _ _, Specs.slope_add_sep.sound _ _ _,
    Specs.slope_sub.sound _ _ _, Specs.slope_sub_sep.sound _ _ _, Specs.jacN_opp.sound _ _ _,
    mkTab_sound (e := E.jacN P521), mkTabWith_sound (e := E.jacN P521), pickAs_sound, pickAs_sound, pickAs_sound,
    pickAs_sound, lookBy_sound (e := E.jacN P521), lookBy_sound (e := E.jacN P521), takeSign_sound (jacN_odd _),
    pickRatio_sound, pickRatio_sound, pickRatio_sound, Specs.jacN_diff_signed.sound _ _ _,
    Specs.slope_add_sep_signed.sound _ _ _, Specs.slope_sub_sep_signed.sound _ _ _, windowSign_sound,
    windowSign_sound, Specs.jacN_scale.sound _ _ _, Specs.jacn_as_ready.sound _ _ _,
    Specs.madd_ready_to_ahead_frame.sound _ _ _, Specs.dbl_ahead_squares_frame.sound _ _ _,
    Specs.ahead_squares_as_ready.sound _ _ _, Specs.madd_ready_last_frame.sound _ _ _, names_sound _ _ _ _ _⟩

theorem choose_spec {k : Nat} (h0 : 0 < k) (hk : k < params521.n) :
    (choose k).1 % 2 = 1 ∧ (choose k).1 ≤ params521.n + 18 ∧ (choose k).1 ≠ params521.n - 18 ∧
      (choose k).1 ≠ params521.n ∧ (params521.n : ℤ) ∣ sgn (choose k).2 * (choose k).1 - k := by
  have hn : params521.n % 2 = 1 := by decide +kernel
  have h18 : 18 < params521.n := by decide +kernel
  unfold choose avoid makeOdd
  generalize params521.n = n at *
  split <;> split <;> simp only [sgn, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at * <;>
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  · exact ⟨-2, by omega⟩
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩
  · exact ⟨-1, by omega⟩

/-- STATUS: P-521, IFMA on eight lanes, variable base: if the stages meet their relations and the sequence of steps passes
`mulCheck`, then for `1 ≤ k < n` and a finite point `P` the results are Jacobian coordinates of `k P` with `Z ≠ 0`. -/
theorem mul_sound {code : Code} {R} (h : mulCheck code = true) (he : code.extra = []) (hS : MulStages code R)
    {a b : List P521.F} (ha : a.length = 3) (hab : Rel R code.steps code.res a b) (h0 : 0 < (a.getD 0 0).val)
    (hk : (a.getD 0 0).val < P521.n) {P : P521.Point} (hP : IsAff P (a.getD 1 0) (a.getD 2 0)) :
    uncurry 3 (Rep.jac ((a.getD 0 0).val • P)) b := by
  obtain ⟨v, hv, hs, rfl⟩ := hab
  rw [ha] at hv
  subst hv
  obtain ⟨k, hk0⟩ : ∃ k, k = (v 0).val := ⟨_, rfl⟩
  change 0 < (v 0).val at h0
  change (v 0).val < params521.n at hk
  change IsAff P (v 1) (v 2) at hP
  change uncurry 3 (Rep.jac ((v 0).val • P)) _
  rw [← hk0] at h0 hk ⊢
  simp only [mulCheck, arities, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨hl, c1⟩, c2⟩ := h
  obtain ⟨h1, h2, h3, h4, hd⟩ := choose_spec h0 hk
  have hp : params521.n + 18 < P521.p := by decide +kernel
  have hn : params521.n % 2 = 1 := by decide +kernel
  have h18 : 18 < params521.n := by decide +kernel
  let R' := fun id a b => R id a b ∧ ∀ e ∈ code.progs, e.1 = id → a.length = e.2.nIn
  have hS' : MulStages code R' := ⟨fun e he a b l r => hS.progs e he a b l r.1, fun u b r => hS.odd u b r.1,
    fun u b r => hS.digits u b r.1, fun a b r => hS.pick16 a b r.1, fun a b r => hS.pick2 a b r.1⟩
  have hc : mulCase code (choose k).2 = true := by
    cases (choose k).2
    exacts [c1, c2]
  have := Job.passes_sound (x := (choose k).1 / 2) (R := R') hc (laws _ rfl rfl rfl)
    (Code.Sound.cfg ⟨fun e he a b r => hS.progs e he a b (r.2 e he rfl) r.1, by simp [he]⟩
      (mulRules_sound hS' (by omega) (by omega) P []) _ _)
    (fun f hf => ⟨hs f hf, fun e he hi => by simpa using (hl f hf e he).resolve_left (not_not.2 hi)⟩)
    (P521.addOrderOf_eq hP.ne_zero) hP.ne_zero
    (List.forall_iff_forall_mem.1 ⟨show v 0 = k by rw [hk0, ZMod.natCast_zmod_val],
      ⟨_, _, by simpa [Sched.Lin.eval] using hP, by simp [Expr.eval], by simp [Expr.eval, mulJob], by simp [Expr.eval, mulJob]⟩⟩)
    (Nat.zero_le _) (by unfold top; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have e : (sgn (choose k).2 * 2 * (((choose k).1 / 2 : ℕ) : ℤ) + sgn (choose k).2) • P = k • P := by
    rw [← natCast_zsmul, P521.zsmul_eq_zsmul_iff hP.ne_zero]
    refine (Int.modEq_iff_dvd.2 ?_).symm
    have : ((choose k).1 : ℤ) = 2 * (((choose k).1 / 2 : ℕ) : ℤ) + 1 := by omega
    rwa [show sgn (choose k).2 * 2 * (((choose k).1 / 2 : ℕ) : ℤ) + sgn (choose k).2 =
      sgn (choose k).2 * (choose k).1 by linear_combination -sgn (choose k).2 * this]
  rwa [e] at this

end NistP.Models.P521Ifma512
