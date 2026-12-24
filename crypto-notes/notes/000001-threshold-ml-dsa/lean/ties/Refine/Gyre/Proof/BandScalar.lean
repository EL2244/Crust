import Refine.Gyre.Proof.Basic
import Rust.Gyre.Funs.Band
import Gyre.Band.Statement
/-! # The tests on one coefficient -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Band (Inside verdict)

theorem hcast_val (x : U32) : (UScalar.hcast .I64 x).val = x.val := by
  have := x.hBounds
  simp only [UScalar.hcast_val_eq, IScalarTy.I64_numBits_eq, UScalarTy.numBits, Int.bmod_def] at *
  split_ifs <;> omega
@[step] theorem QI_spec : band.QI ⦃ r => r.val = 8380417 ⦄ := by
  unfold band.QI
  exact (spec_ok _).2 ((hcast_val _).trans (by rw [Mldsa.Q_val]; rfl))
theorem BETA_val : band.BETA.val = 196 := by unfold band.BETA; rfl
theorem GAMMA2_val : band.GAMMA2.val = 261888 := by unfold band.GAMMA2; rfl
theorem SHIFT_val : band.SHIFT.val = 261880 := by unfold band.SHIFT; rfl
theorem CENTRE_val : band.CENTRE.val = 523776 := by unfold band.CENTRE; rfl
theorem tryMk_spec {v : ℤ} (hb : IScalar.inBounds .I64 v) : IScalar.tryMk .I64 v ⦃ r => r.val = v ⦄ := by
  have := IScalar.tryMkOpt_eq .I64 v
  unfold IScalar.tryMk
  cases h : IScalar.tryMkOpt .I64 v with
  | none => rw [h] at this; exact absurd hb this
  | some y => rw [h] at this; exact (spec_ok _).2 this.1
theorem div_euclid_spec (x y : I64) (hy : 0 < y.val) : core.num.I64.div_euclid x y ⦃ r => r.val = x.val / y.val ⦄ := by
  unfold core.num.I64.div_euclid
  rw [if_neg (by omega)]
  have h1 : x.val / y.val ≤ max x.val 0 := by
    rcases le_total 0 x.val with h | h
    · exact (Int.ediv_le_self _ h).trans (le_max_left _ _)
    · exact (Int.ediv_nonpos_of_nonpos_of_neg h hy).trans (le_max_right _ _)
  have h2 : min x.val 0 ≤ x.val / y.val := by
    rcases le_total 0 x.val with h | h
    · exact (min_le_right _ _).trans (Int.ediv_nonneg h hy.le)
    · exact (min_le_left _ _).trans (Int.le_ediv_of_mul_le hy (by nlinarith))
  have hb : IScalar.inBounds .I64 (x.val / y.val) := by
    have := x.hBounds
    simp only [IScalar.inBounds, IScalarTy.I64_numBits_eq] at *
    omega
  exact tryMk_spec hb
theorem rem_euclid_spec (x y : I64) (hy : 0 < y.val) : core.num.I64.rem_euclid x y ⦃ r => r.val = x.val % y.val ⦄ := by
  unfold core.num.I64.rem_euclid
  rw [if_neg (by omega)]
  have h1 := Int.emod_nonneg x.val hy.ne'; have h2 := Int.emod_lt_of_pos x.val hy
  have := y.hBounds
  refine tryMk_spec ?_
  simp only [IScalar.inBounds, IScalarTy.I64_numBits_eq] at *
  omega
theorem abs_spec (x : I64) (h : -2 ^ 62 ≤ x.val) : core.num.I64.abs x ⦃ r => r.val = |x.val| ⦄ := by
  unfold core.num.I64.abs
  split
  · step as ⟨r, hr⟩
    rw [hr, abs_of_neg ‹_›]
  · exact (spec_ok _).2 (abs_of_nonneg (by omega)).symm

theorem offset_spec {d : U32} {δ : Fq} (hd : Is d δ) :
    band.offset d ⦃ o => o.val = Gyre.Online.offset δ ∧ -256 < o.val ∧ o.val ≤ 0 ⦄ := by
  unfold band.offset
  have h1 := hcast_val d; have h2 := hd.1; have h3 := hd.val
  unfold q at h2
  simp only [lift, bind_tc_ok]
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have e4' : i4.val = (8380417 - d.val) / 256 := by
    rw [e4, e3, e2, h1, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨o, eo⟩
  rw [Gyre.Online.offset, ← h3]
  unfold q
  omega
theorem inside_spec (x : I64) : band.inside x ⦃ b => b = true ↔ Inside x.val ⦄ := by
  unfold band.inside Inside q
  have := BETA_val
  step as ⟨i, e⟩
  split
  · step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    scalar_tac
theorem verdict_none {δ : Fq} {W : ZMod 16} {e x o r : ℤ} (ho : o = Gyre.Online.offset δ) (hr : (x + W.val) / 16 - 261880 = r)
    (h : ¬ (o + 3136 ≤ x ∧ x < o + 8377281 ∧ |r| < 261692)) : none = verdict δ W e x := by
  unfold verdict
  rw [← ho, hr, if_neg]
  intro c; exact h ⟨by omega, by have := c.2.1; unfold q at this; omega, by omega⟩
theorem verdict_some {δ : Fq} {W : ZMod 16} {e x o r : ℤ} {b : Bool} (ho : o = Gyre.Online.offset δ)
    (hr : (x + W.val) / 16 - 261880 = r) (h : o + 3136 ≤ x ∧ x < o + 8377281 ∧ |r| < 261692)
    (hb : b = true ↔ 261888 < r + e ∨ r + e < if W = 0 then -261888 else -261887) : some b = verdict δ W e x := by
  unfold verdict
  rw [← ho, hr, if_pos ⟨by omega, by unfold q; omega, by omega⟩]
  exact congrArg some (Bool.eq_iff_iff.2 (hb.trans decide_eq_true_iff.symm))
theorem verdict_spec {d w : U32} {δ : Fq} {W : ZMod 16} (hd : Is d δ) (hw : w.val = W.val) (e x : I64)
    (he : |e.val| ≤ 2 ^ 40) (hx : |x.val| ≤ 2 ^ 40) : band.verdict d w e x ⦃ o => o = verdict δ W e.val x.val ⦄ := by
  unfold band.verdict
  have := BETA_val; have := GAMMA2_val; have := SHIFT_val
  have h1 := hcast_val w; have h2 := ZMod.val_lt W
  have he := abs_le.1 he; have hx := abs_le.1 hx
  have h0 : w = 0#u32 ↔ W = 0 := ⟨fun h => by rw [← ZMod.val_eq_zero, ← hw, h]; rfl,
    fun h => UScalar.eq_of_val_eq (by rw [hw, h]; rfl)⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  refine spec_bind (div_euclid_spec i1 16#i64 (by decide)) fun i2 e2 => ?_
  have e2' : i2.val = (x.val + W.val) / 16 := by rw [e2, e1, h1, hw]; rfl
  step as ⟨r, er⟩
  have er' : (x.val + W.val) / 16 - 261880 = r.val := by omega
  refine spec_bind (offset_spec hd) fun o ⟨eo, o1, o2⟩ => ?_
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  by_cases c1 : i4 ≤ x
  swap
  · rw [if_neg c1]; exact (spec_ok _).2 (verdict_none eo er' fun c => c1 (show i4.val ≤ x.val by omega))
  rw [if_pos c1]
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  by_cases c2 : x < i8
  swap
  · rw [if_neg c2]; exact (spec_ok _).2 (verdict_none eo er' fun c => c2 (show x.val < i8.val by omega))
  rw [if_pos c2]
  refine spec_bind (abs_spec r (by omega)) fun i9 e9 => ?_
  step as ⟨i10, e10⟩
  by_cases c3 : i9 < i10
  swap
  · rw [if_neg c3]; exact (spec_ok _).2 (verdict_none eo er' fun c => c3 (show i9.val < i10.val by omega))
  rw [if_pos c3]
  have hC : o.val + 3136 ≤ x.val ∧ x.val < o.val + 8377281 ∧ |r.val| < 261692 :=
    have c1 : i4.val ≤ x.val := c1; have c2 : x.val < i8.val := c2; have c3 : i9.val < i10.val := c3
    ⟨by omega, by omega, by omega⟩
  have key : (if w = 0#u32 then -. band.GAMMA2 else do let i11 ← -. band.GAMMA2; i11 + 1#i64 : Result I64) ⦃ b =>
      b.val = if W = 0 then -261888 else -261887 ⦄ := by
    by_cases c : w = 0#u32
    · rw [if_pos c, if_pos (h0.1 c)]
      step as ⟨b, eb⟩
      omega
    · rw [if_neg c, if_neg (mt h0.2 c)]
      step as ⟨b, eb⟩
      step as ⟨b', eb'⟩
      omega
  refine spec_bind key fun b eb => ?_
  step as ⟨i11, e11⟩
  by_cases c4 : band.GAMMA2 < i11
  · rw [if_pos c4]; exact (spec_ok _).2 (verdict_some eo er' hC ⟨fun _ => .inl (by have : band.GAMMA2.val < i11.val := c4; omega), fun _ => rfl⟩)
  · rw [if_neg c4]
    step as ⟨i12, e12⟩
    refine verdict_some eo er' hC ?_
    have : ¬ band.GAMMA2.val < i11.val := c4
    rw [← eb, decide_eq_true_iff]
    show i12.val < b.val ↔ _
    omega
end Refine.Gyre
