import Refine.PingoHelped.Proof.Record.Derive
import Refine.PingoHelped.Proof.Plans
import Refine.PingoHelped.Proof.Low.Nonce
/-! # Derived numbers and samplers on the rows of all forms -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (run_bind run_need run_orElse run_done run_take run_pure run_map Reading branch_ok branch_err residual_err)
open Refine.Pingo.Sq (b64)

theorem derive_line {r l} (h : IsLine r l) (hl : l ∈ online ∨ l ∈ aheadLines ∨ l ∈ dealtLines) :
    pingo.params.derive r.base ⦃ d => d.row = r.base ∧ IsRow d l.base ⦄ :=
  derive_wide _ _ h.1 (wide l (by simpa only [List.mem_append, or_assoc] using hl))
theorem shaping_ten {r l} (h : IsLine r l) (hl : l ∈ online ∨ l ∈ aheadLines ∨ l ∈ dealtLines) (c : l.cell = 10) :
    rows.Row.shaping r ⦃ d => d.row = r.base ∧ IsRow d l.base ⦄ := by
  have := h.2.2.2.2.1
  have b : rows.CELL_BITS.val = 10 := by simp [rows.CELL_BITS]
  unfold rows.Row.shaping
  step with derive_line h hl as ⟨d, d1, d2⟩
  rw [if_neg (by scalar_tac)]
  exact (spec_ok _).2 ⟨d1, d2⟩
theorem shaping_spec {r l} (h : IsLine r l) (hl : l ∈ online) : rows.Row.shaping r ⦃ d => d.row = r.base ∧ OnRow d l.base ⦄ :=
  spec_mono (shaping_ten h (.inl hl) (online_row hl).2.1) fun _ e => ⟨e.1, e.2, (online_row hl).1⟩

/-- The ranges in which the samplers can be built. -/
def Drawable (a d1 d2 : ℕ) : Prop := 0 < a ∧ a < 2 ^ 62 ∧ d1 * d1 < 2 ^ 63 ∧ d2 * d2 < 2 ^ 63 ∧ 5592406 ≤ d2 * d2 / a ∧
  Gauss.Fits (d1 * d1 / a, 1) (d2 * d2 / a - 5592406, 1) 5 6
theorem with_ok (x : pingo.params.Row) (cell : U32) (hc : cell.val ≤ 11) {a d1 d2 : ℕ} (e : x.active.val = a ∧ x.dev1.val = d1 ∧ x.dev2.val = d2)
    (h : Drawable a d1 d2) : nonce.Samplers.with x cell ⦃ _ => True ⦄ := by
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h
  have q1 : d1 * d1 / a ≤ d1 * d1 := Nat.div_le_self ..
  have q2 : d2 * d2 / a ≤ d2 * d2 := Nat.div_le_self ..
  have var : pingo.shape.variances x ⦃ v => ints v.val = [((d1 * d1 / a : ℕ) : ℤ), ((d2 * d2 / a - 5592406 : ℕ) : ℤ)] ⦄ := by
    unfold pingo.shape.variances
    simp only [lift, bind_tc_ok]
    have ea : (UScalar.hcast .I64 x.active).val = a := by rw [UScalar.hcast_val_eq, e1]; exact b64 (by omega) (by omega)
    have p1 : x.dev1.val * x.dev1.val = (d1 * d1 : ℕ) := by rw [e2]; push_cast; rfl
    have p2 : x.dev2.val * x.dev2.val = (d2 * d2 : ℕ) := by rw [e3]; push_cast; rfl
    have c : pingo.shape.CELL.val = 5592406 := by simp [pingo.shape.CELL]
    step as ⟨i, e⟩
    step as ⟨i1, f1⟩
    step as ⟨i2, f2⟩
    step as ⟨i3, f3⟩
    have v1 : i1.val = (d1 * d1 / a : ℕ) := by rw [f1, e, ea, p1, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; norm_cast
    have v3 : i3.val = (d2 * d2 / a : ℕ) := by rw [f3, f2, ea, p2, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; norm_cast
    step as ⟨i4, f4⟩
    have v4 : i4.val = (d2 * d2 / a - 5592406 : ℕ) := by omega
    show [i1.val, i4.val] = _
    rw [v1, v4]
  have b1 : d1 * d1 / a < 2 ^ 63 := q1.trans_lt t3
  have b2 : d2 * d2 / a - 5592406 < 2 ^ 63 := (Nat.sub_le ..).trans_lt (q2.trans_lt t4)
  generalize d1 * d1 / a = A at var t6 b1
  generalize d2 * d2 / a - 5592406 = B at var t6 b2
  clear q1 q2 t5 t3 t4
  unfold nonce.Samplers.with
  step with var as ⟨v, hv⟩
  have lv : v.val.length = 2 := v.property
  obtain ⟨y, z, e⟩ := List.length_eq_two.1 lv
  have ab : y.val = A ∧ z.val = B := by
    simpa only [e, ints, List.map_cons, List.map_nil, List.cons.injEq, and_true] using hv
  simp only [lift, bind_tc_ok, Refine.Pingo.Dr.L_eq, Refine.Pingo.Dr.K_eq]
  step as ⟨u, eu⟩
  step as ⟨w, ew⟩
  have vu : (IScalar.hcast .U64 u).val = A := by
    rw [IScalar.hcast_val_eq, eu]; simp only [e, List.getElem_cons_zero, ab.1, UScalarTy.numBits]; omega
  have vw : (IScalar.hcast .U64 w).val = B := by
    rw [IScalar.hcast_val_eq, ew]; simp only [e, List.getElem_cons_succ, List.getElem_cons_zero, ab.2, UScalarTy.numBits]; omega
  step with Gauss.new_spec (IScalar.hcast .U64 u, 1#u64) (IScalar.hcast .U64 w, 1#u64) 5#usize 6#usize (by rw [vu, vw]; exact t6) as ⟨s, hs⟩
  have c : (IScalar.hcast .U64 pingo.params.Q).val = 8380417 := by simp [pingo.params.Q, IScalar.hcast_val_eq]
  step as ⟨a1, ea⟩
  have va : a1.val = 2 ^ 40 := by rw [ea]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
  step as ⟨r1, g1⟩
  step as ⟨r2, g2⟩
  have vq : 0 < r2.val := by
    rw [g2, g1, c, Nat.shiftRight_eq_div_pow]
    exact Nat.div_pos ((Nat.pow_le_pow_right (by norm_num) hc).trans (by norm_num)) (by positivity)
  step as ⟨r3, g3⟩
  have : r3.val ≤ 2 ^ 40 := by rw [g3, va]; exact Nat.div_le_self ..
  step as ⟨r4, g4⟩
  obtain ⟨o, ho⟩ := Refine.Pingo.Dr.rounder_new
  rw [ho]
  simp only [bind_tc_ok, spec_ok]

theorem samplers_ok (hw : Words64) {r l} (h : IsLine r l) (hl : l ∈ online ∨ l ∈ aheadLines ∨ l ∈ dealtLines) : ∃ s, nonce.Samplers.of r = ok s := by
  have t : ∀ l ∈ online ++ aheadLines ++ dealtLines, if l.cell = 10 then Drawable l.base.active l.base.dev1 l.base.dev2
      else l.cell = 11 ∧ l.base.active = 25 ∧ l.base.dev1 = 120000 ∧ l.base.dev2 = 21250 := by unfold Drawable; decide +kernel
  have t := t l (by simpa only [List.mem_append, or_assoc] using hl)
  have c := h.2.2.2.2.1
  obtain ⟨-, -, -, n1, n2, n3, -⟩ := h.1
  suffices nonce.Samplers.of r ⦃ _ => True ⦄ from (spec_imp_exists this).imp fun _ e => e.1
  unfold nonce.Samplers.of
  split at t <;> rename_i c1
  · step with shaping_ten h hl c1 as ⟨d, d1, _⟩
    exact with_ok _ _ (by omega) (by rw [d1]; exact ⟨n1, n2, n3⟩) t
  obtain ⟨t1, t2, t3, t4⟩ := t
  rw [t2] at n1; rw [t3] at n2; rw [t4] at n3; rw [t1] at c
  have b : rows.CELL_BITS.val = 10 := by simp [rows.CELL_BITS]
  have m64 := hw.max
  have w : System.Platform.numBits = 64 := hw
  have sh : rows.Row.shaping r ⦃ d => d.row.active.val = 6710886400 ∧ d.row.dev1.val = (1966080000 : ℕ) ∧ d.row.dev2.val = (386474946 : ℕ) ⦄ := by
    unfold rows.Row.shaping
    step with derive_line h hl as ⟨d, d1, d2⟩
    rw [if_pos (by scalar_tac)]
    simp only [lift, bind_tc_ok]
    step as ⟨i, e⟩
    have v : i.val = 2 ^ 26 := by rw [e]; simp [I64.size, I64.numBits]; decide
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have v2 : i2.val = 5592406 := by rw [e2, e1, v]; decide
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have v5 : i5.val = 2 ^ 24 := by rw [e5, show i4.val = 24 by omega]; simp [I64.size, I64.numBits]; decide
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have v7 : i7.val = 1398102 := by rw [e7, e6, v5]; decide
    step as ⟨i8, e8⟩
    have p : r.base.dev2.val * r.base.dev2.val = 451562500 := by rw [n3]; rfl
    step as ⟨i9, e9⟩
    have ea : (UScalar.hcast .I64 r.base.active).val = 25 := by rw [UScalar.hcast_val_eq, n1]; decide
    step as ⟨i10, e10⟩
    have v10 : i10.val = 18062500 := by rw [e10, e9, ea, p]; decide
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    have v12 : i12.val = 6710886400 := by rw [e12, n1, Usize.size, Usize.numBits, UScalarTy.numBits, w]; decide
    step as ⟨i13, e13⟩
    have v13 : i13.val = 1966080000 := by rw [e13, n2]; simp [I64.size, I64.numBits]; decide
    have eb : (UScalar.hcast .I64 i12).val = 6710886400 := by rw [UScalar.hcast_val_eq, v12]; decide
    have p' : i11.val * (UScalar.hcast .I64 i12).val = 149362883271065600 := by rw [eb, show i11.val = 22256804 by omega]; rfl
    step as ⟨i14, e14⟩
    step as ⟨i15, e15⟩
    have v15 : i15.val = 149362883271065599 := by omega
    simp only [core.num.I64.isqrt, if_neg (show ¬ i15.val < 0 by omega), bind_tc_ok]
    generalize hs : (⟨BitVec.ofNat 64 i15.val.toNat.sqrt⟩ : I64) = s
    have vs : s.val = 386474945 := by rw [← hs, v15]; show (BitVec.ofNat 64 _).toInt = _; decide +kernel
    step as ⟨i16, e16⟩
    exact ⟨v12, v13, by omega⟩
  step with sh as ⟨d, d1, d2, d3⟩
  exact with_ok _ _ (by omega) ⟨d1, d2, d3⟩ (by unfold Drawable; decide +kernel)

end Refine.PingoHelped
