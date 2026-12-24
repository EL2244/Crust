import Refine.PingoHelped.Proof.Record.Rows
import Refine.PingoHelped.Statement.DealtRows
/-! # shaping on the rows for dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Far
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

theorem shaping_row (hw : Words64) {r l} (hd : l ∈ dealtLines) (h : IsLine r l) : rows.Row.shaping r ⦃ d => IsRow d (Dealt.shaping l) ⦄ := by
  have hl : l ∈ online ∨ l ∈ aheadLines ∨ l ∈ dealtLines := .inr (.inr hd)
  unfold Dealt.shaping
  split <;> rename_i c1
  · exact spec_mono (shaping_ten h hl c1) fun _ e => e.2
  obtain ⟨t1, t2, t3, t4⟩ := (by decide +kernel : ∀ l ∈ dealtLines, l.cell ≠ 10 →
    l.cell = 11 ∧ l.base.active = 25 ∧ l.base.dev1 = 120000 ∧ l.base.dev2 = 21250) l hd c1
  have c := h.2.2.2.2.1
  obtain ⟨-, -, -, n1, n2, n3, -⟩ := h.1
  rw [t2] at n1; rw [t3] at n2; rw [t4] at n3; rw [t1] at c
  have b : rows.CELL_BITS.val = 10 := by simp [rows.CELL_BITS]
  have m64 := hw.max
  have w : System.Platform.numBits = 64 := hw
  suffices rows.Row.shaping r ⦃ d => ∃ d0, IsRow d0 l.base ∧ ∃ x y z, d = { d0 with row := { d0.row with active := x, dev1 := y, dev2 := z } } ∧
      x.val = 6710886400 ∧ y.val = (1966080000 : ℕ) ∧ z.val = (386474946 : ℕ) ⦄ by
    refine spec_mono this ?_
    rintro _ ⟨d0, k, x, y, z, rfl, hx, hy, hz⟩
    exact ⟨k.T, k.N, k.f, hx, hy, hz, k.nE, k.Bt, k.v0, k.v1, k.far, k.half, k.theta, k.extra⟩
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
  refine ⟨d, d2, _, _, _, rfl, ?_⟩
  exact ⟨v12, v13, by omega⟩

theorem shapings : Dealt.Shaping := fun hw r l hl h => ⟨derive_line h (.inr (.inr hl)), by
  obtain ⟨d, e, k⟩ := spec_imp_exists (shaping_row hw hl h)
  rw [e]
  exact (spec_ok _).2 ⟨k, by rw [nonce.Samplers.of, e, bind_tc_ok]⟩⟩

end Refine.PingoHelped.Far
