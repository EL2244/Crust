import Proof.X86.Routines.FrodoRowsAs5
import Proof.X86.Routines.FrodoRowsAsVlLaid

/-!
# `frodo_rows_as_vl`: `_CORRECT` and `_SAFE`

The lists of this variant, in the program of `Proof/X86/Routines/FrodoRowsAs5.lean`, with
operations of 256 bits and steps of 16 columns.
-/

namespace FrodoAsm.X86

open Frodo trace_event

/-- The sum of row `r` and column `c`, after the end of a half. -/
private def folded (x : BitVec 512) (r c : Nat) : BitVec 16 :=
  field 16 (zlane x (r % 2)) (4 * (r / 2) + c)

private theorem start_run : as5_starts frodo_rows_as_vl_0 V256 := fun v =>
  ⟨rfl, rfl, rfl, fun _ hl => (zlane_wmap1 hl _ _).trans
    ((congrArg _ (zlane_wmap3 hl _ _ _ _)).trans (as5_ones _)), as5_quiet_of (by decide +kernel) v⟩

private theorem head_run : as5_heads frodo_rows_as_vl_1 V256 := by
  refine fun v => ⟨as5_quiet_of (by decide +kernel) v, ?_⟩
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z]
  simp only [as5_forall, Nat.reduceMul, Nat.reduceAdd]
  wide_eval frodo_rows_as_vl_1 [as5_total_zero, and_self]

/-- A step of 16 columns. -/
private theorem step_pass : as5_pass frodo_rows_as_vl_2 V256 16 := by
  rintro ⟨r, z, zf, m, ev⟩
  rw [file16_eta r, file32_eta z]
  simp only [as5_forall, wlanes, Nat.reduceMul, Nat.reduceAdd, List.forall_mem_cons, as5_four]
  wide_eval frodo_rows_as_vl_2 [as5_total_256 (sz := V256) (by decide), List.cons_append,
    List.nil_append, true_and, and_true, false_imp_iff, List.not_mem_nil, implies_true]

private theorem end_run : as5_ends frodo_rows_as_vl_3 V256 folded := by
  refine fun v h => ⟨as5_quiet_of (by decide +kernel) v, ?_⟩
  obtain ⟨r, z, zf, m, ev⟩ := v
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  rw [file16_eta r, file32_eta z]
  simp only [as5_forall, Nat.reduceMul, Nat.reduceAdd] at h0 h1 ⊢
  wide_eval frodo_rows_as_vl_3 [true_and, List.nil_append]
  simp (disch := decide) only [folded, as5_total, wlanes, bsum_two, bsum_four, zlane_wmap1,
    zlane_wmap2, zlane_wmap3, zlane_wshuf256, field_paddw, h0, h1, as5_blend, as5_dq, as5_qdq,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
    BitVec.reduceToNat, ↓reduceIte]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ac_rfl

private theorem store_run : as5_stores frodo_rows_as_vl_4 folded := by
  refine fun v => ⟨fun i hi => wide_run_keeps_gpr (by revert i; decide +kernel) v,
    wide_run_keeps_vec (by decide +kernel) v,
    ⟨[Stores (v.regs 7#4 + 32#64) 32, Stores (v.regs 7#4 + 0#64) 32], rfl,
      fun _ _ h => inbounds_store_iff.2 ⟨h 32 32 (by decide),
        inbounds_store_iff.2 ⟨h 0 32 (by decide), trace_within_nil _ _⟩⟩⟩, ?_⟩
  obtain ⟨g, z, zf, m, ev⟩ := v
  rw [file16_eta g, file32_eta z]
  wide_eval frodo_rows_as_vl_4 [true_and]
  intro r hr k hk
  have two : ∀ (a : BitVec 64) (x y : BitVec 512),
      load16 (a + BitVec.ofNat 64 (2 * (8 * r + k))) (store256 (a + 32#64)
        (zero_ext y) (store256 a (zero_ext x) m)) =
      field 16 (zlane (if r < 2 then x else y) (r % 2)) k := fun a x y => by
    rw [field_zlane (k := 8) rfl _ _ hk]
    split
    · refine Eq.trans (load_write_outside (n := 16) (k := 2) (K := 32) (j := 32) a _ (by omega)
        (by omega) (by omega)) ?_
      exact (read16_write256 (by omega) _ _ m).trans
        ((field_zx _ (by omega)).trans (congrArg _ (by omega)))
    · rw [show 2 * (8 * r + k) = 32 + 2 * (8 * (r % 2) + k) by omega, ← Arm.add_ofNat_add_ofNat]
      exact (read16_write256 (by omega) _ _ _).trans (field_zx _ (by omega))
  rw [two]
  clear two
  revert r k
  simp (disch := decide) only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
    implies_true, folded, zlane_wmap2, as5_qdq, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv,
    Nat.reduceMod, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, and_self]

private theorem half_run {o1 o2 : Nat} : as5_halves (.seq (.run frodo_rows_as_vl_1) <|
    .seq (.loop o1 o2 <| .run frodo_rows_as_vl_2) <| .run frodo_rows_as_vl_3) V256 folded := by
  intro c pc ws a b o t v hn ha hb ht hv hz
  unfold valid_n at hn
  refine reaches_seq (M := fun y => c.cols V256 a b o (t + 1) v.mem
      (wlow V256 (v.zmm 0#5)) 0 y.regs y.zmm y.mem ∧
      y.regs 11#4 = c.rows + BitVec.ofNat 64 (a + 2 * c.n))
    (reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
      ⟨as5_head_cols head_run hv hz, ?_⟩) fun y _ hy =>
    reaches_imp (as5_tail_reaches step_pass end_run rfl (q := c.n / 16) (by omega) (by omega)
      (by omega) ha hb ht hy.1 hy.2) fun w _ ⟨w1, w2, w3, w4⟩ => ⟨w1, w2, fun r _ k _ => ?_, w4⟩
  · show v.regs 2#4 + (1#64 * v.regs 1#4 + 0#64) = _
    rw [hv.1, hv.2.2.1, BitVec.one_mul, BitVec.add_zero, Arm.add_ofNat_add_ofNat]
  · rw [w3, folded, zlane_wlow (sz := V256) (l := r % 2) (Nat.mod_lt r Nat.two_pos),
      folded]

private theorem both :
    rows_as_correct frodo_rows_as_vl_mc high_zero ∧ rows_as_safe frodo_rows_as_vl_mc :=
  as5_of_parts start_run half_run store_run frodo_rows_as_vl_mc_bridge frodo_rows_as_vl_ok
    (by decide)

/-- A call writes the product of the rows and `S`. -/
theorem FRODO_ROWS_AS_VL_SUBROUTINE_CORRECT : rows_as_correct frodo_rows_as_vl_mc high_zero :=
  both.1

theorem FRODO_ROWS_AS_VL_SUBROUTINE_SAFE : rows_as_safe frodo_rows_as_vl_mc := both.2

end FrodoAsm.X86
