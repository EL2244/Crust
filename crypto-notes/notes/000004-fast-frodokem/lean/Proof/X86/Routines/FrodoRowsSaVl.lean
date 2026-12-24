import Proof.X86.Routines.FrodoRowsSa5
import Proof.X86.Routines.FrodoRowsSaVlLaid

/-!
# `frodo_rows_sa_vl`: `_CORRECT` and `_SAFE`

Each block has 16 columns. Its lists are a head and a pass as
`Proof/X86/Routines/FrodoRowsSa5.lean` has them, with operations of 256 bits.
-/

namespace FrodoAsm.X86

open Frodo

private theorem head_run : sa5_head frodo_rows_sa_vl_1 V256 2 := by
  intro v a o t h2 h8 hm
  refine ⟨?_, rfl, rfl, wide_run_keeps_mem (by decide) v, wide_run_keeps_vec (by decide) v,
    fun j hj => ?_, fun i h h' => wide_run_keeps_gpr (by revert i; decide +kernel) v⟩
  all_goals
    obtain ⟨r, z, zf, m, ev⟩ := v
    dsimp only at h2 h8 hm
    rw [file16_eta r, file32_eta z, h2, h8]
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      Nat.reduceAdd, Nat.reduceMul, true_and]
    wide_eval frodo_rows_sa_vl_1 [← BitVec.ofNat_mul, ← BitVec.ofNat_add,
      Arm.add_ofNat_add_ofNat, sa5_load_eq, Nat.add_assoc, ← Nat.add_mul, Nat.reduceAdd,
      Nat.zero_mul, Nat.zero_add]
  · simp [List.range_succ]
  · simp only [sa5_fields (sz := V256) hj, hm j hj, sa5_halves, sa5_word_offset,
      Nat.add_assoc, and_self, sa5_load_word (by decide) _ _ hj Nat.zero_lt_two,
      sa5_load_word (by decide) _ _ hj Nat.one_lt_two]

private theorem row_run : sa5_row frodo_rows_sa_vl_2 V256 2 := by
  intro v
  refine and_assoc.1 (and_assoc.1 (and_assoc.1 (and_assoc.1 ⟨?_,
    fun i h h' => wide_run_keeps_gpr (by revert i; decide +kernel) v,
    fun j h => wide_run_keeps_vec (by revert j; decide +kernel) v⟩)))
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z]
  simp only [sa5_out, sa5_sum, sa5_store, Nat.reduceAdd, Nat.reduceMul, ite_true]
  wide_eval frodo_rows_sa_vl_2 [sa5_load_eq, List.cons_append, List.nil_append, and_self]

/-- The start: the fixed registers. -/
private theorem start_run {c : sa5_call} {sp : BitVec 64} (v : wide_state)
    (hv : called [c.out, c.s + BitVec.ofNat 64 (2 * c.first), c.rows, BitVec.ofNat 64 c.n,
      BitVec.ofNat 64 c.stride] sp v.regs) :
    c.top V256 0 (wide_run frodo_rows_sa_vl_0 v).regs (wide_run frodo_rows_sa_vl_0 v).zmm := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  obtain ⟨h7, h6, h2, h1, h8⟩ : r 7#4 = c.out ∧ r 6#4 = c.s + BitVec.ofNat 64 (2 * c.first) ∧
      r 2#4 = c.rows ∧ r 1#4 = BitVec.ofNat 64 c.n ∧ r 8#4 = BitVec.ofNat 64 c.stride := by
    simpa [arg_regs] using hv.2
  rw [file16_eta r, file32_eta z, h7, h6, h2, h1, h8]
  unfold sa5_call.top sa5_call.fixed sa5_mask
  wide_eval frodo_rows_sa_vl_0 [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Arm.add_ofNat_add_ofNat,
    Nat.mul_zero, ← Nat.two_mul, Nat.one_mul, true_and]
  exact ⟨by congr 2; omega, fun j hj => by simp only [sa5_fields (sz := V256) hj, sa5_ones]⟩

private theorem both :
    rows_sa_correct frodo_rows_sa_vl_mc 8 high_zero ∧ rows_sa_safe frodo_rows_sa_vl_mc 8 := by
  refine sa5_of_run frodo_rows_sa_vl_mc_bridge frodo_rows_sa_vl_ok (by decide)
    fun c pc sp hc v hm hv => ?_
  have hn := hc.1.1
  unfold valid_n at hn
  let I (u : Nat) (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    c.top V256 (16 * u) r z ∧ c.mem (16 * u) 0 0 m
  refine reaches_seq (M := fun y => I 0 y.regs y.zmm y.mem)
    (reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
      ⟨start_run v hv, ?_⟩) fun y _ hy =>
    reaches_seq (reaches_loop (n := c.n / 16) I (by omega) ?_ hy) fun w _ hw =>
      reaches_imp (leave_evex_run _ _ _ w) fun x _ hx => ⟨hx.1, ?_⟩
  · rw [wide_run_keeps_mem (by decide), hm]
    exact ⟨agrees_outside_refl _ _, fun k j _ _ => by rw [ite_eq_right (by omega), BitVec.add_zero]⟩
  · rintro u x hu ⟨xt, xm⟩
    refine sa5_block (.inl rfl) (by decide) hc head_run row_run (by omega) xt xm fun y yt ym =>
      reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
        ⟨⟨⟨?_, ?_, yt.2.2⟩, ym⟩, ?_⟩
    · show y.regs 7#4 + 32#64 = _
      rw [yt.1, Arm.add_ofNat_add_ofNat]
      rfl
    · show y.regs 2#4 + 32#64 = _
      rw [yt.2.1, Arm.add_ofNat_add_ofNat]
      rfl
    · show some (decide (y.regs 2#4 + 32#64 = y.regs 11#4)) = _
      rw [yt.2.1, yt.2.2.2.2.2.2.1, Arm.add_ofNat_add_ofNat, Option.some.injEq, decide_eq_decide,
        sa5_address_eq _ (by omega) (by omega)]
      omega
  · rw [hx.2.2]
    exact (show 16 * (c.n / 16) = c.n by omega) ▸ hw.2

/-- A call adds the product by eight rows. -/
theorem FRODO_ROWS_SA_VL_SUBROUTINE_CORRECT : rows_sa_correct frodo_rows_sa_vl_mc 8 high_zero :=
  both.1

theorem FRODO_ROWS_SA_VL_SUBROUTINE_SAFE : rows_sa_safe frodo_rows_sa_vl_mc 8 := both.2

end FrodoAsm.X86
