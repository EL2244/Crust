import Proof.X86.Step
import Proof.Common.MemoryWords
import Proof.Model.X86Statements
import Proof.X86.Routines.FrodoAesStart
import Proof.X86.Routines.FrodoRowsSa2
import Proof.X86.Routines.FrodoRowsSaAvx2Laid

/-!
# `frodo_rows_sa_avx2`: `_CORRECT` and `_SAFE`

The routine is the group `sa2_*` of `FrodoRowsSa2.lean` on its arguments.
-/

namespace FrodoAsm.X86

open Frodo

/-- What a call leaves in the output, over loads. -/
private def added (out s rows : BitVec 64) (first n stride : Nat) (m m' : Memory) : Prop :=
  ∀ k j, k < 8 → j < n → load16 (out + BitVec.ofNat 64 (2 * (k * n + j))) m' =
    load16 (out + BitVec.ofNat 64 (2 * (k * n + j))) m + bsum 4 fun r =>
      load16 (s + BitVec.ofNat 64 (2 * (k * n + first + r))) m *
        load16 (rows + BitVec.ofNat 64 (0 + r * stride + 2 * j)) m

private theorem sa2_run {out s rows sp : BitVec 64} {first n stride pc len : Nat}
    (hn : valid_n n ∧ first + 4 ≤ n ∧ 2 * n ≤ stride ∧ stride ≤ 4096)
    (hs : separate pc len sp [(s, 16 * n), (rows, 4 * stride)] [(out, 16 * n)]) (v : wide_state)
    (hc : called [out, s + BitVec.ofNat 64 (2 * first), rows, BitVec.ofNat 64 n,
      BitVec.ofNat 64 stride] sp v.regs) :
    reaches ⟨pc + 4, sp, 0⟩ [(s, 16 * n), (rows, 4 * stride), (out, 16 * n)] [(out, 16 * n)]
      frodo_rows_sa_avx2_prog v fun w =>
        abi_kept v w ∧ added out s rows first n stride v.mem w.mem := by
  obtain ⟨h7, h6, h2, h1, h8⟩ : v.regs 7#4 = out ∧ v.regs 6#4 = s + BitVec.ofNat 64 (2 * first) ∧
      v.regs 2#4 = rows ∧ v.regs 1#4 = BitVec.ofNat 64 n ∧ v.regs 8#4 = BitVec.ofNat 64 stride := by
    simpa [arg_regs] using hc.2
  have ha := hs.2.2 _ List.mem_cons_self
  refine reaches_imp (reaches_seq (sa2_group (len := 4 * stride) (ro := 0)
    ⟨by have := hn.1; unfold valid_n at this; omega,
      ⟨by simp, by simp, fun _ _ => inside_offset (by simp)⟩,
      ⟨by simp, no_overlap_empty _ _⟩, ha _ (by simp), ha _ (by simp)⟩
    hn.2.1 v h7 h6 (h2.trans (BitVec.add_zero _).symm) h1 h8) fun x _ hx =>
      reaches_imp (leave_vex_run _ _ _ x) fun w _ hw => ?_)
    fun w hw h => ⟨runs_keeps_abi hw (by decide), h⟩
  rw [hw.2]
  exact hx.2

/-- A call adds the products with four rows. -/
theorem FRODO_ROWS_SA_AVX2_SUBROUTINE_CORRECT :
    rows_sa_correct frodo_rows_sa_avx2_mc 4 fun _ => True := by
  intro out s rows first n stride S A B pc sp ra hn hs
  refine prog_correct frodo_rows_sa_avx2_mc_bridge frodo_rows_sa_avx2_ok rfl _ _
    (Post := fun m _ m' => added out s rows first n stride m m') hs.1 (sa2_run hn hs) ?_
  rintro m - m' ⟨rfl, rfl, rfl⟩ h
  refine ⟨trivial, adds_rows_of (ofInt_stored _ _) fun k j hk hj => ?_⟩
  have hk7 := Nat.mul_le_mul_right n (Nat.le_of_lt_succ hk)
  rw [show place false n k j = k * n + j from rfl, w16_load_list out m' (by omega),
    w16_load_list out m (by omega), h k j hk hj]
  refine congrArg _ (bsum_congr fun r hr => ?_)
  have := Nat.mul_le_mul_right stride (Nat.le_of_lt_succ hr)
  rw [w16_load_list s m (by omega), stored16_read rows m (by omega), Nat.zero_add]

theorem FRODO_ROWS_SA_AVX2_SUBROUTINE_SAFE : rows_sa_safe frodo_rows_sa_avx2_mc 4 :=
  ⟨fun args pc sp ra => laid_events frodo_rows_sa_avx2_prog 217 0 args pc sp sp ra,
    fun e out s rows first n stride _ _ _ _ hn hs ha => ha ▸ prog_safe frodo_rows_sa_avx2_mc_bridge
      frodo_rows_sa_avx2_ok rfl e (Post := fun m _ m' => added out s rows first n stride m m') hs.1
      (sa2_run hn hs)⟩

end FrodoAsm.X86
