import Proof.X86.Step
import Proof.Common.MemoryWords
import Proof.Frodo.Mem
import Proof.Frodo.Sample
import Proof.Model.X86Statements
import Proof.X86.Routines.FrodoSampleLaid
import Proof.X86.WideEval
import Proof.X86.WideLanes

/-!
# `frodo_sample`: `_CORRECT` and `_SAFE`

The routine has each word of the table in every element of a register, and replaces sixteen words
by their samples in each pass.
-/

namespace FrodoAsm.X86

open Frodo trace_event

/-- Register `4 + i` has `T i` in each element of its two low lanes. -/
private def filled (T : Nat → BitVec 16) (z : BitVec 5 → BitVec 512) : Prop :=
  ∀ l e, l < 2 → e < 8 → ∀ i, i < 12 → field 16 (zlane (z (BitVec.ofNat 5 (4 + i))) l) e = T i

/-- Word `i` of an array. -/
private abbrev wd16 (a : BitVec 64) (m : Memory) (i : Nat) : BitVec 16 :=
  load16 (a + BitVec.ofNat 64 (2 * i)) m

/-- The head: the end of the array, and the table in the registers. -/
private theorem smp_head (v : wide_state) :
    (wide_run frodo_sample_0 v).ev =
        ((List.range 12).reverse.map fun i => Loads (v.regs 6#4 + BitVec.ofNat 64 (2 * i)) 2) ++
          v.ev ∧
      (wide_run frodo_sample_0 v).mem = v.mem ∧ (wide_run frodo_sample_0 v).regs 7#4 = v.regs 7#4 ∧
      (wide_run frodo_sample_0 v).regs 2#4 = v.regs 2#4 + v.regs 7#4 ∧
      filled (wd16 (v.regs 6#4) v.mem) (wide_run frodo_sample_0 v).zmm := by
  refine ⟨rfl, rfl, rfl, rfl, fun l e hl he => ?_⟩
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z]
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, Nat.reduceAdd,
    wd16, Nat.reduceMul]
  wide_eval frodo_sample_0 [zlane_wdup (sz := V256) hl,
    field_pdup (w := 16) (j := e) (h := by omega),
    zlane_duplicate (n := 16) _ rfl (Nat.zero_lt_succ 3),
    field_duplicate_self (w := 16) (n := 128) (j := 0) _ (by decide), and_self]

/-- A pass: one store, of the samples of the sixteen words there. -/
private theorem smp_pass (v : wide_state) {T : Nat → BitVec 16} (hz : filled T v.zmm) :
    (wide_run frodo_sample_1 v).ev =
        [Stores (v.regs 7#4) 32, Loads (v.regs 7#4) 32] ++ v.ev ∧
      (wide_run frodo_sample_1 v).regs 7#4 = v.regs 7#4 + 32#64 ∧
      (wide_run frodo_sample_1 v).regs 2#4 = v.regs 2#4 ∧
      (wide_run frodo_sample_1 v).zf = some (decide (v.regs 7#4 + 32#64 = v.regs 2#4)) ∧
      ∃ Y : BitVec 256, (wide_run frodo_sample_1 v).mem = store256 (v.regs 7#4) Y v.mem ∧
        ((∀ i, i < 12 → (T i).toNat < 32768) → ∀ j, j < 16 →
          field 16 Y j = sample16 T (wd16 (v.regs 7#4) v.mem j)) := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z]
  wide_eval frodo_sample_1 [true_and, List.cons_append, List.nil_append]
  refine ⟨_, rfl, fun hT j hj => ?_⟩
  have hl : j / 8 < wlanes V256 := Nat.div_lt_of_lt_mul hj
  have he : j % 8 < 8 := Nat.mod_lt _ (by decide)
  have ht := hz _ _ hl he
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, Nat.reduceAdd,
    true_and] at ht
  rw [field_zx _ (by omega), field_eq_zlane (k := 8) rfl, ← sample16_gt_masks' hT]
  simp only [zlane_wmap1 hl, zlane_wmap2 hl, zlane_wlow hl, zlane_read256 hl, field16_read128 he,
    field_pxor, field_psubw he, field_paddw he,
    field_pcmpgtw he, field_psrlw he, field_psllw he, field_psraw he, ht, Arm.add_ofNat_add_ofNat,
    show 16 * (j / 8) + 2 * (j % 8) = 2 * j by omega]

private theorem smp_run {x table sp : BitVec 64} {len : Nat} (pc : Nat)
    (hlen : 0 < len ∧ len % 128 = 0) (hfit : len < 2 ^ 64) (v : wide_state)
    (hc : called [x, table, BitVec.ofNat 64 len] sp v.regs) :
    reaches ⟨pc + 4, sp, 0⟩ [(table, 24), (x, len)] [(x, len)] frodo_sample_prog v fun w =>
      abi_kept v w ∧ ((∀ i, i < 12 → (wd16 table v.mem i).toNat < 32768) →
        ∀ i, i < len / 2 → wd16 x w.mem i = sample16 (wd16 table v.mem) (wd16 x v.mem i)) := by
  obtain ⟨h7, h6, h2⟩ : v.regs 7#4 = x ∧ v.regs 6#4 = table ∧ v.regs 2#4 = BitVec.ofNat 64 len := by
    simpa [arg_regs] using hc.2
  refine reaches_imp ?_ fun w hw h => ⟨runs_keeps_abi hw (by decide), h⟩
  -- After `u` passes the first `16 u` words are samples, and the others are as they were.
  let I (u : Nat) (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    r 7#4 = x + BitVec.ofNat 64 (32 * u) ∧ r 2#4 = x + BitVec.ofNat 64 len ∧
      filled (wd16 table v.mem) z ∧ ((∀ i, i < 12 → (wd16 table v.mem i).toNat < 32768) →
        ∀ i, i < len / 2 → wd16 x m i =
          if i < 16 * u then sample16 (wd16 table v.mem) (wd16 x v.mem i) else wd16 x v.mem i)
  obtain ⟨e0, m0, r7, r2, z0⟩ := smp_head v
  refine reaches_seq (M := fun y => I 0 y.regs y.zmm y.mem) (reaches_run [] e0 ?_ nofun fun _ => ?_)
    fun y _ hy => reaches_seq (reaches_loop (n := len / 32) I (by omega) ?_ hy) fun w _ hw =>
      reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ hT i hi => ?_
  · refine inbounds_loads fun i hi => ?_
    have := List.mem_range.1 (List.mem_reverse.1 hi)
    rw [h6]
    exact inside_offset (n := 24) List.mem_cons_self (by omega)
  · exact ⟨by rw [r7, h7, BitVec.add_zero], by rw [r2, h2, h7, BitVec.add_comm], h6 ▸ z0,
      fun _ i _ => by rw [m0, ite_eq_right (by omega)]⟩
  · rintro u y hu ⟨i7, i2, iz, im⟩
    obtain ⟨e1, r7, r2, zf, Y, m1, hY⟩ := smp_pass y iz
    rw [i7] at e1 r7 zf m1 hY
    rw [Arm.add_ofNat_add_ofNat] at r7 zf
    refine reaches_run [(x, len)] e1 ?_ (fun _ h => ⟨h, no_overlap_empty _ _⟩) fun _ =>
      ⟨⟨r7, r2.trans i2, fun l e hl he i hi => ?_, fun hT i hi => ?_⟩, ?_⟩
    · exact inbounds_store_iff.2 ⟨inside_offset (n := len) (by simp) (by omega),
        inbounds_load_iff.2 ⟨inside_offset (n := len) (by simp) (by omega),
          trace_within_nil _ _⟩⟩
    · rw [wide_run_keeps_vec (by revert i; decide +kernel)]
      exact iz l e hl he i hi
    · rw [m1]
      by_cases hin : 16 * u ≤ i ∧ i < 16 * u + 16
      · have hoff : 32 * u + 2 * (i - 16 * u) = 2 * i := by omega
        have h1 := (read16_write256 (j := i - 16 * u) (by omega) (x + BitVec.ofNat 64 (32 * u)) Y
          y.mem).trans (hY hT _ (by omega))
        have h2 := im hT i hi
        rw [ite_eq_right (by omega)] at h2
        rw [wd16, Arm.add_ofNat_add_ofNat, hoff] at h1
        rw [ite_eq_left (by omega), ← h2]
        exact h1
      · refine (load_write_outside (n := 16) (k := 2) (K := 32) x y.mem (by omega) (by omega)
          (by omega)).trans ((im hT i hi).trans ?_)
        exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
    · rw [zf, i2]
      simp only [BitVec.add_right_inj, Option.some.injEq, decide_eq_decide]
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit,
        Nat.mod_eq_of_lt (by omega)]
      omega
  · exact (hw.2.2.2 hT i hi).trans (ite_eq_left (by omega))

/-- A call replaces each word by its sample. -/
theorem FRODO_SAMPLE_SUBROUTINE_CORRECT : sample_correct frodo_sample_mc := by
  intro x table len X T pc sp ra hlen hs
  refine prog_correct frodo_sample_mc_bridge frodo_sample_ok rfl _ _
    (Post := fun m _ m' => (∀ i, i < 12 → (wd16 table m i).toNat < 32768) →
      ∀ i, i < len / 2 → wd16 x m' i = sample16 (wd16 table m) (wd16 x m i)) hs.1
    (smp_run pc hlen (no_overlap_length_lt (hs.1 _ List.mem_cons_self).2 (by decide))) ?_
  rintro m - m' ⟨rfl, rfl, hT⟩ h
  have ht : ∀ i, i < 12 → w16 (load_list table 24 m) i = wd16 table m i := fun i hi =>
    w16_load_list table m (by omega)
  refine samples_of (by simp only [length_load_list]) fun i hi => ?_
  rw [length_load_list] at hi
  rw [w16_load_list x m' (by omega), w16_load_list x m (by omega)]
  refine (h (fun i hi => ht i hi ▸ toNat_w16_lt (hT i hi)) i hi).trans ?_
  exact congrArg (signed _) (bsum_congr fun i hi => by rw [ht i hi])

theorem FRODO_SAMPLE_SUBROUTINE_SAFE : sample_safe frodo_sample_mc :=
  ⟨fun args pc sp ra => laid_events frodo_sample_prog 221 0 args pc sp sp ra,
    fun e x table len pc _ _ _ hlen hs ha => ha ▸ prog_safe frodo_sample_mc_bridge frodo_sample_ok
      rfl e (Post := fun m _ m' => (∀ i, i < 12 → (wd16 table m i).toNat < 32768) →
        ∀ i, i < len / 2 → wd16 x m' i = sample16 (wd16 table m) (wd16 x m i)) hs.1
      (smp_run pc hlen (no_overlap_length_lt (hs.1 _ List.mem_cons_self).2 (by decide)))⟩

end FrodoAsm.X86
