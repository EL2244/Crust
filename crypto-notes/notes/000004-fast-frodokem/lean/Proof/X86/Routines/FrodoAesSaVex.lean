import Proof.X86.Routines.FrodoAesVex
import Proof.X86.Routines.FrodoRowsSa2

/-!
# What `frodo_aes_sa_vaes` and `frodo_aes_sa_aesni` share

The output is cleared first, and each pass adds the product of four columns of `S` with the four
rows of the matrix that it has stored.
-/

namespace FrodoAsm.X86

open Frodo trace_event

abbrev sav_parts (log : Nat) (shape head step : List instruction) (a b o1 o2 o3 o4 : Nat) :
    aes_parts :=
  ⟨log, 64, shape, head, step, frodo_leave_vex,
    .seq (.run frodo_vex_init) <| .loop a b <| .run frodo_vex_zero,
    .seq (.run frodo_vex_sa_call) <| .seq (.run frodo_sa2_start) <| .loop o1 o2 <|
      .seq (.run frodo_sa2_head) <| .seq (.loop o3 o4 <| .run frodo_sa2_step) <| .run frodo_sa2_end,
    0⟩

variable {c : aes_call}

private theorem out_apart (hc : c.ok) :
    no_overlap (c.scratch, 30976 + 16 * c.n) (c.out, 16 * c.n) ∧
      no_overlap (c.sp - 144#64, 144) (c.out, 16 * c.n) :=
  have h := (List.pairwise_cons.1 hc.written).1
  ⟨no_overlap_symm (h _ (by simp)), no_overlap_symm (h _ (by simp))⟩

/-- The output is cleared. -/
private theorem clear (hc : c.ok) {a b : Nat} (v : wide_state) (h7 : v.regs 7#4 = c.out)
    (h9 : v.regs 9#4 = BitVec.ofNat 64 (2 * c.n)) :
    reaches c.site c.rr c.own (.seq (.run frodo_vex_init) <| .loop a b <| .run frodo_vex_zero) v
      fun w => ∀ i, i < 8 * c.n →
        load16 (c.out + BitVec.ofNat 64 (2 * i)) w.mem = 0#16 := by
  have hs := hc.size
  let I (t : Nat) (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    r 7#4 = c.out + BitVec.ofNat 64 (32 * t) ∧ r 0#4 = c.out + BitVec.ofNat 64 (16 * c.n) ∧
      z 0#5 = 0#512 ∧ ∀ i, i < 16 * t → load16 (c.out + BitVec.ofNat 64 (2 * i)) m = 0#16
  refine reaches_seq (M := fun y => I 0 y.regs y.zmm y.mem)
    (reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
      ⟨h7.trans (BitVec.add_zero _).symm, ?_, wmap2_pxor_self V128 (v.zmm 0#5), nofun⟩)
    fun y _ hy => reaches_imp (reaches_loop (n := c.n / 2) I (by omega) ?_ hy)
      fun w _ hw i hi => hw.2.2.2 i (by omega)
  · show v.regs 7#4 + (8#64 * v.regs 9#4 + 0#64) = _
    rw [h7, h9, BitVec.add_zero, ← BitVec.ofNat_mul, ← Nat.mul_assoc]
  rintro t y ht ⟨y7, y0, yz, ym⟩
  have n7 : y.regs 7#4 + 32#64 = c.out + BitVec.ofNat 64 (32 * (t + 1)) := by
    rw [y7, Arm.add_ofNat_add_ofNat, Nat.mul_succ]
  refine reaches_run (evs := [Stores (y.regs 7#4 + 0#64) 32]) [(c.out, 16 * c.n)] rfl
    (inbounds_store_iff.2 ⟨?_, trace_within_nil _ _⟩)
    (List.forall_mem_singleton.2 ⟨List.mem_cons_self, (out_apart hc).2⟩) fun _ =>
    ⟨⟨n7, y0, yz, fun i hi => ?_⟩, ?_⟩
  · rw [y7, BitVec.add_zero]
    exact inside_offset List.mem_cons_self (by omega)
  · rw [show (wide_run frodo_vex_zero y).mem =
      store256 (y.regs 7#4 + 0#64) (zero_ext (y.zmm 0#5)) y.mem from rfl, y7, yz,
      BitVec.add_zero]
    by_cases h : i < 16 * t
    · exact (load_write_outside (n := 16) (k := 2) (K := 32) c.out y.mem (by omega) (by omega)
        (by omega)).trans (ym i h)
    · rw [show 2 * i = 32 * t + 2 * (i - 16 * t) by omega, ← Arm.add_ofNat_add_ofNat,
        read16_write256 (by omega)]
      simp [field, bits_at]
  · show some (decide (y.regs 7#4 + 32#64 = y.regs 0#4)) = _
    rw [n7, y0, Option.some.injEq, decide_eq_decide, BitVec.add_right_inj, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

private theorem shr_ofNat {x : Nat} (k : Nat) (h : 2 ^ k * x < 2 ^ 64) :
    BitVec.ofNat 64 (2 ^ k * x) >>> k = BitVec.ofNat 64 x := by
  have hx : x < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left x (Nat.two_pow_pos k)) h
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]

theorem sav_form {L log : Nat} (hL : L = 2 ∧ log = 5 ∨ L = 1 ∧ log = 4)
    {shape head step : List instruction} (hl : vex_lists L head step) (hc : c.ok) (m0 : Memory)
    (hshape : ∀ {steps}, steps * 2 ^ log = 2 * c.n → shaped c shape steps (16 * c.n) 64)
    {a b o1 o2 o3 o4 : Nat} :
    Nonempty (aes_form (sav_parts log shape head step a b o1 o2 o3 o4) c m0
      (fun m => aes_sa_product c.n (load_list c.rk 176 m0)
        (load_list c.s (16 * c.n) m0) (load_list c.out (16 * c.n) m))
      fun _ => True) := by
  have hs := hc.size
  have hk8 : ∀ k, k < 8 → k * c.n + c.n ≤ 8 * c.n := fun k hk =>
    Nat.succ_mul k c.n ▸ Nat.mul_le_mul_right c.n hk
  refine vex_form hL hl hc (fun u x => ∀ k j, k < 8 → j < c.n → w16 x (k * c.n + j) =
    bsum (4 * u) fun i => w16 (load_list c.s (16 * c.n) m0) (k * c.n + i) *
      aes_entry16 (load_list c.rk 176 m0) i j) (fun x h => ?_) hshape (fun v h7 h9 => ?_)
    fun u v hu ht ho hrows h8 h7 h6 h1 h14 => ?_
  · rw [show 4 * (c.n / 4) = c.n by omega] at h
    exact is_sa_of (ofInt_aes_entry _) h
  · refine reaches_imp (clear hc v h7 h9) fun w hw h =>
      ⟨fun k j hk hj => ?_, runs_keeps_gpr hw rfl, runs_keeps_gpr hw rfl⟩
    have := hk8 k hk
    exact (w16_load_list _ _ (by omega)).trans (h _ (by omega))
  · refine reaches_imp ?_ fun w hw h =>
      ⟨h, runs_keeps_gpr hw rfl, (runs_keeps_gpr hw rfl).trans h14⟩
    refine reaches_seq (M := fun y => y = wide_run frodo_vex_sa_call v)
      (reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ => rfl) ?_
    rintro _ - rfl
    refine reaches_imp (sa2_group (out := c.out) (s := c.s) (rows := c.scratch) (n := c.n)
      (len := 30976 + 16 * c.n) (ro := 6400) (st := 2688) (first := 4 * u) ?_ (by omega) _ h7 ?_
      (congrArg (· + 6400#64) h14) ?_ rfl) fun w _ h k j hk hj => ?_
    · exact ⟨by omega, ⟨by simp [aes_call.rr], List.mem_cons_self,
        fun _ _ h => inside_offset (by simp [aes_call.rr]) h⟩,
        ⟨List.mem_cons_self, (out_apart hc).2⟩, (hc.kept _ List.mem_cons_self).1,
        (out_apart hc).1⟩
    · show v.regs 6#4 + v.regs 8#4 >>> 3 = _
      rw [h6, h8, show 64 * u = 2 ^ 3 * (2 * (4 * u)) by omega, shr_ofNat 3 (by omega)]
    · show v.regs 1#4 >>> 1 = _
      rw [h1]
      exact shr_ofNat 1 (by omega)
    · have := hk8 k hk
      rw [w16_load_list _ _ (by omega), h.2 k j hk hj, bsum_block_succ', ← ho k j hk hj,
        w16_load_list _ _ (by omega), show (wide_run frodo_vex_sa_call v).mem = v.mem from rfl]
      refine congrArg _ (bsum_congr fun r hr => ?_)
      rw [Nat.add_assoc 6400, vex_rows_entry hrows hr (by omega), ← load_list_of_agrees_outside
        ht.outside c.s _ fun r hr => (hc.kept r hr).1, w16_load_list _ _ (by omega),
        Nat.add_assoc]

end FrodoAsm.X86
