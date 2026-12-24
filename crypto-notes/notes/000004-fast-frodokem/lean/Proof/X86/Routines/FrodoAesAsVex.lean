import Proof.X86.Routines.FrodoAesVex
import Proof.X86.Routines.FrodoRowsAsAvx2

/-!
# What `frodo_aes_as_vaes` and `frodo_aes_as_aesni` share

Each pass stores four rows of the matrix and writes their four rows of the product.
-/

namespace FrodoAsm.X86

open Frodo

theorem as_vex_form {L log : Nat} (hL : L = 2 ∧ log = 5 ∨ L = 1 ∧ log = 4)
    {shape head step : List instruction} (hl : vex_lists L head step) {o1 o2 o3 o4 : Nat}
    {c : aes_call} (hc : c.ok) (m0 : Memory)
    (hshape : ∀ {steps}, steps * 2 ^ log = 2 * c.n → shaped c shape steps (16 * c.n) 64) :
    Nonempty (aes_form ⟨log, 64, shape, head, step, frodo_leave_vex, .run frodo_vex_init,
      .seq (.run frodo_vex_as_call) (as2_prog o1 o2 o3 o4), 0⟩ c m0
      (fun m => aes_as_product c.n (load_list c.rk 176 m0) (load_list c.s (16 * c.n) m0)
        (load_list c.out (16 * c.n) m)) fun _ => True) := by
  have hs := hc.size
  have hn : valid_n c.n := by unfold valid_n; omega
  refine vex_form hL hl hc (fun u x => ∀ r k, r < 4 * u → k < 8 → w16 x (8 * r + k) =
      bsum c.n fun j => aes_entry16 (load_list c.rk 176 m0) r j *
        w16 (load_list c.s (16 * c.n) m0) (k * c.n + j))
    (fun x h => is_as_of (ofInt_aes_entry _) fun r k hr hk => by
      rw [Nat.zero_add]
      exact h r k (by omega) hk) hshape
    (fun v _ _ => reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
      ⟨fun r _ hr => absurd hr (Nat.not_lt_zero r), rfl, rfl⟩) ?_
  intro u v hu hT hO hR h8 h7 h6 h1 h14
  have hpart := fun {r} (h : no_overlap r (c.out, 16 * c.n)) =>
    no_overlap_part_right h (64 * u) (16 * 4) (by omega)
  refine reaches_imp (M := fun w => ∀ r k, r < 4 * (u + 1) → k < 8 → _) ?_ fun w hw h =>
    ⟨h, runs_keeps_gpr hw rfl, (runs_keeps_gpr hw rfl).trans h14⟩
  refine reaches_pure rfl (reaches_imp (reaches_within (fun _ hin =>
    Arm.trace_within_within hin
      (Arm.regions_within_cons 0 (.head _) (BitVec.add_zero _).symm (by omega)
        (Arm.regions_within_cons 6400 (.tail _ (.tail _ (.tail _ (.head _)))) rfl (by omega)
          (Arm.regions_within_nil _)))
      (Arm.regions_within_cons (64 * u) (.head _) rfl (by omega) (Arm.regions_within_nil _)))
    (as2_run (out := c.out + BitVec.ofNat 64 (64 * u)) (s := c.s)
      (rows := c.scratch + BitVec.ofNat 64 6400) (stride := 2688) (count := 4) hn (by omega)
      (by omega) (hpart (aes_own_apart hc _ (.head _))) (hpart (hc.kept _ (.head _)).1)
      (hpart (no_overlap_offset (aes_scratch_apart hc _ (by simp)) _ _ (by omega)))
      (congr (congrArg (fun x y : BitVec 64 => x + y) h7) h8) h6
      (congrArg (· + 6400#64) h14) ?_ rfl rfl)) ?_)
  · show v.regs 1#4 >>> 1 = _
    apply BitVec.eq_of_toNat_eq
    simp only [h1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rintro w - ⟨hw, hag⟩ r k hr hk
  dsimp only at hw hag
  rw [w16_load_list _ _ (by omega)]
  by_cases hlt : r < 4 * u
  · rw [← hO r k hlt hk, w16_load_list _ _ (by omega)]
    exact congrArg (BitVec.ofNat 16) (load_nat_of_agrees_outside hag _ 2
      (List.forall_mem_singleton.2 (no_overlap_of_offsets_le (by omega) (by omega))))
  · have e := hw (r - 4 * u) k (by omega) hk
    rw [Arm.add_ofNat_add_ofNat,
      show 64 * u + 2 * (8 * (r - 4 * u) + k) = 2 * (8 * r + k) by omega] at e
    refine e.trans (bsum_congr fun j hj => ?_)
    have hkn : k * c.n + c.n ≤ 8 * c.n := Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ hk
    rw [Arm.add_ofNat_add_ofNat, vex_rows_entry hR (by omega) (by omega),
      Nat.add_sub_cancel' (by omega), ← w16_load_list (len := 16 * c.n) _ _ (by omega),
      load_list_of_agrees_outside hT.outside _ _ fun r hr => (hc.kept r hr).1]

end FrodoAsm.X86
