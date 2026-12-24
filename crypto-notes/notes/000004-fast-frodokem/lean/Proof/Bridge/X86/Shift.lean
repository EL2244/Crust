import Proof.Bridge.X86.Alu

/-! # Shifts and rotations of general registers -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core Isa.X86 Isa.X86.Dec FrodoAsm.X86 trace_event

theorem upd_self {I V : Type} [DecidableEq I] (f : I → V) (i : I) : upd f i (f i) = f := by
  funext j; unfold upd; split <;> simp only [*]

/-- A shift by a constant, whose result is `G` of the register and the count. -/
theorem sim_shift64 {j i m a b} (k : Shift) (G : W → Nat → W) (cl : wide_class j = true)
    (h : shift64 m a b = some i) (hm : ∀ l, semS m l = shift k l)
    (hj : ∀ r c, a = GenReg r G64 → b = Imm8 c →
      wide_op j = .gpr1 r (G · (c.toNat % 64)) .lost (GenReg r G64))
    (zero : ∀ x, G x 0 = x)
    (run : ∀ n, n < 64 → ∀ a nx reg ld, ev nx reg ld (k.value 64 a n) = G (ev nx reg ld a) n) :
    Sim j i := by
  unfold shift64 at h
  split at h <;> cases h
  rename_i r c
  replace hj := hj r c rfl rfl
  have lt : c.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have cnt : (c.setWidth 64).toNat % 2 ^ countBits 64 = c.toNat % 64 := by simp [countBits]
  have hE : Instr.effect (sI m [.r r.toNat 64, .imm (c.setWidth 64)]) =
      shiftImm k (.r r.toNat 64) (c.setWidth 64) := hm _
  simp only [shiftImm, width64, read64, Option.bind_eq_bind, Option.bind_some, cnt] at hE
  generalize c.toNat % 64 = n at *
  by_cases n0 : n = 0
  · subst n0
    refine sim_general none (v := .c 0) (fl := []) (undef := []) cl (source_reg r G64 64) hE nofun
      fun s t u ld R _ => ⟨none, ?_, fun _ _ => zf_none _⟩
    rw [wide_step, hj]
    simp only [wide_operation.step, gpr_source, zero, upd_self]
    rfl
  have go fl undef (e : Instr.effect (sI m [.r r.toNat 64, .imm (c.setWidth 64)]) =
      X86.assign (.r r.toNat 64) true [] (k.value 64 (.reg r.toNat) n) fl undef)
      (hf : ∀ l ∈ fl.map (·.1) ++ undef, 16 ≤ l ∧ l < 20) :
      Sim j (sI m [.r r.toNat 64, .imm (c.setWidth 64)]) := by
    refine sim_general (some r) (v := k.value 64 (.reg r.toNat) n) cl (source_reg r G64 64)
      (by rw [e, X86.assign, set64]; rfl) hf fun s t u ld R h => ⟨none, ?_, fun _ _ => zf_none _⟩
    rw [wide_step, hj, run n lt, h]
    rfl
  simp only [beq_iff_eq, n0, Nat.not_le.2 lt, Bool.and_eq_true, Bool.or_eq_true, false_and, false_or,
    decide_eq_true_eq, ite_false] at hE
  split at hE <;> refine go _ _ hE ?_ <;> cases k <;>
    simp [zs, Loc.cf, Loc.of, Loc.zf, Loc.sf]

theorem count64 {n : Nat} (h : n < 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega

theorem sim_SHL {a b i} (h : tr (SHL a b) = some i) (c : wide_class (SHL a b) = true) : Sim (SHL a b) i :=
  sim_shift64 .shl (· <<< ·) c h (fun _ => rfl) (by rintro _ _ rfl rfl; rfl) BitVec.shiftLeft_zero
    fun n h a nx reg ld => by values [Shift.value, E.shl, E.nat, count64 h, h, ite_true]

theorem sim_SHR {a b i} (h : tr (SHR a b) = some i) (c : wide_class (SHR a b) = true) : Sim (SHR a b) i :=
  sim_shift64 .shr (· >>> ·) c h (fun _ => rfl) (by rintro _ _ rfl rfl; rfl) BitVec.ushiftRight_zero
    fun n h a nx reg ld => by values [Shift.value, E.shr, E.nat, count64 h, h, ite_true]

theorem sim_SAR {a b i} (h : tr (SAR a b) = some i) (c : wide_class (SAR a b) = true) : Sim (SAR a b) i :=
  sim_shift64 .sar BitVec.sshiftRight c h (fun _ => rfl) (by rintro _ _ rfl rfl; rfl)
    (fun _ => BitVec.sshiftRight_zero) fun n h a nx reg ld => by
      values [Shift.value, E.sext, E.nat, count64 h, Nat.lt_irrefl, ite_false,
        Nat.min_eq_left (Nat.le_of_lt_succ h)]

theorem ror_eval (e : E) (c : Nat) (nx reg ld) :
    ev nx reg ld (if c % 64 == 0 then e else Shift.ror.value 64 e (c % 64)) =
      (ev nx reg ld e).rotateRight (c % 64) := by
  have lt : c % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize c % 64 = n at lt
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt lt]
  by_cases h : n = 0
  · simp [h]
  · simp [ev, h, Shift.value, E.or, E.shr, E.shl, E.nat, E.op2, E.eval, Core.Src.eval, Op.eval, lt,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 64 - n < 2 ^ 64 by omega),
      show 64 - n < 64 by omega]

theorem sim_RORX {a b c i} (h : tr (RORX a b c) = some i) (k : wide_class (RORX a b c) = true) :
    Sim (RORX a b c) i := by
  dsimp only [tr] at h
  split at h
  case h_2 => cases h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨e, S, rd, -⟩ := source_rm hy
  rename_i r c
  have n : (c.setWidth 64).toNat % 64 = c.toNat % 64 := by simp
  refine sim_general (some r)
    (v := if c.toNat % 64 == 0 then e else Shift.ror.value 64 e (c.toNat % 64)) (fl := []) (undef := [])
    k S ?_ nofun fun s t u ld R h => ⟨some s.zf, ?_, fun _ q => ?_⟩
  · show ternary (.r r.toNat 64) y (.imm (c.setWidth 64)) (fun w a _ =>
      (if (c.setWidth 64).toNat % w == 0 then a else Shift.ror.value w a ((c.setWidth 64).toNat % w), [])) = _
    simp only [ternary, rd, n, Option.bind_eq_bind, Option.bind_some, Operand.read.eq_3, X86.assign, set64]
    cases y <;> rfl
  · rw [ror_eval, h]; rfl
  · exact R.kept q

end FrodoAsm.Bridge.X86
