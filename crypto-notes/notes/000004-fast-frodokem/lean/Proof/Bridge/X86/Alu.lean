import Proof.Bridge.X86.Base

/-! # Arithmetic and logic on two general operands -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core Isa.X86 Isa.X86.Dec FrodoAsm.X86 trace_event

/-- The value of an expression from the values of its operands. -/
macro "values" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [ev, E.add, E.sub, E.and, E.xor, E.or, E.not, E.op1, E.op2, E.c, E.reg, E.eval, Core.Src.eval,
    Op.eval, id, $ts,*])

/-- The zero flag after the four flags of a result `v` of `w` bits. -/
theorem zero_after (c o v : E) (w nx u t ld reg) :
    (setAll reg (assigned ((.cf, c) :: (.of, o) :: zs w v) [] nx u t ld) Loc.zf != 0) =
      decide (ev nx t.reg ld (v.trunc w) = 0#64) := ofBool_ne _

theorem four_flags (c o v : E) (w) :
    ∀ l ∈ ((Loc.cf, c) :: (Loc.of, o) :: zs w v).map (·.1) ++ [], 16 ≤ l ∧ l < 20 :=
  show ∀ l ∈ [Loc.cf, Loc.of, Loc.zf, Loc.sf], 16 ≤ l ∧ l < 20 by decide

/-- An instruction on a register `r` of 64 bits and a source, whose result is `G` of the two. -/
theorem sim_alu {j i m zs' o} {wr : Bool} {r : BitVec 4} {c v : Nat → E → E → E} (F : E → E → E) (G : W → W → W)
    (k : zero_flag) (cl : wide_class j = true) (h : alu2 m zs' (GenReg r G64) o = some i)
    (hm : ∀ x y, semS m [x, y] =
      binary x y wr fun w a b => (F a b, (.cf, c w a b) :: (.of, v w a b) :: zs w (F a b)))
    (hj : wide_op j = if wr then .gpr2 r G k r o else .compare G k r o)
    (hF : ∀ nx reg ld a b, ev nx reg ld (F a b) = G (ev nx reg ld a) (ev nx reg ld b))
    (hz : ∀ z x y, zf_holds (k.after z x y (G x y)) (decide (G x y = 0#64))) : Sim j i := by
  obtain ⟨-, h'⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨x, hx, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h'
  obtain ⟨b, S, rd⟩ := source_rmi hy
  cases hx
  have O : oneMem [.r r.toNat 64, y] = true := by cases y <;> rfl
  refine sim_general (if wr then some r else none) (v := F (.reg r.toNat) b) cl S
    ((hm _ y).trans ?_)
    (four_flags (c 64 (.reg r.toNat) b) (v 64 (.reg r.toNat) b) (F (.reg r.toNat) b) 64)
    fun s t u ld R hb => ?_
  · cases wr <;> simp [binary, gsize, gbits, width64, read64, rd, X86.assign, flagsOnly, O, loadOf, set64]
  have V : ev s.RIP t.reg ld (F (.reg r.toNat) b) =
      G (s.registers r) (gpr_source s.registers s.memory o) := by
    rw [hF, hb, R.gpr]; rfl
  refine ⟨_, by rw [wide_step, hj, V]; cases wr <;> rfl, fun reg _ => ?_⟩
  rw [zero_after, show (F _ b).trunc 64 = F (.reg r.toNat) b from rfl, V]
  exact hz _ _ _

theorem equal_sub (z) (x y : W) : zf_holds (zero_flag.equal.after z x y (x - y)) (decide (x - y = 0#64)) := by
  have : decide (x - y = 0#64) = decide (x = y) := by
    rw [decide_eq_decide, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  rw [this]; exact zf_some _

theorem sim_ADD {a b i} (h : tr (ADD a b) = some i) (c : wide_class (ADD a b) = true) : Sim (ADD a b) i := by
  obtain ⟨r, rfl⟩ := general_inv (Bool.and_eq_true_iff.1 c).1
  exact sim_alu (wr := true) .add (· + ·) .result c h (fun _ _ => rfl) rfl (fun _ _ _ _ _ => rfl)
    fun _ _ _ => zf_some _

theorem sim_AND {a b i} (h : tr (AND a b) = some i) (c : wide_class (AND a b) = true) : Sim (AND a b) i := by
  obtain ⟨r, rfl⟩ := general_inv (Bool.and_eq_true_iff.1 c).1
  exact sim_alu (wr := true) .and (· &&& ·) .result c h
    (fun _ _ => rfl) rfl (fun _ _ _ _ _ => rfl) fun _ _ _ => zf_some _

theorem sim_SUB {a b i} (h : tr (SUB a b) = some i) (c : wide_class (SUB a b) = true) : Sim (SUB a b) i := by
  rcases Bool.or_eq_true_iff.1 c with q | q <;> obtain ⟨q, e⟩ := Bool.and_eq_true_iff.1 q <;>
    obtain ⟨r, rfl⟩ := general_inv q
  · exact sim_alu (wr := true) .sub (· - ·) .equal c h (fun _ _ => rfl) rfl
      (fun _ _ _ _ _ => rfl) equal_sub
  cases b <;> first | cases e | skip
  cases h
  rename_i k
  let x := (E.reg r.toNat).trunc 32
  let y := E.c (W.ext (W.ext (k.signExtend 64) 0 32) 0 32)
  refine sim_general (some r) (v := (x.sub y).trunc 32) (g := low32) (o := Imm8 k) (e := y)
    (y := .imm (W.ext (k.signExtend 64) 0 32)) c
    ⟨fun _ _ => by rw [gpr_source, ← low32_twice, ← ext32, ← ext32]; rfl, .inl ⟨rfl, fun _ => rfl⟩⟩ ?_
    (four_flags (.op (.borrow 32) x y (.c 0)) (.op (.ovfSub 32) x y (.c 0)) (x.sub y) 32)
    fun s t u ld R h => ?_
  · show binary (.r r.toNat 32) (.imm _) true _ = _
    simp only [binary, width32, read32, Option.bind_eq_bind, Option.bind_some, X86.assign, set32]
    rfl
  have V : ev s.RIP t.reg ld ((x.sub y).trunc 32) = low32 (s.registers r - k.signExtend 64) := by
    rw [trunc32, ← low32_sub (s.registers r), R.gpr]
    exact congrArg low32 (congr (congrArg HSub.hSub (trunc32 (.reg r.toNat) s.RIP t.reg ld)) h)
  refine ⟨_, by rw [V]; rfl, fun reg _ => ?_⟩
  rw [zero_after, V]
  exact zf_some _

theorem sim_CMP {a b i} (h : tr (CMP a b) = some i) (c : wide_class (CMP a b) = true) : Sim (CMP a b) i := by
  obtain ⟨r, rfl⟩ := general_inv (Bool.and_eq_true_iff.1 c).1
  exact sim_alu (wr := false) .sub (· - ·) .equal c h (fun _ _ => rfl) rfl (fun _ _ _ _ _ => rfl)
    equal_sub

theorem sim_XOR {a b i} (h : tr (XOR a b) = some i) (c : wide_class (XOR a b) = true) : Sim (XOR a b) i := by
  rcases Bool.or_eq_true_iff.1 c with q | q <;> obtain ⟨q, e⟩ := Bool.and_eq_true_iff.1 q <;>
    obtain ⟨r, rfl⟩ := general_inv q
  · exact sim_alu (wr := true) .xor (· ^^^ ·) .lost c h
      (fun _ _ => rfl) rfl (fun _ _ _ _ _ => rfl) fun _ _ _ => zf_none _
  obtain rfl := eq_of_beq e
  cases h
  let x := (E.reg r.toNat).trunc 32
  refine sim_general (some r) (v := (x.xor x).trunc 32) c (source_reg r G32 32) ?_
    (four_flags (.c 0) (.c 0) (x.xor x) 32) fun s t u ld R _ => ⟨none, ?_, fun _ _ => zf_none _⟩
  · show binary (.r r.toNat 32) (.r r.toNat 32) true _ = _
    simp only [binary, width32, read32, Option.bind_eq_bind, Option.bind_some, X86.assign, set32]
    rfl
  · have : ev s.RIP t.reg ld ((x.xor x).trunc 32) = 0#64 := by
      rw [trunc32]; values [BitVec.xor_self]; rfl
    rw [this]; rfl

theorem sim_ANDN {a b c i} (h : tr (ANDN a b c) = some i) (k : wide_class (ANDN a b c) = true) :
    Sim (ANDN a b c) i := by
  dsimp only [tr] at h
  split at h
  case h_2 => cases h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨e, S, rd, -⟩ := source_rm hy
  rename_i d a
  refine sim_general (some d) (v := .and (E.reg a.toNat).not e) k S ?_
    (four_flags (.c 0) (.c 0) (.and (E.reg a.toNat).not e) 64)
    fun s t u ld R h => ⟨none, ?_, fun _ _ => zf_none _⟩
  · show ternary (.r d.toNat 64) (.r a.toNat 64) y
      (fun w a b => (E.and a.not b, logicFlags w (E.and a.not b))) = _
    simp only [ternary, read64, rd, Option.bind_eq_bind, Option.bind_some, X86.assign, set64]
    cases y <;> rfl
  · have : ev s.RIP t.reg ld (.and (E.reg a.toNat).not e) =
        ~~~s.registers a &&& gpr_source s.registers s.memory c := by
      values [h, BitVec.xor_allOnes, R.gpr]
    rw [this]; rfl

theorem sim_IMUL {a b i} (h : tr (IMUL a b) = some i) (c : wide_class (IMUL a b) = true) :
    Sim (IMUL a b) i := by
  dsimp only [tr] at h
  split at h
  case h_2 => cases h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨e, S, rd, w⟩ := source_rm hy
  rename_i r
  refine sim_general (some r) (v := .op2 .mul (.reg r.toNat) e)
    (fl := [(.cf, imulOverflow 64 (.reg r.toNat) e), (.of, imulOverflow 64 (.reg r.toNat) e)])
    (undef := [.zf, .sf]) c S ?_
    (show ∀ l ∈ [Loc.cf, Loc.of, Loc.zf, Loc.sf], 16 ≤ l ∧ l < 20 by decide)
    fun s t u ld R h => ⟨none, ?_, fun _ _ => zf_none _⟩
  · show (if y.width.isNone then none else imulTo (.r r.toNat 64) (.r r.toNat 64) y) = _
    simp only [w, imulTo, width64, read64, rd, Option.bind_eq_bind, Option.bind_some, X86.assign, set64]
    cases y <;> rfl
  · have : ev s.RIP t.reg ld (.op2 .mul (.reg r.toNat) e) =
        s.registers r * gpr_source s.registers s.memory b := by
      values [h, R.gpr]
    rw [this]; rfl

end FrodoAsm.Bridge.X86
