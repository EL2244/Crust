import Proof.X86.WideFiles
import Proof.X86.MemOperands
import Proof.Common.LoadStore

/-!
# The evaluation of a run in registers of 512 bits

`wide_eval is [h, …]` evaluates `wide_run is v` in a goal, where `is` names a list of instructions
and the state `v` is written out with its registers as `file16` and `file32`, which
`file16_eta` and `file32_eta` give. It leaves the state written out, with each value a term of
the values before.
-/

namespace FrodoAsm.X86

open trace_event

/-- The state after a list of operations. -/
def operations_run : List wide_operation → wide_state → wide_state
  | [], v => v
  | p :: ps, v => operations_run ps (p.step v)

/-- A run of instructions is the run of their operations. -/
theorem wide_run_eq (is : List instruction) (v : wide_state) :
    wide_run is v = operations_run (is.map wide_op) v := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih => exact ih (wide_step i v)

/-- The step of the first operation of a list, from a state that is written out. -/
theorem operations_run_cons (ps : List wide_operation) (r : BitVec 4 → BitVec 64)
    (z : BitVec 5 → BitVec 512) (zf : Option Bool) (m : Memory) (ev : List trace_event) :
    (∀ d g o, operations_run (.vec1 d g o :: ps) ⟨r, z, zf, m, ev⟩ =
      operations_run ps ⟨r, upd z d (g (wide_source r z m o)), zf, m, wide_loads r o ++ ev⟩) ∧
    (∀ d g a o, operations_run (.vec2 d g a o :: ps) ⟨r, z, zf, m, ev⟩ =
      operations_run ps ⟨r, upd z d (g (z a) (wide_source r z m o)), zf, m, wide_loads r o ++ ev⟩) ∧
    (∀ d g a o, operations_run (.vec3 d g a o :: ps) ⟨r, z, zf, m, ev⟩ =
      operations_run ps
        ⟨r, upd z d (g (z d) (z a) (wide_source r z m o)), zf, m, wide_loads r o ++ ev⟩) ∧
    (∀ w e g a, operations_run (.vstore w e g a :: ps) ⟨r, z, zf, m, ev⟩ =
      operations_run ps ⟨r, z, zf, wide_store w (mem_address r e) (g (z a)) m,
        Stores (mem_address r e) (mem_bits w / 8) :: ev⟩) ∧
    (∀ d a, operations_run (.fromvec d a :: ps) ⟨r, z, zf, m, ev⟩ =
      operations_run ps ⟨upd r d (zero_ext (zlane (z a) 0)), z, zf, m, ev⟩) ∧
    (∀ d g f o, operations_run (.gpr1 d g f o :: ps) ⟨r, z, zf, m, ev⟩ =
      operations_run ps ⟨upd r d (g (gpr_source r m o)), z,
        f.after zf 0#64 0#64 (g (gpr_source r m o)), m, wide_loads r o ++ ev⟩) ∧
    (∀ d g f a o, operations_run (.gpr2 d g f a o :: ps) ⟨r, z, zf, m, ev⟩ =
      operations_run ps ⟨upd r d (g (r a) (gpr_source r m o)), z,
        f.after zf (r a) (gpr_source r m o) (g (r a) (gpr_source r m o)), m,
        wide_loads r o ++ ev⟩) ∧
    (∀ g f a o, operations_run (.compare g f a o :: ps) ⟨r, z, zf, m, ev⟩ =
      operations_run ps ⟨r, z, f.after zf (r a) (gpr_source r m o) (g (r a) (gpr_source r m o)), m,
        wide_loads r o ++ ev⟩) ∧
    (∀ e a, operations_run (.gstore e a :: ps) ⟨r, z, zf, m, ev⟩ =
      operations_run ps ⟨r, z, zf, store64 (mem_address r e) (r a) m,
        Stores (mem_address r e) 8 :: ev⟩) ∧
    (∀ d e, operations_run (.lea d e :: ps) ⟨r, z, zf, m, ev⟩ =
      operations_run ps ⟨upd r d (mem_address r e), z, zf, m, ev⟩) ∧
    operations_run (.zeroupper :: ps) ⟨r, z, zf, m, ev⟩ =
      operations_run ps ⟨r, file32
        (wlow V128 (z 0#5)) (wlow V128 (z 1#5)) (wlow V128 (z 2#5))
        (wlow V128 (z 3#5)) (wlow V128 (z 4#5)) (wlow V128 (z 5#5))
        (wlow V128 (z 6#5)) (wlow V128 (z 7#5)) (wlow V128 (z 8#5))
        (wlow V128 (z 9#5)) (wlow V128 (z 10#5)) (wlow V128 (z 11#5))
        (wlow V128 (z 12#5)) (wlow V128 (z 13#5)) (wlow V128 (z 14#5))
        (wlow V128 (z 15#5)) (z 16#5) (z 17#5) (z 18#5) (z 19#5) (z 20#5) (z 21#5) (z 22#5)
        (z 23#5) (z 24#5) (z 25#5) (z 26#5) (z 27#5) (z 28#5) (z 29#5) (z 30#5)
        (z 31#5), zf, m, ev⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> try rfl
  exact congrArg (fun z' => operations_run ps ⟨r, z', zf, m, ev⟩) (file32_eta _)

theorem operations_run_nil (v : wide_state) : operations_run [] v = v := by rfl

/-- The vector source at each form of operand. -/
theorem wide_operands (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) :
    (∀ b s, wide_source r z m (VecReg b s) = z b) ∧
    (∀ e, wide_source r z m (InMem M512 e) = load512 (mem_address r e) m) ∧
    (∀ e, wide_source r z m (InMem M256 e) = zero_ext (load256 (mem_address r e) m)) ∧
    (∀ e, wide_source r z m (InMem M128 e) = zero_ext (load128 (mem_address r e) m)) ∧
    (∀ e, wide_source r z m (InMem M64 e) =
      replicate_to (load64 (mem_address r e) m)) ∧
    (∀ e, wide_source r z m (InMem M32 e) =
      replicate_to (load32 (mem_address r e) m)) ∧
    (∀ e, wide_source r z m (InMem M16 e) = replicate_to (load16 (mem_address r e) m)) ∧
    (∀ i s, wide_source r z m (GenReg i s) = zero_ext (r i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

/-- The general sources, the loads and the addresses at each form of operand. -/
theorem general_operands (r : BitVec 4 → BitVec 64) :
    (∀ m i s, gpr_source r m (GenReg i s) = r i) ∧
    (∀ m i, gpr_source r m (Imm8 i) = i.signExtend 64) ∧
    (∀ m i, gpr_source r m (Imm32 i) = i.signExtend 64) ∧
    (∀ m i, gpr_source r m (Imm64 i) = i) ∧
    (∀ m e, gpr_source r m (InMem M64 e) = load64 (mem_address r e) m) ∧
    (∀ w e ev, wide_loads r (InMem w e) ++ ev =
      Loads (mem_address r e) (mem_bits w / 8) :: ev) ∧
    (∀ g s ev, wide_loads r (GenReg g s) ++ ev = ev) ∧
    (∀ g s ev, wide_loads r (VecReg g s) ++ ev = ev) ∧
    (∀ i ev, wide_loads r (Imm8 i) ++ ev = ev) ∧ (∀ i ev, wide_loads r (Imm32 i) ++ ev = ev) ∧
    (∀ i ev, wide_loads r (Imm64 i) ++ ev = ev) ∧
    (∀ b d, mem_address r (Ea b none d) = r b + d) ∧
    (∀ b i k d, mem_address r (Ea b (some (i, k)) d) =
      r b + (BitVec.ofNat 64 (2 ^ k.toNat) * r i + d)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

/-- The exclusive or of a register with itself is zero. -/
theorem wmap2_pxor_self (sz : vec_width) (x : BitVec 512) : wmap2 sz pxor x x = 0#512 := by
  simp only [wmap2, pxor, BitVec.xor_self]
  cases sz <;> decide +kernel

/-- `wide_eval is [h, …]`: see the header of the file. The simplifier has `h, …` besides. -/
macro "wide_eval " is:ident " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [wide_run_eq, $is:ident, List.map_cons, List.map_nil]
  conv => pattern (occs := *) wide_op _ <;> whnf
  simp (maxSteps := 10000000) only [operations_run_cons, operations_run_nil, wide_operands,
    general_operands, wide_store, zero_flag.after, file16_read, file16_write, file32_read,
    file32_write, mem_bits, wlanes, wlow_512, wmap2_pxor_self, id, low32, BitVec.ofNat_eq_ofNat,
    BitVec.reduceToNat, BitVec.reduceSignExtend, BitVec.reduceSetWidth, BitVec.add_zero,
    BitVec.one_mul, Nat.reduceMod, Nat.reduceDiv, Nat.reducePow, $hs,*]))

end FrodoAsm.X86
