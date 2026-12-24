import NistP.Small.Aeneas.Api
import NistP.Small.Aeneas.Dumps
import NistP.Small.X86.Mulx521Base
import NistP.Small.X86.Avx2Base
import NistP.Small.X86.Ifma
import NistP.Small.Words.Signed
/-! # The fields (statements) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp field

/-- The words CPU, PACE (COLD, and PACED, WIDE and SPACED as the processor has them) and MODE (DIT, SB and PAIRS). -/
def forCpu (D : Dump) (cpu : ℕ) : Dump := { D with constants := ((D.constants.set 109 cpu).set 119 (4 + cpu / 64 % 4 + cpu / 512 % 2 * 8)).set 129 (cpu &&& 280) }

/-- The set of routines for the field and the word cpu (routines.rs; 0 for none). -/
def setOf (k : field.Kind) (cpu : ℕ) : ℕ :=
  if !cpu.testBit 16 then 0 else match k with
  | .Sve384 | .Sve521 => if cpu.testBit 18 then 2 else 1
  | .Neon384 | .Neon521 => if !cpu.testBit 8 then 0 else if cpu.testBit 18 then 7 else if cpu.testBit 7 then 3 else 14
  | .Words384 => if cpu.testBit 18 then 7 else if cpu.testBit 7 then 3 else 14
  | .Ifma384 | .Ifma521 => if cpu.testBit 5 then (if cpu.testBit 7 then 6 else 5) else if cpu.testBit 10 then 12 else if cpu.testBit 6 then 13 else if cpu.testBit 13 then 4 else 10
  | .Mulx384 | .Mulx521 => if cpu.testBit 9 then 0 else 8
  | .Avx2384 | .Avx2521 => if cpu.testBit 9 then 0 else if cpu.testBit 8 then 11 else 9
  | _ => 0

/-- The word CHOICE of set s. -/
def choiceOf (wide : Bool) (s : ℕ) : ℕ := (if wide then [0x0, 0x1000000005040a08, 0x1000000000040008, 0x40008, 0xa080c09, 0x0, 0x280000000009000a, 0x1000000000040008, 0xe000b00, 0xd000a00, 0x0, 0xd000a00, 0xa000c00, 0xa080c09, 0x0] else [0x0, 0x3900000000010007, 0x3900000003010907, 0x2010807, 0x0, 0xa00000000060008, 0x0, 0x0, 0xc0b0806, 0xf000000000000, 0x60008, 0xf00000c000800, 0x60008, 0x7060b08, 0x10007]).getD s 0

def kit384 (cpu : ℕ) : field.Kind → Kit P384
  | .Ifma384 => ⟨⟨.Ifma384, 1#usize, 16#usize, 8#usize, 24#u64, 384#usize, 7#usize, 15#usize, ⟨.ofNat _ (setOf .Ifma384 cpu)⟩⟩, forCpu (Lit.ifma384.chosen (choiceOf false (setOf .Ifma384 cpu))) cpu, X86.formatIfma384, false, 2 ^ 384, [109, 119, 129], 0⟩
  | .Narrow384 => ⟨⟨.Narrow384, 1#usize, 16#usize, 8#usize, 24#u64, 384#usize, 7#usize, 15#usize, ⟨.ofNat _ (setOf .Narrow384 cpu)⟩⟩, forCpu (Lit.ifma128384.chosen (choiceOf false (setOf .Narrow384 cpu))) cpu, X86.formatIfma384, false, 2 ^ 384, [109, 119, 129], 0⟩
  | .Avx2384 => ⟨⟨.Avx2384, 1#usize, 16#usize, 4#usize, 22#u64, 384#usize, 7#usize, 15#usize, ⟨.ofNat _ (setOf .Avx2384 cpu)⟩⟩, forCpu (Lit.avx2384.chosen (choiceOf false (setOf .Avx2384 cpu))) cpu, Avx2.format384, true, 2 ^ 384, [109, 119, 129], 0⟩
  | .Mulx384 => ⟨⟨.Mulx384, 6#usize, 12#usize, 4#usize, 22#u64, 384#usize, 7#usize, 15#usize, ⟨.ofNat _ (setOf .Mulx384 cpu)⟩⟩, forCpu (Lit.mulx384.chosen (choiceOf false (setOf .Mulx384 cpu))) cpu, formatMulx384, true, 2 ^ 384, [109, 119, 129], 0⟩
  | .Sve384 => ⟨⟨.Sve384, 8#usize, 16#usize, 8#usize, 30#u64, 384#usize, 7#usize, 15#usize, ⟨.ofNat _ (setOf .Sve384 cpu)⟩⟩, forCpu (Lit.sve384.chosen (choiceOf false (setOf .Sve384 cpu))) cpu, sve384, true, 2 ^ 384, [109, 119], 0⟩
  | .Words384 => ⟨⟨.Words384, 6#usize, 12#usize, 8#usize, 22#u64, 384#usize, 7#usize, 15#usize, ⟨.ofNat _ (setOf .Words384 cpu)⟩⟩, forCpu (Lit.words384.chosen (choiceOf false (setOf .Words384 cpu))) cpu, words384, true, 2 ^ 384, [109, 119], 0⟩
  | .Neon384 => ⟨⟨.Neon384, 8#usize, 16#usize, 8#usize, 30#u64, 384#usize, 7#usize, 15#usize, ⟨.ofNat _ (setOf .Neon384 cpu)⟩⟩, forCpu (Lit.neon384.chosen (choiceOf false (setOf .Neon384 cpu))) cpu, neon384, true, 2 ^ 384, [109, 119], 0⟩
  | _ => ⟨⟨.P384, 6#usize, 12#usize, 4#usize, 21#u64, 384#usize, 7#usize, 15#usize, ⟨.ofNat _ (setOf .P384 cpu)⟩⟩, forCpu (Lit.portable384.chosen (choiceOf false (setOf .P384 cpu))) cpu, format384, false, 2 ^ 384, [119], 0⟩

def kit521 (cpu : ℕ) : field.Kind → Kit P521
  | .Ifma521 => ⟨⟨.Ifma521, 1#usize, 22#usize, 8#usize, 24#u64, 521#usize, 9#usize, 20#usize, ⟨.ofNat _ (setOf .Ifma521 cpu)⟩⟩, forCpu (Lit.ifma521.chosen (choiceOf true (setOf .Ifma521 cpu))) cpu, X86.formatIfma521, false, 2 ^ 576, [109, 119, 129], 0⟩
  | .Narrow521 => ⟨⟨.Narrow521, 1#usize, 22#usize, 8#usize, 24#u64, 521#usize, 9#usize, 20#usize, ⟨.ofNat _ (setOf .Narrow521 cpu)⟩⟩, forCpu (Lit.ifma128521.chosen (choiceOf true (setOf .Narrow521 cpu))) cpu, X86.formatIfma521, false, 2 ^ 576, [109, 119, 129], 0⟩
  | .Avx2521 => ⟨⟨.Avx2521, 1#usize, 18#usize, 4#usize, 22#u64, 521#usize, 9#usize, 20#usize, ⟨.ofNat _ (setOf .Avx2521 cpu)⟩⟩, forCpu (Lit.avx2521.chosen (choiceOf true (setOf .Avx2521 cpu))) cpu, X86.formatAvx2521, true, 2 ^ 576, [109, 119, 129], 0⟩
  | .Mulx521 => ⟨⟨.Mulx521, 12#usize, 18#usize, 4#usize, 22#u64, 521#usize, 9#usize, 20#usize, ⟨.ofNat _ (setOf .Mulx521 cpu)⟩⟩, forCpu (Lit.mulx521.chosen (choiceOf true (setOf .Mulx521 cpu))) cpu, X86.formatMulx521, false, 2 ^ 576, [109, 119, 129], 0⟩
  | .Sve521 => ⟨⟨.Sve521, 9#usize, 18#usize, 8#usize, 29#u64, 521#usize, 9#usize, 20#usize, ⟨.ofNat _ (setOf .Sve521 cpu)⟩⟩, forCpu (Lit.sve521.chosen (choiceOf true (setOf .Sve521 cpu))) cpu, sve521, true, 2 ^ 576, [109, 119], 0⟩
  | .Neon521 => ⟨⟨.Neon521, 9#usize, 18#usize, 8#usize, 29#u64, 521#usize, 9#usize, 20#usize, ⟨.ofNat _ (setOf .Neon521 cpu)⟩⟩, forCpu (Lit.neon521.chosen (choiceOf true (setOf .Neon521 cpu))) cpu, neon521, true, 2 ^ 576, [109, 119], 0⟩
  | _ => ⟨⟨.P521, 9#usize, 18#usize, 4#usize, 21#u64, 521#usize, 9#usize, 20#usize, ⟨.ofNat _ (setOf .P521 cpu)⟩⟩, forCpu (Lit.portable521.chosen (choiceOf true (setOf .P521 cpu))) cpu, format521, false, 2 ^ 576, [119], 0⟩

/-- The field for the bits that the processor has and the build serves, and the preferences cpu. -/
def chosen (wide : Bool) (has cpu : ℕ) : field.Kind :=
  if has.testBit 0 then (if cpu.testBit 14 then (if wide then .Narrow521 else .Narrow384) else if wide then .Ifma521 else .Ifma384)
  else if has.testBit 1 then (if has.testBit 5 then (if wide then .Avx2521 else .Avx2384) else if wide then .Mulx521 else .Mulx384)
  else if has.testBit 2 then (if has.testBit 11 then (if wide then .Sve521 else .Sve384) else if wide then .Neon521 else if cpu.testBit 8 then .Words384 else .Neon384)
  else if wide then .P521 else .P384

def kind384 (cpu : system.Cpu) := chosen false (cpu.val &&& arch.offered.val) cpu.val
def kind521 (cpu : system.Cpu) := chosen true (cpu.val &&& arch.offered.val) cpu.val
def at384 (cpu : system.Cpu) : Kit P384 := kit384 cpu.val (kind384 cpu)
def at521 (cpu : system.Cpu) : Kit P521 := kit521 cpu.val (kind521 cpu)

/-- What is asked of the assembly, if the field has one. -/
def Served {C : Curve} (K : Kit C) : Prop := K.f.kind ≠ .P384 → K.f.kind ≠ .P521 → Obeys C K.D K.X (arch.assembly.machine K.f.kind) K.free ∧
  (K.D.has 6 → Runs C K.D K.X (arch.assembly.machine .Open384) K.free 18)

end NistP.Small.Aeneas
