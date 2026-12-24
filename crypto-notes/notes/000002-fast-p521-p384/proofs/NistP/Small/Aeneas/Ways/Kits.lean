import NistP.Small.Aeneas.Fields
import NistP.Small.Methods.Data
/-! # The fields under the methods of Curve::with (statements) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp

/-- The field of K without routines, with the dump D. -/
def Kit.by {C} (K : Kit C) (cpu : ℕ) (D : Dump) : Kit C := { K with f := { K.f with set := 0#usize }, D := forCpu (D.chosen 0) cpu }

def ways384 : field.Kind → List Dump
  | .Ifma384 => [Dumps.ifma384x1, Dumps.ifma384x2, Dumps.ifma384x3, Dumps.ifma384x4, Dumps.ifma384x5, Dumps.ifma384x6, Dumps.ifma384x7, Dumps.ifma384x8, Dumps.ifma384x9, Dumps.ifma384x10]
  | .Narrow384 => [Dumps.ifma128384x1, Dumps.ifma128384x2, Dumps.ifma128384x3, Dumps.ifma128384x4, Dumps.ifma128384x5, Dumps.ifma128384x6, Dumps.ifma128384x7, Dumps.ifma128384x8, Dumps.ifma128384x9, Dumps.ifma128384x10]
  | .Avx2384 => [Dumps.avx2384x1, Dumps.avx2384x2, Dumps.avx2384x3, Dumps.avx2384x4, Dumps.avx2384x5, Dumps.avx2384x6, Dumps.avx2384x7, Dumps.avx2384x8, Dumps.avx2384x9, Dumps.avx2384x10]
  | .Mulx384 => [Dumps.mulx384x1, Dumps.mulx384x2, Dumps.mulx384x3, Dumps.mulx384x4, Dumps.mulx384x5, Dumps.mulx384x6, Dumps.mulx384x7, Dumps.mulx384x8, Dumps.mulx384x9, Dumps.mulx384x10]
  | .Sve384 => [Dumps.sve384x1, Dumps.sve384x2, Dumps.sve384x3, Dumps.sve384x4, Dumps.sve384x5, Dumps.sve384x6, Dumps.sve384x7, Dumps.sve384x8, Dumps.sve384x9, Dumps.sve384x10]
  | .Words384 => [Dumps.words384x1, Dumps.words384x2, Dumps.words384x3, Dumps.words384x4, Dumps.words384x5, Dumps.words384x6, Dumps.words384x7, Dumps.words384x8, Dumps.words384x9, Dumps.words384x10]
  | .Neon384 => [Dumps.neon384x1, Dumps.neon384x2, Dumps.neon384x3, Dumps.neon384x4, Dumps.neon384x5, Dumps.neon384x6, Dumps.neon384x7, Dumps.neon384x8, Dumps.neon384x9, Dumps.neon384x10]
  | _ => [Dumps.portable384x1, Dumps.portable384x2, Dumps.portable384x3, Dumps.portable384x4, Dumps.portable384x5, Dumps.portable384x6, Dumps.portable384x7, Dumps.portable384x8, Dumps.portable384x9, Dumps.portable384x10]
def with384 (cpu : system.Cpu) (m : ℕ) : Kit P384 := (at384 cpu).by cpu.val ((ways384 (kind384 cpu)).getD (m - 1) default)

def ways521 : field.Kind → List Dump
  | .Ifma521 => [Dumps.ifma521x1, Dumps.ifma521x2, Dumps.ifma521x3, Dumps.ifma521x4, Dumps.ifma521x5, Dumps.ifma521x6, Dumps.ifma521x7, Dumps.ifma521x8, Dumps.ifma521x9, Dumps.ifma521x10]
  | .Narrow521 => [Dumps.ifma128521x1, Dumps.ifma128521x2, Dumps.ifma128521x3, Dumps.ifma128521x4, Dumps.ifma128521x5, Dumps.ifma128521x6, Dumps.ifma128521x7, Dumps.ifma128521x8, Dumps.ifma128521x9, Dumps.ifma128521x10]
  | .Avx2521 => [Dumps.avx2521x1, Dumps.avx2521x2, Dumps.avx2521x3, Dumps.avx2521x4, Dumps.avx2521x5, Dumps.avx2521x6, Dumps.avx2521x7, Dumps.avx2521x8, Dumps.avx2521x9, Dumps.avx2521x10]
  | .Mulx521 => [Dumps.mulx521x1, Dumps.mulx521x2, Dumps.mulx521x3, Dumps.mulx521x4, Dumps.mulx521x5, Dumps.mulx521x6, Dumps.mulx521x7, Dumps.mulx521x8, Dumps.mulx521x9, Dumps.mulx521x10]
  | .Sve521 => [Dumps.sve521x1, Dumps.sve521x2, Dumps.sve521x3, Dumps.sve521x4, Dumps.sve521x5, Dumps.sve521x6, Dumps.sve521x7, Dumps.sve521x8, Dumps.sve521x9, Dumps.sve521x10]
  | .Neon521 => [Dumps.neon521x1, Dumps.neon521x2, Dumps.neon521x3, Dumps.neon521x4, Dumps.neon521x5, Dumps.neon521x6, Dumps.neon521x7, Dumps.neon521x8, Dumps.neon521x9, Dumps.neon521x10]
  | _ => [Dumps.portable521x1, Dumps.portable521x2, Dumps.portable521x3, Dumps.portable521x4, Dumps.portable521x5, Dumps.portable521x6, Dumps.portable521x7, Dumps.portable521x8, Dumps.portable521x9, Dumps.portable521x10]
def with521 (cpu : system.Cpu) (m : ℕ) : Kit P521 := (at521 cpu).by cpu.val ((ways521 (kind521 cpu)).getD (m - 1) default)

end NistP.Small.Aeneas
