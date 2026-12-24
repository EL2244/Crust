import NistP.Small.Aeneas.Ways.Kits
import NistP.Small.Layouts.Data
import NistP.Small.Layouts.More.Data
/-! # The fields under the layouts of Curve::with (statements) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp

/-- The field of K without routines, with the dump D of layout y. -/
def Kit.laid {C} (K : Kit C) (cpu y : ℕ) (D : Dump) : Kit C := { K.by cpu D with layout := y }

def lies384 : field.Kind → List Dump
  | .Ifma384 => [Dumps.ifma384y1, Dumps.ifma384y2, Dumps.ifma384y3, Dumps.ifma384y4, Dumps.ifma384y5]
  | .Narrow384 => [Dumps.ifma128384y1, Dumps.ifma128384y2, Dumps.ifma128384y3, Dumps.ifma128384y4, Dumps.ifma128384y5]
  | .Avx2384 => [Dumps.avx2384y1, Dumps.avx2384y2, Dumps.avx2384y3, Dumps.avx2384y4, Dumps.avx2384y5]
  | .Mulx384 => [Dumps.mulx384y1, Dumps.mulx384y2, Dumps.mulx384y3, Dumps.mulx384y4, Dumps.mulx384y5]
  | .Sve384 => [Dumps.sve384y1, Dumps.sve384y2, Dumps.sve384y3, Dumps.sve384y4, Dumps.sve384y5]
  | .Words384 => [Dumps.words384y1, Dumps.words384y2, Dumps.words384y3, Dumps.words384y4, Dumps.words384y5]
  | .Neon384 => [Dumps.neon384y1, Dumps.neon384y2, Dumps.neon384y3, Dumps.neon384y4, Dumps.neon384y5]
  | _ => [Dumps.portable384y1, Dumps.portable384y2, Dumps.portable384y3, Dumps.portable384y4, Dumps.portable384y5]
def laid384 (cpu : system.Cpu) (y : ℕ) : Kit P384 := (at384 cpu).laid cpu.val y ((lies384 (kind384 cpu)).getD (y - 1) default)

def lies521 : field.Kind → List Dump
  | .Ifma521 => [Dumps.ifma521y1, Dumps.ifma521y2, Dumps.ifma521y3, Dumps.ifma521y4, Dumps.ifma521y5]
  | .Narrow521 => [Dumps.ifma128521y1, Dumps.ifma128521y2, Dumps.ifma128521y3, Dumps.ifma128521y4, Dumps.ifma128521y5]
  | .Avx2521 => [Dumps.avx2521y1, Dumps.avx2521y2, Dumps.avx2521y3, Dumps.avx2521y4, Dumps.avx2521y5]
  | .Mulx521 => [Dumps.mulx521y1, Dumps.mulx521y2, Dumps.mulx521y3, Dumps.mulx521y4, Dumps.mulx521y5]
  | .Sve521 => [Dumps.sve521y1, Dumps.sve521y2, Dumps.sve521y3, Dumps.sve521y4, Dumps.sve521y5]
  | .Neon521 => [Dumps.neon521y1, Dumps.neon521y2, Dumps.neon521y3, Dumps.neon521y4, Dumps.neon521y5]
  | _ => [Dumps.portable521y1, Dumps.portable521y2, Dumps.portable521y3, Dumps.portable521y4, Dumps.portable521y5]
def laid521 (cpu : system.Cpu) (y : ℕ) : Kit P521 := (at521 cpu).laid cpu.val y ((lies521 (kind521 cpu)).getD (y - 1) default)

end NistP.Small.Aeneas
