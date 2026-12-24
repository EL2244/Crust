import Refine.MoulinHelped.Core.Statement.Readings.Fields
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open Moulin
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std
open Refine.Helped.Small (elem4 vals4)

theorem vals4_f4Of (x : Array U64 4#usize) (i : Fin 4) :
    vals4 (f4Of x) i = fpOf (x.val.get ⟨i.val, by simp [x.property]⟩) := by
  simp [f4Of]
theorem vals8_f8Of (x : Array U32 8#usize) (i : Fin 8) :
    Small.vals8 (f8Of x) i = fqOf (x.val.get ⟨i.val, by simp [x.property]⟩) := by
  simp [f8Of]

def cell4 (x : Array U64 4#usize) (i : Fin 4) : U64 := x.val.get ⟨i.val, by simp [x.property]⟩
def cell44 (m : Array (Array U64 4#usize) 4#usize) (c s : Fin 4) : U64 := cell4 (m.val.get ⟨c.val, by simp [m.property]⟩) s
def matrixOf (a : Fin 4 → Fp) (c s : Fin 4) : Fp := (if s ≤ c then 1 else 7) * a (c - s)
end Refine.Helped
