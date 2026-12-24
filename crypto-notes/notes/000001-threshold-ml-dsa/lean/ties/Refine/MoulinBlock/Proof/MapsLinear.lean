import Refine.MoulinBlock.Statement.Maps
/-! # The two maps commute with linear maps on the values -/
noncomputable section
namespace Refine.MoulinBlock
open _root_.Moulin Finset _root_.Block.Joined
open MoulinTracked.Lines (p18)
variable {S S' : Type} [AddCommGroup S] [Module Fp S] [AddCommGroup S'] [Module Fp S'] (f : S →ₗ[Fp] S')

theorem short_map (A : p18.Public) (pt : p18.Point → S) (own : Fin 2 × p18.Line → S) (l : p18.Line) :
    f (Box.short A pt own l) = Box.short A (f ∘ pt) (f ∘ own) l := by
  simp only [Box.short, Box.read, map_smul, map_add, map_sum, Function.comp]
theorem long_map (A : p18.Public) (pt : p18.Point → S) (own : Fin 2 × p18.Line → S) (l : p18.Line) :
    f (Box.long A pt own l) = Box.long A (f ∘ pt) (f ∘ own) l := by
  simp only [Box.long, Box.read, map_smul, map_add, map_sum, Function.comp]
theorem sums_left (A : p18.Public) (e : Fin 4953953 → S) (l : Fin 670400) :
    sums A e (Fin.castAdd 670400 l) = Box.short A (onPoint e) (onOwn e) l := Fin.append_left ..
theorem sums_right (A : p18.Public) (e : Fin 4953953 → S) (l : Fin 670400) :
    sums A e (Fin.natAdd 670400 l) = Box.long A (onPoint e) (onOwn e) l := Fin.append_right ..
theorem sums_map (A : p18.Public) (e : Fin 4953953 → S) (i : Fin (670400 + 670400)) : f (sums A e i) = sums A (f ∘ e) i := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [sums_left, sums_left, short_map]; rfl
  · rw [sums_right, sums_right, long_map]; rfl
theorem mixed_map (e : p18.Line → S) (v : Coord) : f (Box.mixed e v) = Box.mixed (f ∘ e) v := by
  simp only [Box.mixed, map_sum, map_smul, Function.comp]
end Refine.MoulinBlock
