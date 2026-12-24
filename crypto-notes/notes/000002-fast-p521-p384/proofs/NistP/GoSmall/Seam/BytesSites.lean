import NistP.GoSmall.Seam.Bytes
/-! # The wrappers in the packages -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym

def twoSite (n : ℕ) : Site := ⟨[arr 9 64, arr n 8], [.param 0 (arr 9 64), .param 1 (cut 8)], none, false, false⟩
theorem sited_set (arm c) : ∀ n ∈ [33, 48, 66], Sited c (pkg arm) s!"setBytes{n}" "words.setBytes" (twoSite n) := fun n hn =>
  have : row (pkg arm) "setBytes33" ([33, 48, 66].map fun n => sited "" (pkg arm) s!"setBytes{n}" "words.setBytes" (twoSite n)) := by cases arm <;> decide +kernel
  row_spec this _ (List.mem_map_of_mem hn)
theorem sited_fill (arm c) : ∀ n ∈ [48, 66], Sited c (pkg arm) s!"fillBytes{n}" "words.fillBytes" (twoSite n) := fun n hn =>
  have : row (pkg arm) "fillBytes48" ([48, 66].map fun n => sited "" (pkg arm) s!"fillBytes{n}" "words.fillBytes" (twoSite n)) := by cases arm <;> decide +kernel
  row_spec this _ (List.mem_map_of_mem hn)

def leftSite (c : String) (n : ℕ) : Site := ⟨[arr 9 64, arr n 8], [.glob ("curve" ++ c) false, .param 0 (arr 9 64), .param 1 (cut 8)], none, false, false⟩
theorem sited_left (arm) : ∀ c ∈ [("384", 384), ("521", 521)], shows (pkg arm) ("curve" ++ c.1) false = some [] ∧ ∀ n < 128, Sited c.1 (pkg arm) s!"leftmost{c.2}_{n + 1}" "curve.leftmost" (leftSite c.1 (n + 1)) := fun c hc =>
  have : [("384", 384), ("521", 521)].all fun c => shows (pkg arm) ("curve" ++ c.1) false == some [] &&
      row (pkg arm) s!"leftmost{c.2}_1" ((List.range 128).map fun n => sited c.1 (pkg arm) s!"leftmost{c.2}_{n + 1}" "curve.leftmost" (leftSite c.1 (n + 1))) := by cases arm <;> decide +kernel
  have := Bool.and_eq_true_iff.1 (List.all_eq_true.1 this c hc)
  ⟨beq_iff_eq.1 this.1, fun n hn => row_spec this.2 _ (List.mem_map_of_mem (List.mem_range.2 hn))⟩

def touchSite (e k n : ℕ) : Site := ⟨[arr (e * n) 64, arr k 16], [.param 0 (cut 64), .param 1 (cut 16), .num e], none, true, false⟩
theorem sited_touch (arm c) : ∀ x ∈ Planes.touches, (0 < x.1 * x.2.2 ∧ 0 < x.2.1) ∧ Sited c (pkg arm) s!"touch_{x.1}_{x.2.1}_{x.2.2}" "touch" (touchSite x.1 x.2.1 x.2.2) := fun n hn =>
  have : row (pkg arm) "touch_12_5_256" (Planes.touches.map fun x => sited "" (pkg arm) s!"touch_{x.1}_{x.2.1}_{x.2.2}" "touch" (touchSite x.1 x.2.1 x.2.2)) := by cases arm <;> decide +kernel
  ⟨by revert n; decide, row_spec this _ (List.mem_map_of_mem hn)⟩

def digitSite (g : String) (c m z : ℕ) : Site := ⟨[arr c 16, arr 9 64], [.glob g false, .param 0 (cut 16), .param 1 (arr 9 64), .num m, .num z], none, false, false⟩
theorem sited_digits (arm c) : ∀ x ∈ Bits.shapes, shows (pkg arm) x.1 false = some [(x.2.columns : ℤ), x.2.teeth, x.2.count] ∧
    ∀ m < x.2.count, Sited c (pkg arm) s!"digits_{x.1}_{m}" "shape.digits" (digitSite x.1 x.2.columns m (Bits.secret x.1).toNat) := fun x hx =>
  have : Bits.shapes.all fun x => shows (pkg arm) x.1 false == some [(x.2.columns : ℤ), x.2.teeth, x.2.count] &&
      row (pkg arm) s!"digits_{x.1}_0" ((List.range x.2.count).map fun m => sited "" (pkg arm) s!"digits_{x.1}_{m}" "shape.digits" (digitSite x.1 x.2.columns m (Bits.secret x.1).toNat)) := by cases arm <;> decide +kernel
  have := Bool.and_eq_true_iff.1 (List.all_eq_true.1 this x hx)
  ⟨beq_iff_eq.1 this.1, fun n hn => row_spec this.2 _ (List.mem_map_of_mem (List.mem_range.2 hn))⟩

end NistP.GoSmall.Seam
