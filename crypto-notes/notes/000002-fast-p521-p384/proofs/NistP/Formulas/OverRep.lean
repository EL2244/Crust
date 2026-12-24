import NistP.Formulas.KRing
import NistP.Formulas.Over
import NistP.Formulas.Repr
import NistP.Formulas.Common.Repr

/-! # Between the coordinate systems of the catalogue and `Over` -/
namespace NistP

/-- Unfolds the named lines of a program and closes the goal by `kring`. -/
macro "unfold_ring " "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$hs,*] <;> kring)

variable {F : Type*} [Field F] {a b : F} {P : Pt a b} {X Y N Z L : F}

theorem Rep.aff.over (h : Rep.aff P X Y) : Over P 1 X (2 * Y) := by
  obtain ⟨x, y, h, rfl, rfl⟩ := h
  exact ⟨_, _, h, by ring, by ring⟩

theorem Rep.affN.over (h : Rep.affN P X N) : Over P 1 X N := by
  obtain ⟨x, y, h, rfl, rfl⟩ := h
  exact ⟨_, _, h, by ring, by ring⟩

theorem Rep.affHalf.over (h : Rep.affHalf P X Y) : Over P 1 (2 * X) (4 * Y) := by
  obtain ⟨x, y, h, rfl, rfl⟩ := h
  exact ⟨_, _, h, by ring, by ring⟩

theorem Rep.jac.over (h : Rep.jac P X Y Z) : Over P Z X (2 * Y) ∧ Z ≠ 0 := by
  obtain ⟨x, y, h, hZ, rfl, rfl⟩ := h
  exact ⟨⟨_, _, h, rfl, by ring⟩, hZ⟩

theorem Rep.jacN.over (h : Rep.jacN P X N Z) : Over P Z X N ∧ Z ≠ 0 := by
  obtain ⟨x, y, h, hZ, hX, hN⟩ := h
  exact ⟨⟨_, _, h, hX, hN⟩, hZ⟩

theorem Rep.jacL.over (h : Rep.jacL P X N Z L) :
    Over P Z X N ∧ Z ≠ 0 ∧ 2 * (3 * X ^ 2 + a * Z ^ 4) = 2 * L := by
  obtain ⟨x, y, h, hZ, hX, hN, hL⟩ := h
  exact ⟨⟨_, _, h, hX, hN⟩, hZ, by rw [hL]⟩

theorem Over.aff (h2 : (2 : F) ≠ 0) (h : Over P 1 X (2 * Y)) : Rep.aff P X Y := by
  obtain ⟨x, y, h, hX, hY⟩ := h
  exact ⟨x, y, h, by rw [hX]; ring, mul_left_cancel₀ h2 (by rw [hY]; ring)⟩

theorem Over.affN (h : Over P 1 X N) : Rep.affN P X N := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  exact ⟨x, y, h, by rw [hX]; ring, by rw [hN]; ring⟩

theorem Over.jac (h2 : (2 : F) ≠ 0) (h : Over P Z X (2 * Y)) (hZ : Z ≠ 0) : Rep.jac P X Y Z := by
  obtain ⟨x, y, h, hX, hY⟩ := h
  exact ⟨x, y, h, hZ, hX, mul_left_cancel₀ h2 (by rw [hY]; ring)⟩

theorem Over.jacN (h : Over P Z X N) (hZ : Z ≠ 0) : Rep.jacN P X N Z := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  exact ⟨x, y, h, hZ, hX, hN⟩

theorem Over.jacL (h2 : (2 : F) ≠ 0) (h : Over P Z X N) (hZ : Z ≠ 0)
    (hL : 2 * (3 * X ^ 2 + a * Z ^ 4) = 2 * L) : Rep.jacL P X N Z L := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  exact ⟨x, y, h, hZ, hX, hN, (mul_left_cancel₀ h2 hL).symm⟩

end NistP
