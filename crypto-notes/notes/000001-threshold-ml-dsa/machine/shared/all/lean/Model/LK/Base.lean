import Model.ProgramEngine
import Model.Sign.Trit
/-! Squares and roots modulo P. -/
namespace LK
open Lean.Grind Fields

/-- y is a nonzero square, and ρ is its root below P/2. -/
def NzSquare (y : FP) : Prop := y ≠ 0 ∧ ∃ a, a * a = y
def IsRoot (y ρ : FP) : Prop := ρ * ρ = y ∧ 2 * ρ.val < 16291530649
open Classical in
noncomputable def lowRoot (y : FP) : FP := if h : ∃ ρ, IsRoot y ρ then choose h else 0

theorem root_exists_unique {y : FP} (h : NzSquare y) :
    (∃ ρ, IsRoot y ρ) ∧ ∀ ρ ρ', IsRoot y ρ → IsRoot y ρ' → ρ = ρ' := by
  obtain ⟨hy, a, ha⟩ := h
  have neg : ∀ x : FP, (-x).val = (16291530649 - x.val) % 16291530649 := fun x => by
    have e : (-x + x).val = 0 := by rw [show -x + x = 0 by grind, Zp.val_zero]
    rw [Zp.val_add] at e
    have h1 : x.val < 16291530649 := x.val_lt
    have h2 : (-x).val < 16291530649 := (-x).val_lt
    unfold P at e; omega
  constructor
  · by_cases c : 2 * a.val < 16291530649
    · exact ⟨a, ha, c⟩
    · refine ⟨-a, by grind, ?_⟩
      have : a.val < 16291530649 := a.val_lt
      rw [neg]; omega
  · intro ρ ρ' ⟨e1, l1⟩ ⟨e2, l2⟩
    rcases Sig.sq_eq_sq (e1.trans e2.symm) with e | e
    · exact e
    · exfalso
      have h0 : ρ'.val ≠ 0 := fun z => hy (by rw [← e2, show ρ' = 0 from Zp.ext (z.trans Zp.val_zero.symm)]; grind)
      have := congrArg Zp.val e
      rw [neg] at this
      omega
theorem lowRoot_spec {y : FP} (h : NzSquare y) : IsRoot y (lowRoot y) := by
  have e := (root_exists_unique h).1
  unfold lowRoot; rw [dif_pos e]; exact Classical.choose_spec e
/-- A source over the root of its square is a sign. -/
theorem sign_pm {a y : FP} (h : a * a = y) (hy : y ≠ 0) : a / lowRoot y = 1 ∨ a / lowRoot y = -1 := by
  have r := (lowRoot_spec ⟨hy, a, h⟩).1
  have r0 : lowRoot y ≠ 0 := fun e => hy (by rw [← r, e]; grind)
  rcases Sig.sq_eq_sq (h.trans r.symm) with e | e
  · left; rw [e]; grind
  · right; rw [e]; grind
end LK
/-- The root of order 648, the root below P/2 and the representative in [0, P). -/
noncomputable def MM.Pg.realC : MM.Pg.Consts Fields.FP := ⟨MM.omL, LK.lowRoot, Fields.Zp.val⟩
