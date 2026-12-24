import OutsideTables.Statement.Signers

/-! # Control: `w*` before the coin -/
noncomputable section
namespace OutsideTables.Controls
open Common Common.KeyOnly Function Classical
open MoulinTables (Plus)

/-- Control on values: let `w*` be told after the shift `y⁺` of a position is known. For each value `v`, the value `w* = v - rd(A y⁺)` gives Pick the same 16 candidates and offsets
under all shifts, so the coin has no part in the challenge. With the rule kept `w*` stands in the input of `H₊`, so another `w*` reads another entry, and a new entry is uniform. -/
theorem ahead_needed {p : Profile} (A : Mat) (v : Moulin.Digits) :
    (∀ y y' : Plus, let w (y : Plus) := v - Moulin.phase (A.app (modq y.int))
      p.helpers.candidate A (w y) y = p.helpers.candidate A (w y') y' ∧ p.helpers.chosen A (w y) y = p.helpers.chosen A (w y') y') ∧
    (∀ (l l' : Listing p) (e : Seeds p) (i : ℕ), (l.at i).commit ≠ (l'.at i).commit → (e, l, i) ≠ (e, l', i)) ∧
    ∀ (key : Key) (V : Vault p) e l i, V.shifts (e, l, i) = none → Prod.fst <$> Vault.answer key (.plus e l i) V = unif Plus := by
  refine ⟨fun y y' => ⟨funext fun j => ?_, funext fun j => ?_⟩, fun l l' e i h g => h (by rw [(Prod.mk.inj (Prod.mk.inj g).2).1]), fun key V e l i h => ?_⟩
  · simp only [MoulinTables.Profile.candidate, sub_add_cancel]
  · simp only [MoulinTables.Profile.chosen, sub_add_cancel]
  · simp [Vault.answer, MoulinTables.lookUp, h]

end OutsideTables.Controls
