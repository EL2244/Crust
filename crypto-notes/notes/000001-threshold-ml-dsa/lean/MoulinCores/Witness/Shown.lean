import MoulinCores.Witness.Reuse

/-! # Control: a block that was shown must not open -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Common.Negacyclic Finset Function
variable {p : Profile}

/-- Rounds an attempt, takes the block `y` as after a spoiled batch, and opens its slot. -/
def openShown (a : Name) (y : Block p) (J : Vec 6 ℕ) (v : p.Named) (c : Chal) : Caller p (Vec 6 Fq) := do
  put (.round a J 0 v)
  let ξ ← put (.spoilBlock y); let ψ ← put (.low a {y.2} c)
  pure (onSlots {y.2} (ξ.1 + 16 * p.moved J) - ψ)
/-- Control: beside the true vault with no rules, a block that is shown and then opened gives `16 c s₂` on its places. -/
theorem shown_then_opened (key : Key) (V : Vault p) (a : Name) (b : p.Slot) (J : Vec 6 ℕ) (v : p.Named) (c : Chal) :
    (lawWith (Vault.answer key) (openShown a ((V.tries a).plan.born b, b) J v c) V).map (·.1) = .pure (onSlots {b} (16 * scale c (modq key.2.2))) := by
  rw [openShown, run_sure rfl, run_sure rfl, run_sure rfl, lawWith_pure, PMF.pure_map]
  congr 1
  funext i
  by_cases h : p.slot i = b
  · simp [onSlots, h, Vault.low, Plan.block]
  · simp [onSlots, h]

end MoulinCores.Witness
