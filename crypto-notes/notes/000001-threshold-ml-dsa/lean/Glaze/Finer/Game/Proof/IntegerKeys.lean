import Glaze.Finer.Game.Statement.IntegerKeys
import Glaze.Finer.Game.Proof.Integer
import Glaze.Finer.Game.Generated.Main
-- A copy of `Glaze.Game.Proof.IntegerKeys` for cells of 11 bits and more signers.
/-! # The bounds with key generation at an integer secret -/
noncomputable section
namespace Glaze.Game.Integer
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Generated

theorem keysEnd : KeysEndAtIntegers := fun Γ C n U j A row lt =>
  mul_le_mul_of_nonneg_left (link _ row lt _ _ (Ending.ideal_le (T := Γ.test U n.Z) (fun o a key => .of_eq (Ending.forger'_eq n U j C A o a key))
    (onGrid (Γ.ρ.grid.1, Γ.ρ.grid.2)) fun x => toOpen U x.1)) (by positivity)
theorem step {Γ : Setting} {C} {n : Numbers} {Qr U j} {A : Shifter (scheme₃ Γ) _} (row : Γ.ρ ∈ rows) (lt : Γ.ρ.T < Γ.ρ.N) (h : n.R = 1) (x : ℝ) (R : ℕ) :
    x + (1 + 2⁻¹ ^ 53) * R * n.inPrint Qr (lattices U (solver' C n Qr U j A)) ≤
      x + (1 + 2⁻¹ ^ 53) * R * n.inPrint Qr (latticesInteger U (solver' C n Qr U j A)) :=
  add_le_add_right (mul_le_mul_of_nonneg_left (inPrint_mono n (h ▸ zero_le_one) Qr (keysEnd Γ C _ U j _ row lt)) (by positivity)) _
theorem unforged : UnforgedInteger := fun Γ test C n Qr R _ R₀ U j A ready sub cnt =>
  (Generated.Main.unforged Γ test C n Qr R R₀ U j A ready sub cnt).1.trans (step ready.row.1 ready.row.2 ready.caps.2.2 ..)
theorem closedKeys : ClosedKeysInteger := fun ρ row lt L Qa Qs q qM a s cap C Qr R _ R₀ U j A sub cnt =>
  (Generated.Main.closedKeys ρ row lt L Qa Qs q qM a s cap C Qr R R₀ U j A sub cnt).1.trans (step (Γ := ρ.written L) row lt rfl ..)
theorem closedEngine : ClosedEngineInteger := fun ρ row lt L Qa Qs k qM a s t π _ C cap Qr R₀ _ Φ r U j A m q sub hA cnt =>
  (Generated.Main.closedEngine ρ row lt L Qa Qs k qM a s t π C cap Qr R₀ Φ r U j A m q sub hA cnt).1.trans
    (Engined.totalW_mono (step (Γ := ρ.written L) row lt rfl ..))

end Glaze.Game.Integer
