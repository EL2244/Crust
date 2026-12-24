import Refine.Pingo.Witness.World
import Refine.Pingo.Statement.EngineOwn
/-! # The premises on the engine can be met -/
noncomputable section
namespace Refine.Pingo.Witness
open Aeneas Aeneas.Std Rust Classical pingo _root_.Pingo

/-- The premises of Engines, Owns, EngineApart and CodeOwns hold together, for a key of the code and the largest pool. -/
theorem rigged (hw : Words64) : ∃ (Γ : Family) (key : key.Key) (R : Rig Γ) (P : Layout Γ) (L : R.G.Lay), IsKey key R.K ∧ Γ.row.active ≤ Γ.row.T ∧
    R.On P L ∧ R.K.blocks * R.K.size = 2 ^ 16 := by
  obtain ⟨key, σ, hk, -⟩ := signer_key hw
  obtain ⟨τ⟩ := Eng.towers.1
  let K : Signer family := { signer σ with blocks := 256, size := 256 }
  have hK : IsKey key K := ⟨hk.row, hk.names, hk.set, hk.seeds, hk.pairs, hk.turns⟩
  obtain ⟨R, L, e, -, hl, -⟩ := Eng.towers.2 _ key K τ hK (by norm_num [K])
  have le := (by decide : ∀ r ∈ Coin.rows.take 10, r.active ≤ r.T) _ hk.row.1.2
  refine ⟨_, key, R, ⟨(.refl _ : Fin 5 ↪o Fin 5), ⟨256, by norm_num⟩, ⟨256, by norm_num⟩⟩, L, e ▸ hK, le, ⟨hk.row.1.2, ?_, ?_, ?_, hl, ?_⟩, ?_⟩ <;> rw [e]
  all_goals first | (show 256 * 256 = 2 ^ 16; norm_num) | (show (256 : ℕ) = 256; rfl) | (show 0 < 256 * 256; norm_num) | (ext x; rfl)

end Refine.Pingo.Witness
