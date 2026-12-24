import MoulinHelped.Witness.Runs.ReqTop
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem key_values' : ∃ g T δ r N κ wd M key, KeyEarly T δ r N κ ∧ KeyLate g T δ r N κ wd M key := by
  obtain ⟨T, δ, N, κ, key, -, hE, hl⟩ := key_values_at Chain.table fun _ _ _ _ => rfl
  exact ⟨Chain.table, T, δ, keyR, N, fun _ => κ, fun _ => 0, 9, key, hE, hl⟩

end MoulinHelped.Witness
