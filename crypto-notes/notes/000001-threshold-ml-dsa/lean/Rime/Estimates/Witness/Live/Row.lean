import Rime.Estimates.Model.Rows
import Rime.Estimates.Witness.Live.Samp
import Rime.Estimates.Witness.Live.Spec
namespace Rime.Estimates.Live
set_option maxRecDepth 100000
def row : Row := (rows.find? fun ρ => ρ.t = 5 ∧ ρ.n = 7).getD ⟨⟨0, 0, .uniform, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, none⟩
theorem row_mem : row ∈ rows := List.mem_of_find?_eq_some (p := fun ρ => ρ.t = 5 ∧ ρ.n = 7) rfl
theorem row_sizes : row.t = 5 ∧ row.n = 7 ∧ 5 ≤ row.K := by decide
theorem row_hinted : Hinted row := by decide +kernel
theorem row_pieces : Zeroes (48629, 256) (2033, 256) := by decide +kernel
theorem row_nonces : Zeroes (32 * row.V, 1) (row.V, 1) := by decide +kernel
end Rime.Estimates.Live
