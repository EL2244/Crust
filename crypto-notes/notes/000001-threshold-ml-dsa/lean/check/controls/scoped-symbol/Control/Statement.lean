import Control.Proof.Help
namespace Control
/-- A false claim. -/
def Claim : Prop := π = 3 ∧ Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop (𝓝 0)
end Control
