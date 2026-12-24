import Rime.Proof.Costs.AskTop
import Rime.Proof.Costs.One
import Rime.Proof.Costs.Top
namespace Rime.Costs
theorem all : Claims ∧ Asked := ⟨claims, asks⟩
theorem all' : (Claims ∧ Asked) ∧ OneClaims := ⟨all, oneClaims⟩
end Rime.Costs
