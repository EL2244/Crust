import Block.Joined.Statement.OnEngine
/-! # What an account names for the black box in key generation and resharing -/
noncomputable section
namespace Block.Joined.Join
open MoulinBlock.Engine
open MoulinUnaided.Box (Script Named)
open MoulinUnaided.Join (eng upPlaces upMv upCoin)
variable {G : MoulinUnaided.Box.Setup}

/-- The receiving committee `ρ`, the script `x`, the wide masks with their coefficients, the toss, the errors on dealt values and the
announced sums. -/
def named (a : Account (eng G)) (u : Secrets) (ρ : ℕ) (rid : Common.Dig) (x : Script G) : Named G :=
  ⟨ρ, x, ⟨fun j => upMv (a.loose u (some j)).2.2, fun j e => upMv ((a.loose u (some j)).2.1 e)⟩, upCoin a.last.g,
    fun j => upPlaces (a.off j).1, fun j => upMv (a.off j).2, a.last.y, rid⟩
end Block.Joined.Join
