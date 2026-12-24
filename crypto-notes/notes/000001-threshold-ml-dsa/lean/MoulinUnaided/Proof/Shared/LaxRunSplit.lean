import MoulinUnaided.Proof.Shared.LaxPlan
import MoulinUnaided.Proof.Shared.LaxRedrawGate
import MoulinUnaided.Proof.Shared.LaxRunSplitCore
import MoulinUnaided.Proof.Shared.RunSplit
namespace MoulinUnaided.Engine.Shared.Lax
theorem splits : Splits := by
  rintro G F α ν H ρ 𝒜 U event ⟨-, hG, hρ, clean, takes, hU, he, hc⟩ i
  have C : Redraw.Lax.Ctx ρ H U clean takes := ⟨hG, hρ, hU, hc⟩
  exact splits_core ν 𝒜 event i fun _ _ A u =>
    unpassed_le C (fun _ _ _ v h hg => Redraw.Lax.tame_boxed C h hg v) he A (.empty hρ) u
end MoulinUnaided.Engine.Shared.Lax
