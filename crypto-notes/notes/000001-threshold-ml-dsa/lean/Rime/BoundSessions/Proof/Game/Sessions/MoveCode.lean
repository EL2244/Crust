import Rime.BoundSessions.Proof.Game.Sessions.Spec
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n) (w : Encoding.Wire (setting ρ W))

theorem wired_mv (hw : Wired w) : Wired (wire h w) := ⟨⟨hw.1.vk, hw.1.ek, hw.1.ct, hw.1.vkLen, hw.1.ekLen⟩, hw.2.1, hw.2.2⟩
end Rime.BoundSessions.Model.Moves
