import Rime.BoundSessions.Proof.End.Byte
import Rime.BoundSessions.Proof.Row
import Rime.BoundSessions.Proof.Sessions.ForgeRow
import Rime.BoundSessions.Statement.EndRows
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (width)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Choice Four four_of row_sizes two_le_width)
export Common.Hop (ShapedAbove)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Wide
export Rime.Wide (of)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.End
open Rime.BoundSessions.Bound
variable {ρ : Rime.Row} {W : World ρ.n} {I Q α T I' Q' α' U : Type} {R : Q → Type}
  {C' : PieceSet (Masked.setting ρ W)} {x : Choice}
  {D : Layer I R α (Dealt.Input (Masked.setting ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output} {o : Q → Bool} {d₁ : D.σ → T}
  {f₁ : T → Prop} {w₁ n : ℕ} (led : Led) (hK : 1 ≤ ρ.K)
  (hD : ShapedAbove D o Dealt.Call.isOra d₁ f₁ (max · (width (Masked.setting ρ W))) w₁ 1 (width (Masked.setting ρ W)) True)
  (hn : w₁ * 2 + 2 * below ρ x ≤ n)
include led hK hD hn
omit hK hD hn
theorem forgeRows_of : ForgeRows := by
  refine ⟨fun ρ h W C' ld x f _ r => usual led (row_sizes ρ h).2.2 (leads_dealt tools (fit h f) r True) le_rfl,
    fun ρ h W C' ld x f _ r C whole => ?_,
    fun ρ h W C' ld x f _ r => usual led (row_sizes ρ h).2.2 (Wide.leads_planted tools (fit h f) r True) ?_⟩
  · have k := two_le_width (Masked.setting ρ W)
    exact four_of led (row_sizes ρ h).2.2 (leads_dealt tools (fit h f) r True) le_rfl
      (fun _ _ _ _ _ _ m e _ g => Whole.past C whole _ _ _ _ _ _ _ _ (by omega) m.plain e g)
      fun _ _ _ _ _ _ m e _ g => Whole.past C whole _ _ _ _ _ _ _ _ (by omega) m.plain e g
  · exact le_rfl
end Rime.BoundSessions
