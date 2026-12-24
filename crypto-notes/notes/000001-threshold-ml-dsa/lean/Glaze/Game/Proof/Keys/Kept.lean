import Glaze.Game.Proof.Keys.Spread
/-! # Both forms keep their keys, if pair keys stay hidden -/
noncomputable section
namespace Glaze.Game.OnKeys
open Finset hiding image

/-- Pair keys stay hidden in a form. -/
def Form.Hidden {Γ : Setting} {D : Draws Γ.ρ Γ.R} (F : Form D) : Prop := ∀ (n : Numbers) h C R Qr, Γ.ρ ∈ rows → Γ.Δ.Sound n.R → #C < Γ.ρ.T →
  Hides F.P (F.M n Qr) C R F.pair n.q h (Γ.ρ.N ^ 2 * (n.q + h + Γ.ρ.N ^ 2) / 2 ^ 256 + seedLoss n F.d Γ.ρ.N)
theorem kept_of (a : ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey d, (seeded D oneKey d).Hidden)
    (b : ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) (N : Tapes P.draws) oneKey d, (streamed N oneKey d).Hidden) : Kept :=
  fun Γ P d n row sound oneKey =>
  ⟨⟨even_seeded, fun h => ⟨spread_seeded n row sound h, fun C R Qr few => a Γ _ oneKey d n h C R Qr row sound few⟩⟩,
    fun N _ => ⟨even_streamed, fun h => ⟨spread_streamed n row sound h, fun C R Qr few => b Γ P N oneKey d n h C R Qr row sound few⟩⟩⟩

end Glaze.Game.OnKeys
