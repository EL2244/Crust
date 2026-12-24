import Refine.Rime.Statement.Adaptive
import Refine.Rime.Proof.Served
import Refine.Rime.Witness.Stock
import Rime.Main
/-! # The premises of the adaptive bounds, but for GivesUp, hold with the bodies of F and ML-DSA-87 -/
noncomputable section
namespace Rime.Tie.Witness
variable [Form]
open Common
def Fitted : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ κ : Caps ρ.n, κ.qRun ≤ 2 ^ 256 →
  (∃ X : Tables φ.stock κ → rime.Ext, ∀ g, Computes (X := keyed (X g)) φ.stock g.oracles) ∧ ∀ least weak,
    ∃ (U : ∀ cs, PieceSet (Model.setting ρ (Model.recast (φ.stock.world κ) cs))) (i : Model.Adaptive.Guess ρ → Fin ρ.n),
      ∀ cs ∈ Model.Adaptive.pairs (φ.stock.world κ) ρ.t least weak, Bound.Fit (U cs) (i cs)
attribute [local irreducible] Rime.Tie.Fns.stock
theorem fitted (hB : Bodies) : Fitted := fun φ ρ hρ κ h =>
  ⟨Classical.skolem.1 <| show ∀ g : Tables φ.stock κ, ∃ X, Computes (X := keyed X) φ.stock g.oracles from
    fun g => bodies_at hB φ κ g.oracles,
    Rime.adaptive.1.1.2.2.2.2.2 ρ (served_rows hρ) (φ.stock.world κ) (stock_sound φ) h⟩
end Rime.Tie.Witness
