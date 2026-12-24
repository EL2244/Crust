import Refine.Rime87.Statement.Bodies
import Refine.Rime.Proof.Bodies
/-! # The laws of the outside calls do not read the level -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}
theorem computes_iff [rime.Ext] {ρ' : Rime.Row} (κ' : Caps ρ'.n) (a b) :
    Computes φ (⟨a, b⟩ : Oracles φ κ) ↔ Rime.Tie.Computes φ (⟨a, b⟩ : Rime.Tie.Oracles φ κ') :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩⟩
theorem bodies_meet : Bodies := fun X φ _ κ O h =>
  let κ' : Caps (⟨1, 1, .uniform, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Rime.Row).n := ⟨∅, ⟨0, Nat.one_pos⟩, 0, 0, 0, 0, 0⟩
  have b := Rime.Tie.bodies_meet X φ κ' ⟨O.shake256, O.shake128⟩ ((@computes_iff φ _ κ X _ κ' _ _).1 h)
  ⟨(@computes_iff _ _ κ (keyed X) _ κ' _ _).2 b.1, (@computes_iff _ _ κ (hashed X) _ κ' _ _).2 b.2⟩
end Rime.Mldsa87.MaskedForm.Tie
