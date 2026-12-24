import Refine.Glaze.Statement.GameShape
/-! # Loaded keys beside the game -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical
open _root_.Glaze (value)
open _root_.Glaze.Game (rows)

/-- **Twelve of the 50 numbered rows have the numbers of a row of the game**: those with cells of 10 bits, none of them centred.
Same reads neither N, T, the widths, the level, the chain nor the block, so the scale is named beside it. -/
def Twelve : Prop :=
  (∀ r, IsListed r → ∀ ρ d, Same ρ r d → r.number.val ∈ [101, 102, 103, 104, 105, 106, 107, 109, 112, 113, 114, 115]) ∧
  ∀ r d, IsListed r → Derives r d → r.cell_bits.val = 10 →
    ∃ ρ ∈ rows, Same ρ r d ∧ ((Finset.Icc 1 (r.n.val - r.t.val + 1)).lcm id : ℕ) = ρ.D
/-- **A key that load gives** has the variances of its row, as Third.Near asks, and fits each group on this row whose public key
g names. It has the row's scale, so it passes the test of scale and pair keys if its pair keys are apart. At a row with the numbers of the game, its rest
and kappa pass the game's check, and kappa^-1 and phi have the errors that sharpSeries asks. The digest has no key, so nothing ties share, rest or pair keys to the public key, or at N > T the share to the rest. -/
def LoadedKeys : Prop := ∀ [glaze.Ext] g l (e : list.Entry) K r d, Words64 →
  list.load g l e = .ok (.Ok K) → IsListed r → r.number = e.row → params.derive r = .ok d →
  let t := Nonce.restOf K.tested
  [t.v₁, t.v₂, t.v₀] = [d.var1, d.var2, d.var0].map (fun v => ((v.1.val - 16 ^ 2 * v.2.val).toNat, v.2.val.toNat)) ∧
  (∀ (G : session.Group) O, G.row = r → G.derived = d → bytes g.val = digest O.H "glaze/pool-group" [(setting G).pk] →
    (setting G).tag.isSome = (setting G).centred →
      (keyOf K).Fits O (setting G) ∧ ((keyOf K).apart = true → (keyOf K).Sound (setting G))) ∧
  ∀ ρ ∈ rows, Same ρ r d → e.scale.val = ρ.D → ∃ x κ, Flat t.x x ∧
    (keyOf K).kappa = .ofFn (Glaze.Game.selfAdjoint κ) ∧ ρ.Passes x κ ∧ ∀ j, let C := ρ.checked x κ; let k := (value C.kappa j).re
    ‖k * value (fun e => ρ.D * t.inverse[e] / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 77 ∧
    ‖(k ^ 2 * (1 + √(1 - C.load j / k ^ 2)) : ℝ) * value (fun e => ρ.D * t.phi[e] / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 65

end Refine.Glaze.Play
