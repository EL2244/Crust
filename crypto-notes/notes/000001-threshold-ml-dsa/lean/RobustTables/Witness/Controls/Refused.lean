import RobustTables.Witness.Controls.Stock
import MoulinTables.Witness.FalseNumber
import MoulinTables.Witness.Reclaim

/-! # Controls: a position that is refused can occur -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly MoulinTables Finset Function Classical
open MoulinCores (Chal)
open MoulinTables.Witness (Steady true_number passes passAt pieceOf nonceOf)
variable {p : Profile}

/-- **Some kit and some nonce that can be made fail the test,** under a short key that passes its test and a fit challenge. -/
theorem refused_items (ok : p.Ok) (key : Key) (h₁ : size key.2.1 ≤ 4) (h₂ : size key.2.2 ≤ 4) (hk : KeyTest key.2) {c : Chal} (hc : Fit c) :
    ∃ k x, CanKit (p := p) key k ∧ CanNonce (p := p) key x ∧ ¬ k.Passes .three (index p.seeds (statistic key.2 x c + k.mask)) := by
  by_contra all
  let φ : Face p.seeds := ⟨fun _ => (0, 0), 0⟩
  have small : φ.Small := by simp [Face.Small, Face.error, φ, scaled]; positivity
  have le := true_number (r := ⟨0, 0⟩) (D := 0) ok.sizes.2.1 hc small (shifts _ _ h₁ h₂ hk hc)
  rw [passes, mean_congr _ (g' := fun _ => 1) fun x hx => ?_, mean_const, ENNReal.one_le_ofReal] at le
  · norm_num at le
  rw [passAt, PMF.toOuterMeasure_apply_eq_one_iff]
  intro y hy
  by_contra no
  refine all ⟨⟨φ, (pieceOf key.2 ⟨0, 0⟩ φ c 0 x, y.1), y.2⟩, nonceOf key.2 ⟨0, 0⟩ x, fun κ V => ?_, fun a V => ?_, fun h => no ?_⟩
  · have e : y.2 ∈ Row.three.coin.support := by
      simp only [bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hy
      obtain ⟨_, -, _, h, rfl⟩ := hy; exact h
    simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
    refine ⟨_, 0, PMF.mem_support_uniformOfFintype _, (pieceOf key.2 ⟨0, 0⟩ φ c 0 x, y.1), PMF.mem_support_uniformOfFintype _, y.2, e,
      y.2.1 + scaledSum φ.known (pieceOf key.2 ⟨0, 0⟩ φ c 0 x, y.1), PMF.mem_support_uniformOfFintype _, Prod.ext rfl ?_⟩
    simp only [φ, Pi.zero_apply, add_sub_cancel_left, sub_self]
  · simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
    refine ⟨_, x, hx, (nonceOf (m := p.seeds) key.2 ⟨0, 0⟩ x).hidden, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, Prod.ext rfl ?_⟩
    simp only [nonceOf, sub_zero, sub_self]
  · rwa [show statistic key.2 (nonceOf key.2 ⟨0, 0⟩ x) c + Kit.mask ⟨φ, (pieceOf key.2 ⟨0, 0⟩ φ c 0 x, y.1), y.2⟩ = 0 by
      simp only [pieceOf, Kit.mask]; ring] at h
/-- The same under a hash that gives the message the challenge `c`. -/
theorem refused_steady (ok : p.Ok) {H : Bytes → Out} {key : Key} (h₁ : size key.2.1 ≤ 4) (h₂ : size key.2.2 ≤ 4) (hk : KeyTest key.2) {msg : Bytes} {c : Chal}
    (hc : Steady H key msg c) : ∃ k x, CanKit (p := p) key k ∧ CanNonce (p := p) key x ∧
      ∀ (V : Vault p) (z : Position), V.kits z.kit = k → V.nonces z.attempt = x → ¬ V.Passes key z c :=
  let ⟨k, x, a, b, no⟩ := refused_items ok key h₁ h₂ hk hc.fit
  ⟨k, x, a, b, fun V z e e' h => no (by rwa [Vault.Passes, e, e'] at h)⟩

end RobustTables.Witness.Controls
