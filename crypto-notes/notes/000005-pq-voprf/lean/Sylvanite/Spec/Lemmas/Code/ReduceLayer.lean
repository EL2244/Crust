import Sylvanite.Spec.Code.ReduceTableCode
import Sylvanite.Spec.Math.Cost.LayerRun
import Sylvanite.Spec.Final.Claims
import Sylvanite.Spec.Ext
/-! `layer.not_coins` computes `notCoins`, the test that a string is not one of Blind's coin streams. -/
open Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Impl.Layer
open Cost Final

/-- Not a string of Blind's coin streams. -/
def notCoins (b : Bytes) : Bool :=
  !(decide (b.length = num(digestBytes + 24)) && (decide (24 ≤ (b.getD 4 0).toNat ∧ (b.getD 4 0).toNat ≤ 29) ||
    decide ((b.getD 4 0).toNat = 71)))

theorem not_coins_spec (b : Slice U8) : layer.not_coins b ⦃ r => r = notCoins (bytesV b.val) ⦄ := by
  unfold layer.not_coins notCoins sylvanite_core.params.DIGEST_BYTES
  have hl : (bytesV b.val).length = b.val.length := by simp [bytesV]
  simp only [bind_tc_ok]
  step as ⟨n, hn⟩
  split
  · step as ⟨x, hx⟩
    have : ((bytesV b.val).getD 4 0).toNat = x.val := by
      have : 4 < b.val.length := by scalar_tac
      simp [bytesV, hx, this]
    rw [this, hl]
    have h8 : b.val.length = num(digestBytes + 24) := by scalar_tac
    have e71 : x = 71#u8 ↔ x.val = 71 := ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩
    split
    · split
      · have : 24 ≤ x.val ∧ x.val ≤ 29 := by scalar_tac
        simp [h8, this]
      · have : ¬ x.val ≤ 29 := by scalar_tac
        simp [h8, this, e71]
    · have : ¬ 24 ≤ x.val := by scalar_tac
      simp [h8, this, e71]
  · simp [hl]; scalar_tac

end Sylvanite.Impl.Layer
