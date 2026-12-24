import GyreHelped.Proof.Blame.Good
import GyreHelped.Proof.Blame.Ends
/-! # Public blame: completeness from two bounds on forged tags -/
noncomputable section
namespace GyreHelped.Blame
open Common

/-- **Completeness**, from a bound on false messages that an honest coordinator takes and a bound on false sums that an
honest signer takes. -/
theorem completeness_of
    (hC : ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n : ℕ) (F : Forger H expandA N r), F.Bounds nb n → N < q →
      (W H expandA).Pr (play T F BadC) ≤ nb / (q : ℝ) ^ r)
    (hS : ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n : ℕ) (F : Forger H expandA N r), F.Bounds nb n → N < q →
      (W H expandA).Pr (play T F fun f => ¬ f.TookTrue) ≤ nb * T / (q : ℝ) ^ r) : Completeness :=
  fun H expandA N r T nb n F hF hN => ⟨(good_le T F hN).trans (hC H expandA N r T nb n F hF hN), convicts_zero T F,
    hS H expandA N r T nb n F hF hN, (ends_le T F).trans (hS H expandA N r T nb n F hF hN)⟩
end GyreHelped.Blame
