import Block.Signer.Proof.Top
import Block.Signer.Proof.Late.Hidden
import Block.Signer.Proof.Late.Wrap
import Block.Signer.Proof.Late.Digests
import Block.Signer.Proof.Late.Ends
/-! # The bound in the late game -/
noncomputable section
namespace BlockSigner.Late
open Common Moulin Classical Real
open IdealSigner (real)
open MoulinTracked.Signer (Loss bound)
set_option exponentiation.threshold 6000
variable [S : Setting]

theorem late_bound {l : Loss} (hl : Covered l) {α : ℝ} (h1 : 1 < α) (h2 : α ≤ 2 ^ 16) (A : Adversary) (v : Gains) (M : ℕ)
    (hv : v.Bounds Call.isOracle A) (hs : Sends Call.isOracle A M)
    (small : ∀ k ≤ 34 * S.C.attempts + 6 + 34 * (M + 2), Chain.Small v k S.C.attempts) {Y : ℝ}
    (hY : (spare real unwritten).chance A ≤ Y + 1 / 2 ^ 5000) :
    (lateGame S.D S.R S.C .mu).chance A ≤ bound l S.C.resharings α (Form.late.price S.D Y) := by
  obtain ⟨kv, ks⟩ := Wrap.keeps A v M hv hs
  refine (Wrap.enters A).trans (bound_of hl h1 h2 _ _ _ kv ks ?_ ((Wrap.leaves A).trans
    ((spares A v M hl.attempts hv hs (small _ (by omega))).trans ?_)))
  · simpa only [Chain.Small, Gains.under, id] using small (34 * S.C.attempts + 6 + 1 * (8 * (M + 2))) (by omega)
  · have m := most_lt S.D
    have k0 : 0 ≤ 1.0001 / (1 - S.D.most) := div_nonneg (by norm_num) (by linarith)
    have k1 : 1.0001 / (1 - S.D.most) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have t : 4 * (1 / 2 ^ 5000) ≤ (1 / 2 ^ 200 : ℝ) := by norm_num
    have u0 : (0 : ℝ) ≤ 1 / 2 ^ 5000 := by positivity
    simp only [Form.price, Form.factor]
    generalize (1 / 2 ^ 5000 : ℝ) = u at *; generalize (1 / 2 ^ 200 : ℝ) = u' at *; generalize 1.0001 / (1 - S.D.most) = k at *
    nlinarith [mul_le_mul_of_nonneg_left hY k0, mul_le_mul_of_nonneg_right k1 u0]
theorem secure_late {l : Loss} (hl : Covered l) {α : ℝ} (h1 : 1 < α) (h2 : α ≤ 2 ^ 16) (A : Adversary) (v : Gains) (M : ℕ)
    (hv : v.Bounds Call.isOracle A) (hs : Sends Call.isOracle A M)
    (small : ∀ k ≤ 34 * S.C.attempts + 6 + 34 * (M + 2), Chain.Small v k S.C.attempts)
    (pos : 0 ≤ v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) : Secure .late S.D S.R S.C A l α v M :=
  ⟨late_bound hl h1 h2 A v M hv hs small
      ((Second.to_forgery A v M hv hs).trans (by rw [max_eq_right pos]; exact le_add_of_nonneg_right (by positivity))),
    late_bound hl h1 h2 A v M hv hs small (Second.to_lattices A),
    (Digest.message_le A).trans (add_le_add le_rfl (Digest.clash_le A v M hv hs))⟩
end BlockSigner.Late
