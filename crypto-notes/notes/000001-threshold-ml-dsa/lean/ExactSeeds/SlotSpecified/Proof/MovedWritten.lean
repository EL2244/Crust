import ExactSeeds.SlotSpecified.Statement.Written
import ExactSeeds.SlotSpecified.Proof.TopClaims
import ExactSeeds.SlotBatch.Proof.Joined.Written
/-! # The bound with the written draw -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Common.Regularity Suite
open scoped BigOperators

/-- The claim for one key, with both games in one form. -/
theorem written_one {H E Γ G J} (h : ∀ A, (J A).D.Sound) {C Q} (L) {k} (strong : Bool) {B n ε}
    (fits : Joined.Fits (Γ := Γ) (G := G) J C B n k ε) (small : Γ.σ.delta < 1) (c d : ℝ) :
    let W : World := .plain H E
    let U := Γ.setting
    let B' := Online.toStock W U L (Protocol.toOnline W Γ (written J h) C Q (toWritten J h W C B))
    W.Pr (game J H E C Q strong B) + c + d ≤ c + d + ε + G.bound n.runs k + U.theta ^ Q *
      ((if strong then W.suf65 true (L + 1) B' else W.euf65 true (L + 1) B') +
        (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm U L else U.term) (E rho))) + Q / 2 ^ 299) := by
  have u := Joined.Proof.writtenUnforgeable H E Γ G J h C Q L k B n ε fits small
  have key {a e g t c d : ℝ} (h : a ≤ e + g + t) : a + c + d ≤ c + d + e + g + t := by linarith
  cases strong
  exacts [key u.1, key u.2.1]
theorem written_asks {H E Γ G J} (h : ∀ A, (J A).D.Sound) (C Q L) (B : Joined.Forger (Γ := Γ) (G := G) J) (pk) :
    let W : World := .plain H E
    (Online.toStock W Γ.setting L (Protocol.toOnline W Γ (written J h) C Q (toWritten J h W C B)) pk).Calls Sum.isRight Q :=
  online_asks _ _ L Q _ (bounded _ Γ _ C Q _) pk

theorem written_of (hr : Reduces) (hc : Counted) (hs : SetupCalls) : Written := by
  intro H E Γ G S h Z P T F C Q L r t β z η ε strong m n ok fits few steps cost terms small W U stock
  refine ⟨bounded_of hs ok fun B RB opens V A keeps => ?_, fun B RB opens V A => written_asks h C Q L _⟩
  refine (hr H E Γ G S Z P T F B RB opens V C Q r t β z η strong A m n fits keeps few steps cost).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left (written_one h L strong
    ⟨fun M => (fits.batches M).1, fits.runs.1, (hc H Γ G S Z P B RB C A m n t keeps).2.2 T F opens V r, terms⟩ small _ _) (by positivity)))
end ExactSeeds.SlotBatch.Joined.Specified.Proof
