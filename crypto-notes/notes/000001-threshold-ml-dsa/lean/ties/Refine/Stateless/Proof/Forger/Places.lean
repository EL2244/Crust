import Refine.Stateless.Statement.Forger
import Common.Tools.Mean
/-! # The six keys by their places in the draw of the game -/
namespace Refine.Stateless.Code.Forger
open Common _root_.Stateless _root_.Stateless.Sessions Function
open scoped ENNReal

abbrev Place := Party ⊕ Party × Party
def nameOf : Place → Bytes | .inl e => cookieName e | .inr x => [1, .ofNat _ x.1, .ofNat _ x.2]
def places (J : Party) : List Place := ((List.finRange 4).filter (· ≠ J)).flatMap fun e =>
  .inl e :: ((List.finRange 4).filter fun i => i < e ∧ i ≠ J).map fun i => .inr (i, e)
theorem names_eq (J : Party) : heldNames J = (places J).map nameOf ∧ (places J).Nodup ∧ (places J).length = 6 := by
  revert J; decide
theorem nameOf_inj : Injective nameOf := by decide
theorem cookie_place : ∀ J : Party, ∀ e < 4, e ≠ J.val →
    (∃ p ∈ places J, p = .inl (.ofNat _ e)) ∧ cookieName e = nameOf (.inl (.ofNat _ e)) := by decide
set_option synthInstance.maxSize 2048 in
theorem pair_place : ∀ J : Party, ∀ i < 4, ∀ l < 4, i ≠ l → i ≠ J.val → l ≠ J.val →
    (∃ p ∈ places J, p = .inr (.ofNat _ (min i l), .ofNat _ (max i l))) ∧
      pairName i l = nameOf (.inr (.ofNat _ (min i l), .ofNat _ (max i l))) := by decide
theorem redraw {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [Nonempty W] (i : ι) (g : (ι → W) → ℝ≥0∞) :
    mean (unif (ι → W)) g = mean (unif W) fun x => mean (unif (ι → W)) fun v => g (update v i x) := by
  have := mean_unif_equiv (α := W × (ι → W)) (Involutive.toPerm (fun x => (x.2 i, update x.2 i x.1)) fun x => by simp) fun x => g x.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact (this.trans (mean_const (unif W) (mean (unif (ι → W)) g))).symm

end Refine.Stateless.Code.Forger
