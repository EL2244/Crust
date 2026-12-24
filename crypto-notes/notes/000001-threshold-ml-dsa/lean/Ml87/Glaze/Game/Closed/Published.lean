import Ml87.Glaze.Game.Closed.Main
import Ml87.Glaze.Game.Statement.Published
import Ml87.Glaze.JointTest.Proof.Published
/-! # Glaze at the published form of SelfTargetMSIS: the theorems -/
namespace Glaze.Game.Closed.Main
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

theorem advantages_le {Γ : Setting} (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) {k : ℕ}
    (h : ∀ o x, Law.Calls (fun _ => true) (B o x) k) : advantages U B ≤ published U B + Ladder.oracleLoss (k + 3) := by
  unfold advantages published hardness
  split_ifs <;> exact (add_le_add_right (JointTest.Proof.joins B k h _).1 _).trans_eq (add_assoc ..).symm
theorem onLattices_mono (n : Numbers) (ρ : Row) (b : ℝ) {x y : ℝ} (h : x ≤ y) : n.onLattices ρ b x ≤ n.onLattices ρ b y := by
  unfold Numbers.onLattices; gcongr
theorem publishedOverCoins : PublishedOverCoins := fun ρ row L Qa Qs q qM a s cap C Qr U j A sub cnt =>
  ⟨(factorOverCoins ρ row L Qa Qs q qM a s cap C Qr U j A sub cnt).trans (add_le_add_right
    (onLattices_mono _ _ _ (advantages_le U _ (overCoins ρ row L Qa Qs q qM a s cap C Qr U j A sub cnt).2)) _),
   fun known => (JointTest.Proof.joins _ _ (overCoins ρ row L Qa Qs q qM a s cap C Qr U j A sub cnt).2 known).2⟩
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Common.Law.Calls All.unseeded Draws.recast advantages published in
theorem publishedPrinted : PublishedPrinted := by
  intro ρ row L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA
  refine ⟨?_, fun known => (JointTest.Proof.joins _ _ (allPrinted ρ row L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA).2 known).2⟩
  exact (factorPrinted ρ row L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA).trans (OnWire.total_mono (add_le_add_right (add_le_add_right
    (onLattices_mono _ _ _ (advantages_le U _ (allPrinted ρ row L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA).2)) _) _))

end Glaze.Game.Closed.Main
