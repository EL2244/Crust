import MoulinMajority.Sealed.OnBytes.ChosenMoves.Terms
import MoulinMajority.LateNames.Statement
/-! # Key runs on bytes: the premises

The premises of `Sealed/Keys/Claims`, whose notes on counts and caps hold here. The claims are in `RealKem/Statement`. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Classical Common Common.Threshold Finset

/-- The premises for n calls and M steps. -/
def Fits (G : Setup) (n M : ℕ) : Prop := Room G M ∧ Clean.Sizes G (moves M) ∧ n + own G M ≤ 2 ^ 258
/-- In each session at most e honest parties that fork are among the signers of a batch, the parties of a key generation, or the old parties
of a resharing. -/
def Forked {G : Setup} {W : Wire G} (w : Log (layered W)) (e : ℕ → ℕ) : Prop := ∀ t rid, Ran w t rid →
  #{j ∈ t.signers \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e t.committee
end MoulinMajority.Sealed.OnBytes.ChosenMoves
