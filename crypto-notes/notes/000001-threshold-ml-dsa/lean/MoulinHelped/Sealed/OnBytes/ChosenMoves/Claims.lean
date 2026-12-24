import MoulinHelped.Sealed.OnBytes.ChosenMoves.Terms
import MoulinHelped.LateNames.Statement
/-! # Helped Moulin, key runs on bytes: the premises

The premises of `Sealed/Keys/Claims`, whose notes on counts and caps hold here. The claims are in `RealKem/Statement`. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open MoulinMajority Classical Common Common.Threshold Finset

/-- The premises for n calls and M steps. -/
def Fits (G : Setup) (n M : ℕ) : Prop := Room G M ∧ Clean.Sizes G (moves M) ∧ n + own G M ≤ 2 ^ 258
/-- At most e honest signers fork in each batch, and at most e' honest parties in each key generation. Each count reads the committee of these parties.
In a resharing at most e honest old parties fork, or at most e' honest new ones. Helpers may all fork. -/
def Forked {G : Setup} {W : Wire G} (w : Log (layered W)) (e e' : ℕ → ℕ) : Prop := ∀ t rid, Ran w t rid → match t with
  | .batch _ key _ => #{j ∈ t.signers \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e key.committee
  | .keygen ρ => #{j ∈ G.members ρ \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e' ρ
  | .reshare S key ρ => #{j ∈ S \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e key.committee ∨ #{j ∈ G.members ρ \ G.corrupt | ¬ (ages w j rid).Nodup} ≤ e' ρ
/-- In each committee f + e is below the threshold, and f + e' is below the number of parties. -/
def Bears (G : Setup) (e e' : ℕ → ℕ) : Prop := ∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ ∧ G.f ρ + e' ρ < #(G.members ρ)
end MoulinHelped.Sealed.OnBytes.ChosenMoves
