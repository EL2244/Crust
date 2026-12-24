import MoulinMajority.Witness.OnBytes.HandWalk
import MoulinMajority.Witness.PackedOnBytes.ReachZPlan
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.Approvals (Does)

theorem machs_vwalk_bind {β γ : Type} (tab : Wit.Tab kit) {st st' st'' : GameState Tri × (Lows kit).σ}
    {P : Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) β} {K : β → Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) γ} {a : β} {b : γ}
    (h1 : VWalk kit tab st P a st') (h2 : VWalk kit tab st' (K a) b st'') : VWalk kit tab st (P >>= K) b st'' := by
  unfold VWalk at *
  erw [serve_bind_]
  erw [raise_bind, fixed_bind, PMF.mem_support_bind_iff]
  exact ⟨(a, st'), h1, h2⟩

theorem machs_show (tab : Wit.Tab kit) (z : GameState Tri) (lo : (Lows kit).σ) (n : ℕ) :
    VWalk kit tab (z, lo) (safely (.disclose n [])) (lo.1.names.getD n []) (z, lo) :=
  vwalk_ask kit tab (r := lo.1.names.getD n []) (st' := (z, lo)) ((PMF.mem_support_pure_iff _ _).2 rfl) (vwalk_ret kit tab _ _)

end MoulinMajority.ByteMove.PkWit.R5
