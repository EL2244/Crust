import MoulinMajority.Witness.ResharingOnBytes.MSStop
noncomputable section
namespace MoulinMajority.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.Approvals (Does)

theorem machs_vwalk_map {β γ : Type} (tab : Wit.Tab kit) {st st' : GameState Tri × (Lows kit).σ}
    {P : Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) β} (f : β → γ) {a : β} (h : VWalk kit tab st P a st') :
    VWalk kit tab st (f <$> P) (f a) st' := by
  rw [map_eq_bind_pure_comp]
  exact machs_vwalk_bind tab h (vwalk_ret kit tab _ _)

theorem machs_shows' {ι : Type} (tab : Wit.Tab kit) (z : GameState Tri) (lo : (Lows kit).σ) (f : ι → ℕ) (cs : List ι) :
    VWalk kit tab (z, lo) (cs.mapM fun c => safely (.disclose (f c) [])) (cs.map fun c => lo.1.names.getD (f c) []) (z, lo) := by
  induction cs with
  | nil => exact vwalk_ret kit tab _ _
  | cons c cs ih =>
    rw [List.mapM_cons]
    exact machs_vwalk_bind tab (machs_show tab z lo (f c)) (machs_vwalk_bind tab ih (vwalk_ret kit tab _ _))

end MoulinMajority.ByteMove.Hand
