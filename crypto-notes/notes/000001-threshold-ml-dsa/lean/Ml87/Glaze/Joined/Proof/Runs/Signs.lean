import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Top
import Ml87.Glaze.Joined.Proof.Runs.Drawn
import Ml87.Glaze.Joined.Proof.Runs.Fixed
import Ml87.Glaze.Joined.Proof.Runs.Named
import Ml87.Glaze.Joined.Proof.Whole.Tame
-- A copy of `Glaze.Joined.Proof.Runs.Signs` at the constants of ML-DSA-87.
/-! # The protocol over the argument signs with a positive chance -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
open Joined.Run

theorem signs₃_of (figured : SpecFigured) : Signs₃ := fun Γ Qa Qs C J last _ lines spec sound fits B hl good a even d hd => by
  obtain ⟨g₃, sup₃, D, calm, free⟩ := exists_rigged J
  obtain ⟨σ, m⟩ := plain_mem lines sound (spec ▸ figured _ (lines.2 _)) (by norm_num) fits B even hd keeps_flat
  rw [← lazy_plain₃ (fixedRig g₃) () flatTest last sound fits] at m
  obtain ⟨g₂, sup₂, -, m⟩ := table_of_lazy _ _ _ nofun m
  let G : Table₄ Γ := fun | .inl x => g₂ (.inl x) | .inr (.inl z) => g₂ (.inr z) | .inr (.inr z) => g₃ z
  have two : G.two = g₂ := funext fun | .inl _ | .inr _ => rfl
  have run := Cpl.map_eq (f := Prod.fst) (f' := id) ((whole_cpl D (bad := (· ∈ C)) lines sound (spec ▸ nearHaarTamed _ Pingo.Scores.specNearHaar) fits B hl good free g₂ sup₂).imp
    fun _ _ e => e.resolve_left (calm _))
  rw [PMF.map_id, ← two] at run
  replace run := ((play_whole G fits C last).trans ((fixed_down G _).trans run)).symm
  rw [two] at run
  refine signs_pos (env₃ ▸ pos_of_fixed_random (g := G) ?_ _ _ (run ▸ m)) (correct₃ Qa Qs C J last) rfl
  rintro (x | (x | x) | x)
  exacts [sup₂ (.inl x), sup₂ (.inr (.inl x)), sup₂ (.inr (.inr x)), sup₃ x]

end Glaze.Game.Joined
