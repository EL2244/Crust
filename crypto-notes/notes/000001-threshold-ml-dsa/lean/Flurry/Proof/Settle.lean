import Flurry.Proof.SettleLeft
import Common.Dist
import Common.Oracle
import Common.Prog
import Common.Tools.Mean
import Common.OracleGames.Proof.Relabel
import Common.OracleGames.Proof.Mean
import Common.MLDSA
import Common.Basic
/-! # Masking: the responses of a session are uniform, but for the last -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Settle
open scoped ENNReal

theorem masking (keeping : Keeping) (equal : Masks.Equal) : Masking := fun G E 𝒜 few hP => by
  obtain ⟨I, L⟩ := keeping G few hP
  let P := game (fun A => guard (asking A)) (pure (.empty 0)) (wins E) 𝒜
  have h1 : safe dealing E 𝒜 ≤ mean (lazy (V := Both G) (laws plainLaw fun _ => unif Share)
      (P.serve (hosting (Masks.real G.Cᶜ none)) .empty) fun _ => none) fun r => ind r.1 := by
    rw [safe, mid, chance, ← lazy_renamed route_inj route_law _ (fun _ => none) (fun _ => none) fun _ => rfl, ← mean_ind_true]
    have : ∀ z, Countable (Both G z) := by rintro (z | z) <;> infer_instance
    refine averaged _ _ _ _ _ _ _ ind (fun r : Prop × Settle.Seen G => ind r.1) fun g => ?_
    rw [fixed_renamed, fixed_serve]
    refine le_of_eq_of_le (mean_game ..) (le_of_le_of_eq ?_ (mean_run_game (realAt g) _ _ E 𝒜 _).symm)
    exact mean_mono _ fun A _ => le_of_eq_of_le (mean_pure ..) (mean_mono _ fun rho _ => left g A rho L E _)
  rw [equal] at h1
  refine h1.trans ?_
  rw [safe, mid, chance, ← mean_ind_true]
  refine averaged _ _ _ _ _ _ _ (fun r : Prop × Settle.Seen G => ind r.1) ind fun g => ?_
  rw [fixed_serve]
  refine le_of_eq_of_le (mean_run_game (idealAt g) _ _ E 𝒜 _) (le_of_le_of_eq ?_ (mean_game ..).symm)
  exact mean_mono _ fun A _ => le_of_le_of_eq (mean_mono _ fun rho _ => Settle.right g A rho L E _)
    (mean_pure (Mid.empty 0) fun s0 => mean (unif Rho) fun rho =>
      worth (atFixed g (guard (masked A)) rho A) (ends g (guard (masked A)) A (wins E) rho) (𝒜 rho A) (.empty, s0)).symm
/-- The same with the game Masks closed. -/
theorem masking_of_keeping (keeping : Keeping) : Masking := masking keeping Masks.equal
end Flurry
