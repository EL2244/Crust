import Moulin.Model.Functions
import Moulin.Proof.Signer.Whole.FrameMean
open Common
noncomputable section
namespace MoulinMajority.KeyOnly
open Shared.Games Moulin.Proof
def boxInt (n : ℕ) (lo : ℤ) (w : ℕ) : PMF (Vec n ℤ) := (fun v i => lo + (v i).val) <$> unif (Vec n (Fin (w + 1)))
theorem keyLaw_eq : keyLaw = (do pure (← boxInt 5 (-4) 8, ← boxInt 6 (-4) 8) : PMF Pair) := by
  refine Up.ext_mean fun g => ?_
  simp only [keyLaw, boxInt, Up.mean_bind', Up.mean_pure', Up.mean_map, PMF.monad_map_eq_map]
  rw [Up.mean_unif_prod]
  refine Up.mean_congr _ fun a _ => Up.mean_congr _ fun b _ => congrArg g ?_
  exact Prod.ext (funext fun i => by simp only [keyOf]; ring) (funext fun i => by simp only [keyOf]; ring)
end MoulinMajority.KeyOnly
