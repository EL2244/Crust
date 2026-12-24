import RimeCapped.Levers.Witness.Any.Shares
import RimeCapped.Witness.Any.Algebra
/-! # The whole key -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function Common Levers.Row
open RimeCapped.Any (nearest Tag Masked)
open RimeCapped.Any.Wit (nearest_zero)
variable {G : Sharing}

/-! ## The whole key -/
/-- The sum of the roundings of all pieces. -/
def total (k : Key G) : Pair := ∑ U, nearest (k.piece U)
theorem total_fst (k : Key G) : (total k).1 = ∑ U, (nearest (k.piece U)).1 := Prod.fst_sum
theorem image_total (a : Rho × Mat) (k : Key G) (s : Checks G) :
    image a.2 (nearest (k.piece G.C)) + others (a, k.shown, s) = image a.2 (total k) := by
  rw [total, image_sum, sum_shown k (fun _ x => image a.2 (nearest x)) (by rw [nearest_zero, image_zero]), if_pos (mem_univ _)]; rfl
/-- The answering shares of the signers, in the order of their places, sum to the first part of the key. -/
theorem answering_total (h : 1 ≤ G.ρ.T) (k : Key G) (S : Signers G) : ∑ n, k.answering (S.at n) S = (total k).1 := by
  rw [sum_at S fun i => k.answering i S, answering_sum k S h, total_fst]
theorem responses_total (h : 1 ≤ G.ρ.T) (k : Key G) (S : Signers G) (c : Challenge) (y : Fin G.ρ.T → Vec 5 ℤ) :
    ∑ n, (y n + scale c (k.answering (S.at n) S)) = ∑ n, y n + scale c (total k).1 := by
  rw [sum_add_distrib, ← scale_sum, answering_total h]
end RimeCapped.Levers.Any.Wit
