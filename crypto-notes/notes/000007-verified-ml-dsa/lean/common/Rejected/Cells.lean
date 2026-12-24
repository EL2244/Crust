import Rejected.CellsCoord
open Finset Real
namespace Rejected
noncomputable section
open Classical

namespace Cells
open Fips

theorem prob_congr {α : Type} {s s' : Finset α} {p p' : α → Prop} (hs : s = s') (h : ∀ x ∈ s, p x ↔ p' x) :
    prob s p = prob s' p' := by
  subst hs
  unfold prob
  rw [filter_congr h]

theorem prob_pi {J : Type} [Fintype J] [DecidableEq J] (T : J → Finset Zq) :
    prob univ (fun U : J → Zq => ∀ j, U j ∈ T j) = ∏ j, ((T j).card : ℝ) / q := by
  unfold prob
  have e (d) : @filter _ (fun U : J → Zq => ∀ j, U j ∈ T j) d univ = Fintype.piFinset T := by
    ext U; rw [@mem_filter _ _ d, Fintype.mem_piFinset]; exact and_iff_right (mem_univ _)
  rw [e, Fintype.card_piFinset, card_univ, Fintype.card_fun, ZMod.card, prod_div_distrib, prod_const,
    card_univ, Nat.cast_prod, Nat.cast_pow]

end Cells

end
end Rejected
