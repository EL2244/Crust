import Refine.MoulinMajorityFull.Proof.PackedProgReadyAt
import Refine.MoulinMajorityFull.Proof.PackedProgReadyPairs
open MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

def kindOf (t : MoulinMajority.Task G) (e j : ℕ) : moulin_majority_full.packed.reveal.Kind :=
  if e = 3 then .Square else if e = 5 ∧ j < polysPerVector t then .Mixed else if e = 6 ∧ j < polysPerVector t then .Nx
  else if e = 11 then (if 2 * attemptGroups t ≤ j then .Tie else .Good) else .Masked

theorem kindAt_eq (ht : Ok t) (r : Broadcast G) {e j : ℕ} (h3 : 3 ≤ e) (h11 : e ≤ 11) (hj : j < openedIn t e) :
    kindAt t r e j = kindOf t e j := by
  have hp := claimsAt_pairs' ht
  unfold kindAt kindOf
  by_cases e3 : e = 3
  · simp [e3]
  by_cases e5 : e = 5 ∧ j < polysPerVector t
  · simp [e5]
  by_cases e6 : e = 6 ∧ j < polysPerVector t
  · have : ¬ e = 5 := by omega
    simp [e6]
  simp only [e3, e5, e6, if_false]
  by_cases e11 : e = 11
  · subst e11
    by_cases h2 : 2 * attemptGroups t ≤ j
    · simp [h2]
    · have hlen := claims_len ht.facts coins_prof (n := 11) (by simp)
      have hu : j < (claimsAt t 11).length := by
        rw [hlen]; simp only [openedIn, Packed.ahead] at hj; simpa using hj
      have hx := hp.2 _ (List.getElem_mem hu)
      simp [h2, showsAt, List.getElem?_eq_getElem hu, hx]
  · have hne : ¬ (e = 11 ∧ 2 * attemptGroups t ≤ j) := by omega
    simp only [e11]
    have ha : Packed.ahead t e ≤ j := by
      simp only [Packed.ahead]; split_ifs with h <;> omega
    have hlen := claims_len ht.facts coins_prof (n := e) (by simp; omega)
    have hu : j - Packed.ahead t e < (claimsAt t e).length := by
      rw [hlen, if_neg e11]; simp only [openedIn, if_neg e11] at hj; omega
    have hx := hp.1 e (by simp; omega) _ (List.getElem_mem hu)
    simp only [showsAt, if_neg e3, if_pos (show e < 11 by omega), less_tail _ _ _ ha,
      List.getElem?_eq_getElem hu, Option.map_some, Option.getD_some]
    simp [hx]
end Refine.MoulinMajorityFull.Packed
