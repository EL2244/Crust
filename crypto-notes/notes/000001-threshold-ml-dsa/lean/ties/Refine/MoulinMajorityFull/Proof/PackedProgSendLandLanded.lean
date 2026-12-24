import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedProgReadyKind
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandFine
import Refine.MoulinMajorityFull.Proof.PackedShapeLayout
open MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem landedTo_succ (V : Dealt) (r : Broadcast G) {n : ℕ} (h3 : 3 ≤ n) :
    landedTo t V r (n + 1) = landedTo t V r n ++ (List.range (openedIn t n)).map (landedAt t V r n) := by
  unfold landedTo
  rw [show n + 1 - 3 = (n - 3) + 1 by omega, List.range'_concat, List.flatMap_append]
  simp [show 3 + (n - 3) = n by omega]

theorem roundsTo_succ (r : Broadcast G) {n : ℕ} (h3 : 3 ≤ n) :
    roundsTo t r (n + 1) = roundsTo t r n ++ opensIn t r n := by
  unfold roundsTo
  rw [show n + 1 - 3 = (n - 3) + 1 by omega, List.range'_concat, List.flatMap_append]
  simp [show 3 + (n - 3) = n by omega]

theorem landedAt_agree (ht : Ok t) {V V' : Dealt} (r : Broadcast G) {n e j : ℕ} (hV : Agrees t n V V') (h3 : 3 ≤ e)
    (hen : e < n) (hn : n ≤ 12) (hj : j < openedIn t e) : landedAt t V' r e j = landedAt t V r e j := by
  have hpl := place_succ (t := t) false e
  have hmono : place t false (e + 1) ≤ place t false n := Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hen)
  unfold landedAt
  rw [kindAt_eq ht r h3 (by omega) hj]
  unfold kindOf
  have hg4 : 4 ≤ e → e ≤ 10 → gives t false e = zeroed t e + (if e = 5 then polysPerVector t else 0) := by
    intro h4 h10; unfold gives
    rw [if_neg (by omega), if_neg (by simp), if_neg (by omega), if_pos (by simp; omega)]
  have hsh : openedIn t e = Packed.ahead t e + zeroed t e + if e = 11 then 242 * attemptGroups t else 0 := rfl
  have ha : Packed.ahead t e = if e = 5 ∨ e = 6 then polysPerVector t else 0 := rfl
  by_cases e3 : e = 3
  · subst e3
    have hg3 : gives t false 3 = 2 * roots t := by simp [gives]
    have : openedIn t 3 = roots t := by simp [openedIn, Packed.ahead, zeroed]
    simp only [if_true]
    exact hV false _ (by omega)
  by_cases e11 : e = 11
  · subst e11; split_ifs <;> first | rfl | omega
  have g := hg4 (by omega) (by omega)
  rw [hsh, ha] at hj
  rw [if_neg e3]
  split_ifs <;> first | rfl | (apply hV false; split_ifs at g hj <;> omega)

theorem landedTo_agree (ht : Ok t) {V V' : Dealt} (r : Broadcast G) {n : ℕ} (hV : Agrees t n V V') (hn : n ≤ 12) :
    landedTo t V' r n = landedTo t V r n := by
  unfold landedTo
  refine List.flatMap_congr fun e he => ?_
  rw [List.mem_range'] at he
  refine List.map_congr_left fun j hj => landedAt_agree ht r hV (by omega) (by omega) hn (List.mem_range.1 hj)
end Refine.MoulinMajorityFull.Packed
