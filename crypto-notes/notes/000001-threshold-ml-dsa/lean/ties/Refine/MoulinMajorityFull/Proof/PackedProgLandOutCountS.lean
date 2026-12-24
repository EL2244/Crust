import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedProgReadyKind
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.PackedShow
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
open MoulinMajority.Packed
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem sideSum_snoc (k d : ℕ) (l : List (Kind × ℕ)) (y : Kind × ℕ) :
    sideSum k d (l ++ [y]) = sideSum k d l + if sideOf y.1 = d then replyOf k y.1 else 0 := by
  unfold sideSum
  rw [List.filter_append, List.map_append, List.sum_append]
  by_cases h : sideOf y.1 = d <;> simp [h]

theorem sideSum_take_succ (r : Broadcast G) {n j : ℕ} (hj : j < openedIn t n) :
    sideSum t.slots 0 ((opensIn t r n).take (j + 1)) = sideSum t.slots 0 ((opensIn t r n).take j) +
      if sideOf (kindAt t r n j) = 0 then replyOf t.slots (kindAt t r n j) else 0 := by
  have hl : j < (opensIn t r n).length := by simp [opensIn]; exact hj
  rw [List.take_succ, List.getElem?_eq_getElem hl, Option.toList_some, sideSum_snoc]
  simp [opensIn]

theorem sideSum_plain (ht : Ok t) (r : Broadcast G) {n : ℕ} (h4 : 4 ≤ n) (h10 : n ≤ 10) :
    ∀ j0 ≤ openedIn t n, sideSum t.slots 0 ((opensIn t r n).take j0) = j0 - if n = 6 then min j0 (polysPerVector t) else 0 := by
  intro j0 hj0
  induction j0 with
  | zero => simp [sideSum]
  | succ j ih =>
    rw [sideSum_take_succ r (by omega), ih (by omega),
      kindAt_eq ht r (by omega) (by omega) (by omega)]
    unfold kindOf
    by_cases h6 : n = 6
    · subst h6
      by_cases hB : j < polysPerVector t
      · simp [hB, sideOf]; omega
      · simp [hB, sideOf, replyOf]; omega
    · rw [if_neg h6, if_neg h6]
      by_cases h5 : n = 5 ∧ j < polysPerVector t
      · simp [h5, sideOf, replyOf]
      · simp [h5, h6, sideOf, replyOf, show n ≠ 3 by omega, show n ≠ 11 by omega]
end Refine.MoulinMajorityFull.Packed
