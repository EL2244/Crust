import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorSumsIdx
import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorSumsList
import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorSumsVals
import Refine.MoulinMajorityFull.Proof.PackedDealSum
open Common Moulin MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
variable {G : Setup} (t : MoulinMajority.Task G)

theorem sums_vals_p (ht : Ok t) (B : Party G → Message G) (e : Bool) {p : ℕ} (hp : p < (holders t e).length)
    (tv : List Fp) (htv : tv = (toldValues t (fun i => some (B i)) (e, false, (count t e).1)).map (·.1)) :
    (openD ((holders t e).map G.point) (degree t e) (dealingsN (Packed.width t) (count t e).1)
        (G.point ((holders t e)[p]))).flatMap (fun g => (List.range (servedN (Packed.width t) (count t e).1 g)).map fun r =>
      ∑ i ∈ Finset.range (sPts t).length, (((sPts t).getD i 0 : ℕ) : ZMod Moulin.P) ^ r *
        (if G.point ((holders t e)[p]) ∈ toldN ((holders t e).map G.point) (degree t e) ((sPts t).getD i 0) g then
          tv.getD ((startsN (sPts t) ((holders t e).map G.point) (degree t e) (dealingsN (Packed.width t) (count t e).1)).getD
            ((((holders t e).map G.point).length + 1) * i + ((holders t e).map G.point).idxOf (G.point ((holders t e)[p]))) 0 +
            ((List.range g).filter fun g' => decide (G.point ((holders t e)[p]) ∈
              toldN ((holders t e).map G.point) (degree t e) ((sPts t).getD i 0) g')).length) 0 else 0)) =
    (gotAt t ((holders t e)[p]) 2 (e, false, (count t e).1)).map fun n =>
      (outputs t (fun i => heard t B i e ((holders t e)[p])) n).1 := by
  have hw := width_pos ht
  have hD : dealingsN (Packed.width t) (count t e).1 = ceilDiv (count t e).1 (Packed.width t) := dealingsN_pos hw _
  have hsl : (sPts t).length = t.partyList.length := by simp [sPts, holders, Task.partyList]
  have hjo : (holders t e)[p] ∈ t.parties := seats_sub e (List.mem_toFinset.2 (List.getElem_mem hp))
  have hlen0 : 0 < t.partyList.length := List.length_pos_of_mem ((Finset.mem_sort _).2 hjo : (holders t e)[p] ∈ t.partyList)
  have hg0 : (gotAt t ((holders t e)[p]) 2 (e, false, (count t e).1)) = (List.range (count t e).1).filter
      fun n => decide ((holders t e)[p] ∈ openParties t e (n / Packed.width t)) := by simp [gotAt]
  rw [hg0, filter_div_enum hw (fun g => (holders t e)[p] ∈ openParties t e g), openD_eq t ht e hp, hD, List.map_flatMap]
  apply List.flatMap_congr
  intro g hg
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hg
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  have hrw : r < Packed.width t := (List.mem_range.1 hr).trans_le (servedN_le _ _ _)
  simp only [Function.comp]
  rw [outputs_fst, list_sum_index t.partyList (t.partyList[0]'hlen0), ← hsl]
  have e1 : (g * Packed.width t + r) % Packed.width t = r := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrw]
  have e2 : (g * Packed.width t + r) / Packed.width t = g := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hrw, zero_add]
  rw [e1, e2]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a < t.partyList.length := by rw [← hsl]; exact Finset.mem_range.1 ha
  have hpt : (sPts t).getD a 0 = G.point (t.partyList[a]) := by
    rw [List.getD_eq_getElem _ _ (by omega)]; simp [sPts, holders, Task.partyList]
  have hio : t.partyList[a] ∈ t.parties := (Finset.mem_sort _).1 (List.getElem_mem ha')
  rw [List.getD_eq_getElem _ _ ha', hpt]
  congr 1
  · simp only [toldN_mem t ht e hio hjo, coordinatorIdxOf_point t ht e hp]
    unfold heard
    simp only [mem_toldAt, List.getElem_mem hp, true_and, hg.1]
    by_cases htd : (holders t e)[p] ∈ toldParties t e (t.partyList[a]) g
    · rw [if_pos htd, if_pos htd]
      have hf : ((List.range g).filter fun g' => decide (G.point ((holders t e)[p]) ∈
          toldN ((holders t e).map G.point) (degree t e) (G.point (t.partyList[a])) g')) =
          (List.range g).filter fun g' => decide ((holders t e)[p] ∈ toldParties t e (t.partyList[a]) g') := by
        apply List.filter_congr; intro g' _; simp only [decide_eq_decide]; exact toldN_mem t ht e hio hjo g'
      try rw [hf]
      rw [htv]
      try rw [List.getD_eq_getElem?_getD]
      rw [List.getElem?_map]
      rw [toldValues_at t ht B (e, false, (count t e).1) ha' hp hg.1 htd]
      rfl
    · rw [if_neg htd, if_neg htd]
theorem sums_vals_q (ht : Ok t) (B : Party G → Message G) (e : Bool) {p : ℕ} (hp : p < (holders t e).length)
    (tv : List Fq) (htv : tv = (toldValues t (fun i => some (B i)) (e, true, (count t e).2)).map (·.2)) :
    (openD ((holders t e).map G.point) (degree t e) (dealingsN (Packed.width t) (count t e).2)
        (G.point ((holders t e)[p]))).flatMap (fun g => (List.range (servedN (Packed.width t) (count t e).2 g)).map fun r =>
      ∑ i ∈ Finset.range (sPts t).length, (((sPts t).getD i 0 : ℕ) : ZMod q) ^ r *
        (if G.point ((holders t e)[p]) ∈ toldN ((holders t e).map G.point) (degree t e) ((sPts t).getD i 0) g then
          tv.getD ((startsN (sPts t) ((holders t e).map G.point) (degree t e) (dealingsN (Packed.width t) (count t e).2)).getD
            ((((holders t e).map G.point).length + 1) * i + ((holders t e).map G.point).idxOf (G.point ((holders t e)[p]))) 0 +
            ((List.range g).filter fun g' => decide (G.point ((holders t e)[p]) ∈
              toldN ((holders t e).map G.point) (degree t e) ((sPts t).getD i 0) g')).length) 0 else 0)) =
    (gotAt t ((holders t e)[p]) 2 (e, true, (count t e).2)).map fun n =>
      (outputs t (fun i => heard t B i e ((holders t e)[p])) n).2 := by
  have hw := width_pos ht
  have hD : dealingsN (Packed.width t) (count t e).2 = ceilDiv (count t e).2 (Packed.width t) := dealingsN_pos hw _
  have hsl : (sPts t).length = t.partyList.length := by simp [sPts, holders, Task.partyList]
  have hjo : (holders t e)[p] ∈ t.parties := seats_sub e (List.mem_toFinset.2 (List.getElem_mem hp))
  have hlen0 : 0 < t.partyList.length := List.length_pos_of_mem ((Finset.mem_sort _).2 hjo : (holders t e)[p] ∈ t.partyList)
  have hg0 : (gotAt t ((holders t e)[p]) 2 (e, true, (count t e).2)) = (List.range (count t e).2).filter
      fun n => decide ((holders t e)[p] ∈ openParties t e (n / Packed.width t)) := by simp [gotAt]
  rw [hg0, filter_div_enum hw (fun g => (holders t e)[p] ∈ openParties t e g), openD_eq t ht e hp, hD, List.map_flatMap]
  apply List.flatMap_congr
  intro g hg
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hg
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  have hrw : r < Packed.width t := (List.mem_range.1 hr).trans_le (servedN_le _ _ _)
  simp only [Function.comp]
  rw [outputs_snd, list_sum_index t.partyList (t.partyList[0]'hlen0), ← hsl]
  have e1 : (g * Packed.width t + r) % Packed.width t = r := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrw]
  have e2 : (g * Packed.width t + r) / Packed.width t = g := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hrw, zero_add]
  rw [e1, e2]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a < t.partyList.length := by rw [← hsl]; exact Finset.mem_range.1 ha
  have hpt : (sPts t).getD a 0 = G.point (t.partyList[a]) := by
    rw [List.getD_eq_getElem _ _ (by omega)]; simp [sPts, holders, Task.partyList]
  have hio : t.partyList[a] ∈ t.parties := (Finset.mem_sort _).1 (List.getElem_mem ha')
  rw [List.getD_eq_getElem _ _ ha', hpt]
  congr 1
  · simp only [toldN_mem t ht e hio hjo, coordinatorIdxOf_point t ht e hp]
    unfold heard
    simp only [mem_toldAt, List.getElem_mem hp, true_and, hg.1]
    by_cases htd : (holders t e)[p] ∈ toldParties t e (t.partyList[a]) g
    · rw [if_pos htd, if_pos htd]
      have hf : ((List.range g).filter fun g' => decide (G.point ((holders t e)[p]) ∈
          toldN ((holders t e).map G.point) (degree t e) (G.point (t.partyList[a])) g')) =
          (List.range g).filter fun g' => decide ((holders t e)[p] ∈ toldParties t e (t.partyList[a]) g') := by
        apply List.filter_congr; intro g' _; simp only [decide_eq_decide]; exact toldN_mem t ht e hio hjo g'
      try rw [hf]
      rw [htv]
      try rw [List.getD_eq_getElem?_getD]
      rw [List.getElem?_map]
      rw [toldValues_at t ht B (e, true, (count t e).2) ha' hp hg.1 htd]
      rfl
    · rw [if_neg htd, if_neg htd]
end Refine.MoulinMajorityFull.Packed
