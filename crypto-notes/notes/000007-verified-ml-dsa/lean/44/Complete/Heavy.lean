import Complete.Defs
import Complete.Tail
import Complete.Closed
import Signer.LawsKey
/-! The low part of a uniform t is rarely large, and a stream of ExpandS rarely runs out. -/
namespace MlDsa.Complete
open Skel Skel.Dist Classical
open Problems (flatT draws unifNat tab)
open Signer.Sd.Lw (acc nibs law_nibs halves_eq acc_lo acc_hi)
set_option maxRecDepth 100000

theorem squares_low (v : Nat → Nat) {o n : Nat} (h : o + n ≤ 1024) :
    squares (low fun k => ((tab 1024 fun n => (FinSum.nat (v n) : Modular.Fq)).getD k 0).val) o n =
      ((List.range n).map fun j => (Rounding.power2Round (v (o + j) % 8380417 : Nat)).2.natAbs ^ 2).sum := by
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  rw [low, Problems.PF.tab_getD _ _ (by have := List.mem_range.1 hj; omega)]
  rfl
theorem low_le (t : Nat → Int) (n : Nat) : (low t n).natAbs ≤ 4096 := by
  have := Rounding.power2Round_spec (t n)
  unfold low; omega
attribute [local irreducible] draws unifNat squares low tab
theorem row_mean : ((8192 * 1023 + 1 : Nat) : Rat)⁻¹ * ((1023 : Nat) * ((((List.range 8192).map fun a =>
    above 1049100 (2 ^ 20) 19046099220295430681 (2 ^ 64) (2 ^ 48) (mag a ^ 2 / 4096)).sum : Nat) / (2 ^ 48 : Nat)) + (1 + 524 / 2 ^ 20 : Rat) ^ (mag 0 ^ 2 / 4096)) ≤ 2423104724 / 10 ^ 9 := by decide +kernel
theorem heavy : Heavy := by
  have a := squares_tail (b := 1 + 257 / 2 ^ 20) (p := 1048833) (R := 18738345674430934063) (ρ := 768028464181832 / 2 ^ 48)
    (m := 1464858993 / 10 ^ 9) (g := 4096) (N := 1024) (o := 0) (n := 1024) (C := cap)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  have m := fun i (hi : i < 4) => squares_tail (b := 1 + 524 / 2 ^ 20) (p := 1049100) (R := 19046099220295430681) (ρ := 2178533632070204 / 2 ^ 48)
    (m := 2423104724 / 10 ^ 9) (g := 4096) (N := 1024) (o := 256 * i)
    (n := 256) (C := rowCap) (by decide) (by decide +kernel) (by omega) row_mean
  simp only [← squares_low _ (show 0 + 1024 ≤ 1024 by decide)] at a
  rw [Heavy, flatT, Pr, E_map]
  refine Rat.le_trans (E_mono _ (g := fun v => ind (decide (cap < squares (low fun k => ((tab 1024 fun n => (FinSum.nat (v n) : Modular.Fq)).getD k 0).val) 0 1024)) +
    lsum (List.range 4) fun i => ind (decide (rowCap <
      squares (low fun k => ((tab 1024 fun n => (FinSum.nat (v n) : Modular.Fq)).getD k 0).val) (256 * i) 256))) fun v => ?_) ?_
  · generalize (fun k => (((tab 1024 fun n => (FinSum.nat (v n) : Modular.Fq)).getD k 0).val : Int)) = t
    have n := lsum_nonneg (u := List.range 4) (f := fun i => ind (decide (rowCap < squares (low t) (256 * i) 256))) fun _ _ => ind_nonneg _
    by_cases c : cap < squares (low t) 0 1024
    · have := ind_le_one (decide (¬ Small (low t)))
      rw [decide_eq_true c, ind_true]; grind
    by_cases r : ∃ i, i < 4 ∧ rowCap < squares (low t) (256 * i) 256
    · obtain ⟨i, hi, r⟩ := r
      have x := le_lsum_of_mem (u := List.range 4) (f := fun i => ind (decide (rowCap < squares (low t) (256 * i) 256)))
        (fun _ _ => ind_nonneg _) (List.mem_range.2 hi)
      have := ind_le_one (decide (¬ Small (low t)))
      have := ind_nonneg (decide (cap < squares (low t) 0 1024))
      simp only [decide_eq_true r, ind_true] at x; grind
    · rw [decide_eq_false (p := ¬ Small _) fun h => h ⟨fun n _ => low_le t n, Nat.le_of_not_lt c,
        fun i hi => Nat.le_of_not_lt fun x => r ⟨i, hi, x⟩⟩, decide_eq_false c, ind_false, Rat.zero_add]
      exact n
  · rw [E_add, E_lsum]
    refine Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.2 a) (Rat.add_le_add_left.2 (lsum_le fun i hi => ?_))) (?_ : _ + lsum (List.range 4) (fun _ =>
      (2423104724 / 10 ^ 9 : Rat) ^ 256 / ((2178533632070204 / 2 ^ 48) ^ ((rowCap / 4096 - 256) / 4096) * (1 + 524 / 2 ^ 20) ^ ((rowCap / 4096 - 256) % 4096))) ≤ _)
    · have hi := List.mem_range.1 hi
      simp only [squares_low _ (show 256 * i + 256 ≤ 1024 by omega)]
      exact m i hi
    · decide +kernel

theorem length_acc (l : List Nat) : (acc l).length = (l.map fun z => if z < 15 then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    by_cases h : z < 15
    · rw [acc_lo h, List.map_cons, List.sum_cons, if_pos h, List.length_cons, ih, Nat.add_comm]
    · rw [acc_hi h, List.map_cons, List.sum_cons, if_neg h, ih, Nat.zero_add]
theorem dry : Dry := by
  unfold Dry
  simp only [halves_eq]
  refine Rat.le_trans (le_of_eq' (law_nibs 512 fun l => ind (decide ((acc l).length < 256)))) ?_
  refine Rat.le_trans (markov (b := 1 - 3 / 4) (f := fun z => if z < 15 then 1 else 0) (m := 19 / 64) (c := (1 - 3 / 4) ^ 255)
    (by decide +kernel) (by unfold unifNat; decide +kernel) _ (by decide +kernel) _ fun l _ h => ?_) (by decide +kernel)
  rw [← length_acc]
  exact pow_anti (by decide +kernel) (by decide +kernel) (Nat.le_of_lt_succ (of_decide_eq_true h))
end MlDsa.Complete
