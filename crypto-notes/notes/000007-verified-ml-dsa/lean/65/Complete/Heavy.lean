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

theorem squares_low (v : Nat → Nat) {o n : Nat} (h : o + n ≤ 1536) :
    squares (low fun k => ((tab 1536 fun n => (FinSum.nat (v n) : Modular.Fq)).getD k 0).val) o n =
      ((List.range n).map fun j => (Rounding.power2Round (v (o + j) % 8380417 : Nat)).2.natAbs ^ 2).sum := by
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  rw [low, Problems.PF.tab_getD _ _ (by have := List.mem_range.1 hj; omega)]
  rfl
theorem low_le (t : Nat → Int) (n : Nat) : (low t n).natAbs ≤ 4096 := by
  have := Rounding.power2Round_spec (t n)
  unfold low; omega
attribute [local irreducible] draws unifNat squares low tab
theorem heavy : Heavy := by
  have a := squares_tail (b := 1 + 254 / 2 ^ 20) (p := 1048830) (R := 18734915730646023308) (ρ := 759082828528074 / 2 ^ 48)
    (m := 1457516531 / 10 ^ 9) (g := 4096) (N := 1536) (o := 0) (n := 1536) (C := cap)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  rw [Heavy, flatT, Pr, E_map]
  refine Rat.le_trans (E_mono _ fun v => ?_) (Rat.le_trans a (by decide +kernel))
  dsimp only
  rw [← squares_low v (Nat.le_refl _)]
  refine le_of_eq' (congrArg ind (decide_eq_decide.2 ?_))
  exact ⟨fun h => Nat.lt_of_not_le fun c => h ⟨fun n _ => low_le _ n, c⟩, fun h c => Nat.not_le_of_lt h c.2⟩

theorem length_acc (l : List Nat) : (acc l).length = (l.map fun z => if z < 9 then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    by_cases h : z < 9
    · rw [acc_lo h, List.map_cons, List.sum_cons, if_pos h, List.length_cons, ih, Nat.add_comm]
    · rw [acc_hi h, List.map_cons, List.sum_cons, if_neg h, ih, Nat.zero_add]
theorem dry : Dry := by
  unfold Dry
  simp only [halves_eq]
  refine Rat.le_trans (le_of_eq' (law_nibs 512 fun l => ind (decide ((acc l).length < 256)))) ?_
  refine Rat.le_trans (markov (b := 1 - 3 / 4) (f := fun z => if z < 9 then 1 else 0) (m := 37 / 64) (c := (1 - 3 / 4) ^ 255)
    (by decide +kernel) (by unfold unifNat; decide +kernel) _ (by decide +kernel) _ fun l _ h => ?_) (by decide +kernel)
  rw [← length_acc]
  exact pow_anti (by decide +kernel) (by decide +kernel) (Nat.le_of_lt_succ (of_decide_eq_true h))
end MlDsa.Complete
