import Ml87.Pingo.Proof.Core.Hosts
import Ml87.Pingo.Proof.Core.Cells
-- A copy of `Ml87.Glaze.JointTest.Proof.Steering` with the bits of a cell free, cut to what reads the rules.
/-! # Facts on steering -/
noncomputable section
/-- The cells have 9 to 11 bits. -/
class Ml87.Pingo.Test.Sized (T : Ml87.Pingo.Test) : Prop where (lo : 9 ≤ T.bits) (hi : T.bits ≤ 11)
namespace Ml87.Pingo.Proof
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Ml87.Pingo.Test _root_.JointTest.Units
open _root_.JointTest.Proof hiding high_injective high_rare pick_fit pick_none pick_first inside_cells inside_low fixed_picking picked_some picked_none cellsUniform card_cell cells_uniform cell_high
open Finset hiding image
open scoped ENNReal
variable {b : ℕ} (R : Rules b) (p : Public)
theorem high_injective (x : Pad b) : Injective (R.high p x) := by
  intro j j' e
  have m (j : Fin 64) (n : Fin 6) : ((R.move p x j (R.near p x n) : ℤ) : ZMod 16) ≠ 0 ↔ j.val.testBit n := by
    have a : (∃ n', R.near p x n' = R.near p x n ∧ j.val.testBit n') ↔ j.val.testBit n :=
      ⟨fun ⟨n', e, b⟩ => (R.near p x).injective e ▸ b, fun b => ⟨n, rfl, b⟩⟩
    rw [Rules.move, ← a]
    split_ifs with c d
    · exact iff_of_true (by decide) c
    · exact iff_of_true (by decide) c
    · exact iff_of_false (by decide) c
  refine Fin.ext (Nat.eq_of_testBit_eq fun n => ?_)
  by_cases hn : n < 6
  · have := add_left_cancel (congrFun e (R.near p x ⟨n, hn⟩))
    rw [Bool.eq_iff_iff, ← m j ⟨n, hn⟩, ← m j' ⟨n, hn⟩, this]
  · have l (j : Fin 64) : j.val < 2 ^ n := j.2.trans_le (Nat.pow_le_pow_right (n := 2) (i := 6) two_pos (by omega))
    rw [Nat.testBit_lt_two_pow (l j), Nat.testBit_lt_two_pow (l j')]
theorem pick_fit {x : Pad b} {c : Fin 64 → Chal} {j : Fin 64} (h : R.pick p x c = some j) : Fit (c j) := by
  have : j ∈ (List.finRange 64).filter fun j => decide (Fit (c j)) := by
    simp only [Rules.pick] at h
    split_ifs at h
    · exact List.mem_of_mem_head? h
    · exact List.argmin_mem h
  exact of_decide_eq_true (List.mem_filter.1 this).2
theorem pick_none {x : Pad b} {c : Fin 64 → Chal} : R.pick p x c = none ↔ ∀ j, ¬ Fit (c j) := by
  have : ((List.finRange 64).filter fun j => decide (Fit (c j))) = [] ↔ ∀ j, ¬ Fit (c j) := by
    simp only [List.filter_eq_nil_iff, List.mem_finRange, decide_eq_true_eq, forall_const]
  simp only [Rules.pick]
  split_ifs
  · rw [List.head?_eq_none_iff, this]
  · rw [List.argmin_eq_none, this]
theorem pick_first {x : Pad b} {c : Fin 64 → Chal} (hx : (x 0).val % 16 = 0) (hc : Fit (c 0)) : R.pick p x c = some 0 := by
  simp only [Rules.pick]
  rw [if_pos hx, List.finRange_succ, List.filter_cons_of_pos (by simpa using hc), List.head?_cons]
section Sized
variable {T : Test} [s : T.Sized]
theorem high_rare (R : Rules T.bits) (p : Public) (w : High) :
    mean (Common.unif (Pad T.bits)) (fun x => ind (∃ j, R.high p x j = w)) ≤ 1 / 2 ^ 8000 := high_rare' s.lo s.hi R p w
/-- The opened sum is uniform for every shift. -/
theorem inside_cells (shift : Pad T.bits) : inside.map (fun w => cells T.bits w + shift) = Common.unif (Pad T.bits) := by
  rw [← unif_map_equiv (Equiv.addRight shift), ← (cellsUniform _ (s.hi.trans (by norm_num))).2.2, PMF.map_comp]
  rfl
/-- The four low bits of the first cell are zero for one in sixteen images. -/
theorem inside_low (shift : Pad T.bits) : mean inside (fun w => ind (((cells T.bits w + shift) 0).val % 16 = 0)) = 1 / 16 := by
  rw [← mean_map inside (fun w => cells T.bits w + shift) fun x => ind ((x 0).val % 16 = 0), inside_cells,
    mean_unif_place 0 fun a : ZMod (2 ^ T.bits) => ind (a.val % 16 = 0), mean_ind,
    unif_event _ {a : ZMod (2 ^ T.bits) | a.val % 16 = 0} fun a => by simp only [mem_filter, mem_univ, true_and], ZMod.card,
    ← div_eq_mul_inv, ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by positivity) (ENNReal.natCast_ne_top _)]
  have c : ∀ b, 9 ≤ b → b ≤ 11 → 16 * #{a : ZMod (2 ^ b) | a.val % 16 = 0} = 2 ^ b * 1 := fun b l h => by
    interval_cases b <;> decide +kernel
  exact_mod_cast c _ s.lo s.hi
end Sized
variable (T : Test) (ball : Dig → Out)
theorem fixed_picking {A} : fixed ball (T.picking A p) =
    (Common.unif (Pad T.bits)).bind fun x => (Common.unif (Fin 64 → Out)).map fun y => (T.picked ball A p x y, y) := by
  refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun y => ?_))
  refine (fixed_seq ball (challenges call y) _).trans ?_
  rw [fixed_challenges]
  exact PMF.pure_bind ..
theorem picked_some {A x y} {c : Dig × Chal} (h : T.picked ball A p x y = some c) : c.2 = sampleInBall (ball c.1) ∧ Fit c.2 := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  have := pick_fit (T.rules A) p hj
  exact ⟨by simp only [chals], by simp only [this]⟩
theorem picked_none {A x y} : T.picked ball A p x y = none ↔ ∀ j, ¬ Fit (chals ball y j) :=
  Option.map_eq_none_iff.trans (pick_none _ _)
end Ml87.Pingo.Proof
