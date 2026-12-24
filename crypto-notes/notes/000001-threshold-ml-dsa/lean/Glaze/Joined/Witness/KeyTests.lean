import Glaze.Joined.Statement.Met
import Glaze.Joined.Proof.Check.Main
/-! # A deal that passes all tests, the one on the length of the key too -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row
open Finset hiding image
variable {ρ : Row}

/-- The deal of `Proof/Check/Met`, with `u₀` of one entry in each part on a recentred class. -/
def centre (ρ : Row) : Pair := if ρ.α₀ = none then 0 else spike 2000 500
def witness' (ρ : Row) : Deal ρ := ⟨0, fun G => if G = ∅ then centre ρ else (witness ρ).estimate G⟩
theorem rest_same (S : Finset (Party ρ)) (i) :
    ((witness' ρ).heldBy i).share S i - ρ.cut S i ((witness' ρ).heldBy i).estimate = ((witness ρ).heldBy i).share S i - ρ.cut S i ((witness ρ).heldBy i).estimate := by
  have acc : ∑ G with i ∈ G ∧ #G < ρ.m, ρ.beta #S #G (#(G ∩ S) - 1) • ((witness' ρ).heldBy i).estimate G =
      ∑ G with i ∈ G ∧ #G < ρ.m, ρ.beta #S #G (#(G ∩ S) - 1) • ((witness ρ).heldBy i).estimate G := sum_congr rfl fun G hG => by
    have m := (mem_filter.1 hG).2.1
    simp [Deal.heldBy, witness', ne_empty_of_mem m]
  rw [Row.cut, Row.cut, acc]; rfl
theorem wide_full (ρ : Row) {v : ℚ → ℚ} (a : 0 < v ρ.width.1) (b : 0 < v ρ.width.2) (x : Pair) : x ∈ (Game.wide ρ v).support := by
  rw [PMF.mem_support_iff, Game.wide, Gauss.gauss₂_apply]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (Real.sqrt_pos.2 (by exact_mod_cast a)).ne' ..).ne')
    (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (Real.sqrt_pos.2 (by exact_mod_cast b)).ne' ..).ne')
theorem witness_mem' (g : ∃ a ∈ ρ.groups[0]?, 0 < ρ.variance ρ.width.1 a ∧ 0 < ρ.variance ρ.width.2 a)
    (z : ρ.α₀ ≠ none → 0 < ρ.var ∅ ρ.width.1 ∧ 0 < ρ.var ∅ ρ.width.2) : witness' ρ ∈ (deal ρ).support := by
  obtain ⟨s, hs, h⟩ := (PMF.mem_support_bind_iff ..).1 (witness_mem g)
  obtain ⟨e, he, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨rfl, rfl⟩ := Deal.mk.inj ((PMF.mem_support_pure_iff ..).1 h)
  refine (PMF.mem_support_bind_iff ..).2 ⟨0, hs, (PMF.mem_support_bind_iff ..).2 ⟨(witness' ρ).estimate, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  rw [PMF.mem_support_iff, indep_apply] at he ⊢
  refine prod_ne_zero_iff.2 fun G m => ?_
  by_cases e : G = ∅
  · subst e
    have n : ρ.noise ∅ = ρ.α₀ := if_pos rfl
    rw [n, show (witness' ρ).estimate ∅ = centre ρ by simp [witness'], centre]
    cases h : ρ.α₀ with
    | none => exact (PMF.mem_support_pure_iff ..).2 (if_pos rfl)
    | some a =>
      obtain ⟨v, v'⟩ := z (by simp [h])
      exact (PMF.mem_support_map_iff ..).2 ⟨_, wide_full ρ v v' (spike 2000 500), by simp⟩
  · rw [show (witness' ρ).estimate G = (witness ρ).estimate G from if_neg e]
    exact prod_ne_zero_iff.1 he G m
theorem widths : ∀ ρ ∈ rows, (ρ.α₀ ≠ none → 0 < ρ.m * ρ.variance ρ.width.1 (ρ.α₀.getD 0 / ρ.m) ∧ 0 < ρ.m * ρ.variance ρ.width.2 (ρ.α₀.getD 0 / ρ.m)) ∧
    ⌊1000 * ρ.width.1⌋ = 7200 ∧ ⌊1000 * ρ.width.2⌋ = 1475 := by decide +kernel
theorem recentred : ∀ L ∈ lines, (L.number ≠ 211 → L.α₀ ≠ none) ∧ ⌊1000 * L.width.1⌋ = 7200 := by decide +kernel
theorem keyTestsMet : KeyTestsMet := by
  refine ⟨fun ρ h L c heavy => ?_, fun L h ne d long z => ?_⟩
  · have n (r) := numbers _ (lineAt_mem h c r)
    have m : 1 < ρ.m := (n 0).2.2.2.2.1
    obtain ⟨v, w₁, w₂⟩ := widths ρ h
    refine ⟨_, sound_of h c (mul_inv_cancel₀ (ENNReal.toReal_pos (fun e => Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 e)
      (witness_mem' (ρ := ρ) (n 0).2.2.2.2.2 (by simpa [Row.var, Row.noise] using v)) ?_)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (((deal ρ).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
        ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))))).ne')⟩
    have s : (witness' ρ).secret = -centre ρ := by simp [Deal.secret, witness']
    have b (i) : (centre ρ).1 i ∈ Set.Icc 0 2000 := by unfold centre spike; split_ifs <;> simp [Pi.single_apply]; split_ifs <;> simp
    have b' (i) : (centre ρ).2 i ∈ Set.Icc 0 2000 := by unfold centre spike; split_ifs <;> simp [Pi.single_apply]; split_ifs <;> simp
    refine ⟨fun S r s _ i m' => ?_, ⟨fun S r s _ i m' => ?_, fun S r _ _ i _ => ?_, ?_, ?_⟩, fun z => ?_⟩
    · rw [rest_same, rest_witness m S r s m']; exact spike_passes (n r).1 (n r).2.1 (n r).2.2.1
    · rw [rest_same, rest_witness m S r s m']
      have := (n r).2.2.2.1
      rw [show (lineAt ρ r).T = ρ.T from rfl] at this
      simpa [Line.Long, spike, Pi.single_apply, show (lineAt ρ r).T = ρ.T from rfl] using this
    · simp [Deal.share, witness']
    · rw [s]; exact ⟨fun i => by have := b i; constructor <;> simp at * <;> omega, fun i => by have := b' i; constructor <;> simp at * <;> omega⟩
    · rw [show (witness' ρ).estimate ∅ = centre ρ by simp [witness']]
      exact ⟨fun i => by have := b i; constructor <;> simp at * <;> omega, fun i => by have := b' i; constructor <;> simp at * <;> omega⟩
    · rw [s, w₁, w₂, centre, if_neg z]; simp [spike, Pi.single_apply]
  · have := (long ((recentred L h).1 ne)).1
    rw [(recentred L h).2, z] at this
    simp at this

end Glaze.Game.Joined.Check
