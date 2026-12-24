import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.StreamKept
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.Base
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Byte
open Moulin.Engine (nth)
open scoped ENNReal

theorem union_placed {N : ℕ} {X : Type} [Fintype X] [DecidableEq X] (Pl : Finset (Fin N)) (bad : Finset X) (R : ℕ)
    (E : Finset (Fin N → X)) (hE : ∀ U ∈ E, R ≤ #{i ∈ Pl | U i ∈ bad}) :
    #E ≤ (#Pl).choose R * (#bad ^ R * Fintype.card X ^ (N - R)) := by
  let t (S : Finset (Fin N)) (i : Fin N) : Finset X := if i ∈ S then bad else univ
  have sub : E ⊆ (powersetCard R Pl).biUnion fun S => Fintype.piFinset (t S) := by
    intro U hU
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (hE U hU)
    refine mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨fun i hi => (mem_filter.1 (hS hi)).1, hSc⟩,
      Fintype.mem_piFinset.2 fun i => ?_⟩
    show U i ∈ (if i ∈ S then bad else univ)
    split_ifs with hi
    · exact (mem_filter.1 (hS hi)).2
    · exact mem_univ _
  have cardS : ∀ S ∈ powersetCard R Pl, #(Fintype.piFinset (t S)) = #bad ^ R * Fintype.card X ^ (N - R) := by
    intro S hS
    have hSc := (mem_powersetCard.1 hS).2
    rw [Fintype.card_piFinset]
    have e : ∀ i, #(t S i) = if i ∈ S then #bad else Fintype.card X := fun i => by
      show #(if i ∈ S then bad else univ) = _
      split_ifs <;> simp
    simp only [e]
    rw [Finset.prod_ite, prod_const, prod_const]
    have h1 : (univ.filter fun i : Fin N => i ∈ S) = S := by ext i; simp
    have h2 : (univ.filter fun i : Fin N => ¬ i ∈ S) = Sᶜ := by ext i; simp
    simp only [h1, h2, card_compl, Fintype.card_fin, hSc]
  calc #E ≤ #((powersetCard R Pl).biUnion fun S => Fintype.piFinset (t S)) := card_le_card sub
    _ ≤ ∑ S ∈ powersetCard R Pl, #(Fintype.piFinset (t S)) := card_biUnion_le
    _ = (#Pl).choose R * (#bad ^ R * Fintype.card X ^ (N - R)) := by
      rw [sum_congr rfl cardS, sum_const, card_powersetCard, smul_eq_mul]

theorem unif_le {Y : Type} [Fintype Y] [Nonempty Y] (E : Set Y) [DecidablePred (· ∈ E)] (T : ℕ)
    (hT : #(univ.filter fun y => y ∈ E) * 2 ^ T ≤ Fintype.card Y) :
    (PMF.uniformOfFintype Y).toOuterMeasure E ≤ .ofReal (1 / 2 ^ T) := by
  have C0 : Fintype.card Y ≠ 0 := Fintype.card_ne_zero
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]
  generalize #(univ.filter fun y => y ∈ E) = a at hT ⊢
  generalize Fintype.card Y = C at hT C0 ⊢
  have key : (a : ℝ≥0∞) * 2 ^ T ≤ C := by exact_mod_cast hT
  have p0 : (2 : ℝ≥0∞) ^ T ≠ 0 := pow_ne_zero _ two_ne_zero
  have pt : (2 : ℝ≥0∞) ^ T ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have b0 : (C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 C0
  have bt : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have r : ENNReal.ofReal (1 / 2 ^ T) = 1 / 2 ^ T := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div]
  refine le_of_le_of_eq ?_ r.symm
  generalize (2 : ℝ≥0∞) ^ T = U at p0 pt key ⊢
  refine (ENNReal.div_le_iff b0 bt).2 ?_
  calc (a : ℝ≥0∞) = (a : ℝ≥0∞) * U / U := (ENNReal.mul_div_cancel_right p0 pt).symm
    _ ≤ (C : ℝ≥0∞) / U := ENNReal.div_le_div_right key _
    _ = 1 / U * (C : ℝ≥0∞) := by rw [ENNReal.div_eq_inv_mul, one_div]

theorem card_below (N n : ℕ) (h : n ≤ N) : #(univ.filter fun i : Fin N => i.val < n) = n := by
  have e : (univ.filter fun i : Fin N => i.val < n).map Fin.valEmbedding = range n := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map Fin.valEmbedding, e, card_range]

end Refine.MoulinMajorityFull
