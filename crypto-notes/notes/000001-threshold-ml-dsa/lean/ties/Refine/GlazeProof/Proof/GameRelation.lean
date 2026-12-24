import Refine.GlazeProof.Proof.GameLaws
import Glaze.Game.Argument.Main
/-! # The constraints are the rules and laws of the game -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Setting}

/-- Parallel constraint i. -/
def parallelAt (i : ℕ) (v : ℕ → F) : F :=
  if i < 68 then isDigit (v i) else if i < 97 then isDigit (v (i + 9))
  else if i < 101 then v (i + 9) * (v (i + 9) - 1) else v (i + 9) * (1 - v (i + 7))
theorem parallels_eq : parallels = (List.range 103).map parallelAt := by rfl
theorem rule_eq (r : Fin 146) (row : ℕ → F) : rule (S := Score) r (fun r => row r) =
    if r.val < 68 then parallelAt r row else if 77 ≤ r.val ∧ r.val < 112 then parallelAt (r - 9) row else 0 := by
  unfold rule parallelAt isDigit
  by_cases h1 : r.val < 68
  · simp only [h1, true_or, if_true]
  by_cases h2 : 77 ≤ r.val ∧ r.val < 112
  · have e : r.val - 9 + 9 = r.val := by omega
    rw [if_neg h1, if_pos h2, if_neg (show ¬ r.val - 9 < 68 by omega), e]
    by_cases h3 : r.val < 106
    · rw [if_pos (.inr ⟨h2.1, h3⟩), if_pos (by omega)]
    by_cases h4 : r.val < 110
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    · have v : (r - 2).val = r.val - 9 + 7 := by
        rw [Fin.val_sub, show ((2 : Fin 146) : ℕ) = 2 from rfl]; omega
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), ← v]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2]
theorem combine_range' (γ : List F) (n : ℕ) (h : n ≤ γ.length) (f : ℕ → F) :
    combine γ ((List.range n).map f) = ∑ i ∈ range n, γ.getD i 0 * f i := by
  rw [combine, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  congr 1
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have : i < n := by simpa using h2
  simp [List.getElem?_eq_getElem (show i < γ.length by omega)]

theorem mix_rules (γ : List F) (h : γ.length = 762) (row : ℕ → F) :
    (mixOf γ).rules (S := Score) (fun r => row r) = combine γ (parallels.map (· row)) := by
  let f : ℕ → F := fun r => if r < 68 then γ.getD r 0 * parallelAt r row
    else if 77 ≤ r ∧ r < 112 then γ.getD (r - 9) 0 * parallelAt (r - 9) row else 0
  have e : (mixOf γ).rules (S := Score) (fun r => row r) = ∑ r ∈ range 146, f r := by
    rw [← Fin.sum_univ_eq_sum_range f]
    refine sum_congr rfl fun r _ => ?_
    simp only [rule_eq, mixOf, smul_eq_mul, f]
    split_ifs <;> simp
  rw [e, parallels_eq, List.map_map, combine_range' _ _ (by omega), show 146 = 68 + 9 + 35 + 34 from rfl,
    show 103 = 68 + 35 from rfl, sum_range_add, sum_range_add, sum_range_add, sum_range_add,
    sum_eq_zero (s := range 9) fun i hi => ?_, sum_eq_zero (s := range 34) fun i hi => ?_, add_zero, add_zero]
  · refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => if_pos (mem_range.1 hi)) (sum_congr rfl fun i hi => ?_)
    have := mem_range.1 hi
    simp only [f]
    rw [if_neg (by omega), if_pos (by omega), show 68 + 9 + i - 9 = 68 + i by omega]
    rfl
  · simp only [f]
    rw [if_neg (by omega), if_neg (by omega)]
  · have := mem_range.1 hi
    simp only [f]
    rw [if_neg (by omega), if_neg (by omega)]
theorem mix_targets (γ : List F) (h : γ.length = 762) (K : Naming Γ) (b s d x) :
    -((mixOf γ).laws Γ.ρ s).coeff 0 = combine (γ.drop 103) ((globals (inputOf K b s d x)).map (·.target)) := by
  rw [globals_eq, List.map_map, combine_laws γ h, Mix.laws, MvPolynomial.coeff_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [MvPolynomial.coeff_smul, (law_is K b s d x l).2, smul_eq_mul, mul_neg, neg_neg]
  rfl
theorem mix_spread (γ : List F) (h : γ.length = 762) (K : Naming Γ) (b s d x) (wt row : ℕ → F) :
    spread (S := Score) ((mixOf γ).laws Γ.ρ s) (fun c => wt c) (fun r => row r) =
      combine (γ.drop 103) ((globals (inputOf K b s d x)).map (·.form ⟨wt, fun p => row p.1⟩)) := by
  rw [read_spread, globals_eq, List.map_map, combine_laws γ h, Mix.laws, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_smul, (law_is K b s d x l).1, smul_eq_mul]
  rfl

theorem sameRelation : SameRelation := by
  intro Γ K b s d x w
  refine and_congr ?_ ?_
  · rw [parallels_eq, List.forall_mem_map]
    constructor
    · intro h r c
      rw [show (fun r' => onSpots w (r', c)) = fun r' : Fin 146 => w (r', c) from rfl, rule_eq r fun r => w (r, c)]
      split_ifs
      exacts [h _ (List.mem_range.2 (by omega)) _ c.isLt, h _ (List.mem_range.2 (by omega)) _ c.isLt, rfl]
    · intro h i hi c hc
      have hi := List.mem_range.1 hi
      by_cases k : i < 68
      · have := (rule_eq ⟨i, by omega⟩ fun r => w (r, c)).symm.trans (h ⟨i, by omega⟩ ⟨c, hc⟩)
        rwa [if_pos k] at this
      · have := (rule_eq ⟨i + 9, by omega⟩ fun r => w (r, c)).symm.trans (h ⟨i + 9, by omega⟩ ⟨c, hc⟩)
        rwa [if_neg (by show ¬ i + 9 < 68; omega), if_pos (by show 77 ≤ i + 9 ∧ i + 9 < 112; omega)] at this
  · rw [globals_eq, List.forall_mem_map]
    have e (l : Law) : MvPolynomial.eval (onSpots w) (l.form Γ.ρ s) = 0 ↔
        (globalOf (inputOf K b s d x) l).form ⟨1, w⟩ = (globalOf (inputOf K b s d x) l).target := by
      rw [read_eval, (law_is K b s d x l).1, (law_is K b s d x l).2, ← sub_eq_add_neg, sub_eq_zero]
    exact ⟨fun h l => (e l).2 (h l (mem_lawList l)), fun h l _ => (e l).1 (h l)⟩
theorem proved : Proved := by
  intro Γ K b c d x w hρ tame hw hm
  have hc : ∀ y ∈ List.ofFn c.c, -1 ≤ y ∧ y ≤ 1 := by
    have := hw.2.2.2.2.1
    simp only [inputOf, FullClaim.shown] at this
    exact this
  exact (lifts Γ c hρ tame fun k => abs_le.2 (hc _ (List.mem_ofFn.2 ⟨k, rfl⟩))).1 _ ((sameRelation Γ K b _ d x w).1 hm)

end Refine.Glaze.Argument
