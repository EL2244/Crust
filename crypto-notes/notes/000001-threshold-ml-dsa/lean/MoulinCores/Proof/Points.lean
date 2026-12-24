import MoulinCores.Statement.Test

/-! # Weighted points are affine in the value -/
noncomputable section
namespace MoulinCores
open Finset Polynomial

namespace Nodes
variable {R ι : Type} [CommRing R]

/-- A polynomial of degree under the number of nodes that vanishes at nodes with unit differences is zero. -/
theorem zero_of_nodes (pos : ι → R) (s : Finset ι) (hu : ∀ l ∈ s, ∀ l' ∈ s, l ≠ l' → IsUnit (pos l - pos l')) :
    ∀ F : R[X], F.degree < #s → (∀ l ∈ s, F.eval (pos l) = 0) → F = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro F hF _; simpa using hF
  | insert a s ha ih =>
    intro F hF h0
    have e : (X - C (pos a)) * (F /ₘ (X - C (pos a))) = F := mul_divByMonic_eq_iff_isRoot.2 (h0 a (mem_insert_self ..))
    have hG : F /ₘ (X - C (pos a)) = 0 := by
      refine ih (fun l hl l' hl' => hu l (mem_insert_of_mem hl) l' (mem_insert_of_mem hl')) _ ?_ fun l hl => ?_
      · by_cases hz : F /ₘ (X - C (pos a)) = 0
        · rw [hz, degree_zero]; exact WithBot.bot_lt_coe _
        · haveI : Nontrivial R := nontrivial_of_ne _ _ hz |> fun (h : Nontrivial R[X]) => Polynomial.nontrivial_iff.1 h
          have hd := congrArg degree e
          rw [mul_comm, (monic_X_sub_C _).degree_mul, degree_X_sub_C, degree_eq_natDegree hz] at hd
          rw [← hd, card_insert_of_notMem ha] at hF
          rw [degree_eq_natDegree hz]
          exact_mod_cast (by exact_mod_cast hF : (F /ₘ (X - C (pos a))).natDegree + 1 < #s + 1) |> Nat.lt_of_succ_lt_succ
      · have h1 := h0 l (mem_insert_of_mem hl)
        rw [← e, eval_mul, eval_sub, eval_X, eval_C] at h1
        have hne : l ≠ a := fun h => ha (h ▸ hl)
        exact (hu l (mem_insert_of_mem hl) a (mem_insert_self ..) hne).mul_right_eq_zero.1 h1
    rw [← e, hG, mul_zero]

/-- The polynomial with the value 1 at 0 and zeros at nodes that are units. -/
theorem exists_hidden (pos : ι → R) (s : Finset ι) (hu : ∀ l ∈ s, IsUnit (pos l)) :
    ∃ φ : R[X], φ.natDegree ≤ #s ∧ φ.eval 0 = 1 ∧ ∀ l ∈ s, φ.eval (pos l) = 0 := by
  classical
  refine ⟨∏ l ∈ s, (1 - C (Ring.inverse (pos l)) * X), ?_, ?_, fun l hl => ?_⟩
  · refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans_eq (by simp))
    compute_degree
  · simp [eval_prod]
  · rw [eval_prod]
    refine prod_eq_zero hl ?_
    simp [Ring.inverse_mul_cancel _ (hu l hl)]
end Nodes
open Nodes

theorem points : Points := by
  intro V R ι _ _ _ pr pos L named f S C C' h1 hC hf hu hL
  classical
  obtain ⟨φ, hφd, hφ0, hφ⟩ := exists_hidden pos C' fun l hl => (hu l hl).1
  rw [hf] at hφd
  have lin (x : V) (r : R) : pr (algebraMap V R x * r) = pr r * x := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have total : ∑ j ∈ S \ C, pr (L j * φ.eval (pos j)) = 1 := by
    rw [← h1, ← hφ0, ← hL φ hφd, map_sum]
    refine sum_subset_zero_on_sdiff (fun j hj => (by simpa using hj : j ∈ S ∧ j ∉ C).1) (fun j hj => ?_) fun _ _ => rfl
    have hj : j ∈ C := by
      by_contra hn
      simp [hn] at hj
    rw [hφ j (hC hj), mul_zero, map_zero]
  by_cases hex : ∃ (x : V) (F : Polynomial R), F.natDegree ≤ f ∧ F.eval 0 = algebraMap V R x ∧ ∀ l ∈ C', F.eval (pos l) = named l
  · obtain ⟨x₀, F₀, hd₀, h₀, hn₀⟩ := hex
    refine ⟨fun j => pr (L j * φ.eval (pos j)), fun j => pr (L j * F₀.eval (pos j)) - pr (L j * φ.eval (pos j)) * x₀, total,
      fun x F hd h0 hn j _ => ?_⟩
    have hz : F - F₀ - Polynomial.C (algebraMap V R (x - x₀)) * φ = 0 := by
      refine zero_of_nodes (fun o : Option ι => o.elim 0 pos) (insertNone C') ?_ _ ?_ ?_
      · rintro (_ | l) hl (_ | l') hl' hne
        · exact absurd rfl hne
        · simpa using (hu l' (by simpa using hl')).1
        · simpa using (hu l (by simpa using hl)).1
        · exact (hu l (by simpa using hl)).2 l' (by simpa using hl') fun e => hne (congrArg some e)
      · rw [card_insertNone, hf]
        refine degree_le_natDegree.trans_lt ?_
        have : (F - F₀ - Polynomial.C (algebraMap V R (x - x₀)) * φ).natDegree ≤ f :=
          (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le hd hd₀))
            ((natDegree_C_mul_le _ _).trans hφd))
        exact_mod_cast Nat.lt_succ_of_le this
      · rintro (_ | l) hl
        · simp [h0, h₀, hφ0]
        · have hl : l ∈ C' := by simpa using hl
          simp [hn l hl, hn₀ l hl, hφ l hl]
    have e : F = F₀ + Polynomial.C (algebraMap V R (x - x₀)) * φ := by linear_combination hz
    rw [e, eval_add, eval_mul, eval_C, mul_add, map_add, mul_left_comm, lin]
    ring
  · exact ⟨fun j => pr (L j * φ.eval (pos j)), 0, total, fun x F hd h0 hn => absurd ⟨x, F, hd, h0, hn⟩ hex⟩

end MoulinCores
