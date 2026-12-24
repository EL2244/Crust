import LowerBounds.Reject.Rests.Statement
import LowerBounds.Reject.Rests.Proof.LongTables
import LowerBounds.Reject.Masked.Counts.Proof.BestSums
/-! # Some set has long rests -/
namespace LowerBounds.Reject.Rests
open Finset
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Counts.BestPart

namespace Long

/-- The test vector of signer `i` of the set `S`, at the coalition `J`. -/
def test (S : Finset (Fin 25)) (i : Fin 25) (J : Finset (Fin 25)) : ℝ := if i ∈ J then mu #(S \ J) else lam #(S \ J)

theorem sum_overlap (B : Finset (Fin 25)) (f : ℕ → ℝ) : ∑ J : Sets 25 (17 - 1), f #(J.1 ∩ B) =
    ∑ x ∈ range (#B + 1), ((#B).choose x : ℝ) * if x ≤ 16 then ((25 - #B).choose (16 - x) : ℝ) * f x else 0 := by
  have key := sum_two (disjoint_compl_right (a := B)) fun x y => if x + y = 16 then f x else 0
  rw [union_compl, powerset_univ, card_compl, Fintype.card_fin] at key
  rw [sum_sets (k := 17 - 1) fun J => f #(J ∩ B)]
  refine Eq.trans (sum_congr rfl fun J _ => ?_) (key.trans (sum_congr rfl fun x _ => congrArg _ (sum_pick _ _ _ fun _ => f x)))
  rw [← sdiff_eq_inter_compl, card_inter_add_card_sdiff]

theorem test_sum (J J' : Sets 25 (17 - 1)) :
    ∑ S : Sets 25 17, ∑ i ∈ S.1, test S.1 i J.1 * test S.1 i J'.1 = entry #(J.1 ∩ J'.1) := by
  obtain ⟨s1, s2, s3, -⟩ := sizes J.1 J'.1
  have hJ : #J.1 = 16 := J.2
  have hJ' : #J'.1 = 16 := J'.2
  rw [hJ] at s1 s3; rw [hJ'] at s2 s3
  have s4 : #(J.1ᶜ \ J'.1) = #(J.1 ∩ J'.1) - 7 := by omega
  have e : ∀ S : Finset (Fin 25), ∑ i ∈ S, test S i J.1 * test S i J'.1 =
      cell #(S ∩ (J.1 ∩ J'.1)) #(S ∩ (J.1 \ J'.1)) #(S ∩ (J'.1 \ J.1)) #(S ∩ (J.1ᶜ \ J'.1)) := fun S => by
    obtain ⟨c1, c2, c3⟩ := card_cells J.1 J'.1 S
    have t1 := card_sdiff_add_card_inter S J.1
    have t2 := card_sdiff_add_card_inter S J'.1
    have u1 : #(S ∩ (J'.1 \ J.1)) + #(S ∩ (J.1ᶜ \ J'.1)) = #(S \ J.1) := by omega
    have u2 : #(S ∩ (J.1 \ J'.1)) + #(S ∩ (J.1ᶜ \ J'.1)) = #(S \ J'.1) := by omega
    rw [cell, u1, u2]
    push_cast
    simp only [← nsmul_eq_mul, ← sum_const, ← sum_ite_mem, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ J.1 <;> by_cases h' : i ∈ J'.1 <;> simp [test, h, h']
  simp_rw [e]
  rw [sum_sets (k := 17) fun S =>
    (cell #(S ∩ (J.1 ∩ J'.1)) #(S ∩ (J.1 \ J'.1)) #(S ∩ (J'.1 \ J.1)) #(S ∩ (J.1ᶜ \ J'.1)) : ℝ)]
  have key := sum_four J.1 J'.1 fun x y z w => if x + y + z + w = 17 then (cell x y z w : ℝ) else 0
  rw [s1, s2, s4] at key
  refine Eq.trans (sum_congr rfl fun B _ => by rw [← (card_cells J.1 J'.1 B).2.2]) (key.trans ?_)
  unfold entry
  push_cast [ch_eq]
  exact sum_congr rfl fun x _ => congrArg _ (sum_congr rfl fun y _ => congrArg _ (sum_congr rfl fun z _ =>
    congrArg _ (sum_pick _ _ _ fun w => (cell x y z w : ℝ))))

theorem row_sum (J : Sets 25 (17 - 1)) : ∑ J' : Sets 25 (17 - 1), |(entry #(J'.1 ∩ J.1) : ℝ)| = rowSum := by
  rw [sum_overlap J.1 fun k => |(entry k : ℝ)|, show #J.1 = 16 from J.2, rowSum]
  push_cast [ch_eq]; rfl

theorem total_sum (S : Sets 25 17) : ∑ J : Sets 25 (17 - 1), (lam #(S.1 \ J.1) : ℝ) = total := by
  have e : ∀ J : Sets 25 (17 - 1), #(S.1 \ J.1) = 17 - #(J.1 ∩ S.1) := fun J => by
    have := card_sdiff_add_card_inter S.1 J.1
    rw [S.2, inter_comm] at this; omega
  simp_rw [e]
  rw [sum_overlap S.1 fun k => (lam (17 - k) : ℝ), S.2, total]
  push_cast [ch_eq]; rfl

theorem sum_signers (S : Sets 25 17) (f : Fin 25 → ℝ) : ∑ h, f (S.1.orderEmbOfFin S.2 h) = ∑ i ∈ S.1, f i := by
  conv_rhs => rw [← map_orderEmbOfFin_univ S.1 S.2, sum_map]
  rfl

theorem card_sets (k : ℕ) : Fintype.card (Sets 25 k) = Nat.choose 25 k := by simp

/-- Test vectors bound the squared lengths from below. -/
theorem dual {ι ι' κ m : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype m] (x : ι → ι' → κ → ℝ) (ψ : κ → m → ℝ)
    (v : ι → ι' → m → ℝ) {c : ℝ} (h1 : ∀ J, ψ J ⬝ᵥ ψ J ≤ 1) (hc : ∀ J, ∑ J', |∑ S, ∑ h, x S h J' * x S h J| ≤ c) :
    (∑ S, ∑ h, ∑ J, x S h J * (v S h ⬝ᵥ ψ J)) ^ 2 ≤ (∑ S, ∑ h, v S h ⬝ᵥ v S h) * (Fintype.card κ * c) := by
  let y : ι → ι' → m → ℝ := fun S h => ∑ J, x S h J • ψ J
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun p : ι × ι' × m => v p.1 p.2.1 p.2.2) fun p => y p.1 p.2.1 p.2.2
  simp only [Fintype.sum_prod_type, sq] at cs
  have e1 : ∑ S, ∑ h, ∑ J, x S h J * (v S h ⬝ᵥ ψ J) = ∑ S, ∑ h, v S h ⬝ᵥ y S h := by
    simp only [y, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have e2 : ∑ S, ∑ h, y S h ⬝ᵥ y S h = ∑ J, ∑ J', (∑ S, ∑ h, x S h J' * x S h J) * (ψ J' ⬝ᵥ ψ J) := by
    simp only [y, sum_dotProduct, dotProduct_sum, dotProduct_smul, smul_dotProduct, smul_eq_mul, sum_mul, mul_sum]
    have sw : ∀ f : ι → ι' → κ → κ → ℝ, ∑ S, ∑ h, ∑ J, ∑ J', f S h J J' = ∑ J, ∑ J', ∑ S, ∑ h, f S h J J' := fun f => by
      rw [← Fintype.sum_prod_type' fun S h => ∑ J, ∑ J', f S h J J', sum_comm]
      exact sum_congr rfl fun J _ => sum_comm.trans (sum_congr rfl fun J' _ => Fintype.sum_prod_type' fun S h => f S h J J')
    rw [sw]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun S _ => sum_congr rfl fun h _ => by ring
  rw [e1, sq]
  refine cs.trans (mul_le_mul_of_nonneg_left (e2.trans_le ?_)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _))
  refine (sum_le_sum (g := fun _ => c) fun J _ => le_trans (sum_le_sum fun J' _ => (le_abs_self _).trans ?_) (hc J)).trans_eq
    (by simp)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le_one_iff_mul_self_le_one.2 ?_)
  have := sum_mul_sq_le_sq_mul_sq univ (ψ J') (ψ J)
  simp only [sq] at this
  exact this.trans (mul_le_one₀ (h1 J') (sum_nonneg fun _ _ => mul_self_nonneg _) (h1 J))

end Long
open Long

theorem someLong_holds : SomeLong := by
  intro M ψ v h1 hH hδ
  by_contra! hF
  have key := dual (fun (S : Sets 25 17) (h : Fin 17) (J : Sets 25 (17 - 1)) => test S.1 (S.1.orderEmbOfFin S.2 h) J.1) ψ v
    (c := rowSum) h1 fun J => by
      rw [← row_sum J]
      refine le_of_eq (sum_congr rfl fun J' _ => congrArg _ ?_)
      rw [← test_sum]
      exact sum_congr rfl fun S _ => sum_signers S fun i => test S.1 i J'.1 * test S.1 i J.1
  have a1 : ∀ S : Sets 25 17, (1 - 1 / 2 ^ 17) * (total : ℝ) ≤
      ∑ h, ∑ J, test S.1 (S.1.orderEmbOfFin S.2 h) J.1 * (v S h ⬝ᵥ ψ J) := fun S => by
    rw [sum_comm, ← total_sum S, mul_sum]
    refine sum_le_sum fun J _ => ?_
    have l0 : (0 : ℝ) ≤ lam #(S.1 \ J.1) := by exact_mod_cast lam_nonneg _
    refine (mul_le_mul_of_nonneg_right (hδ S J) l0).trans_eq ?_
    rw [sum_mul, ← sum_subset (subset_univ (miss S J)) fun h _ hh => by rw [(hH S J h).1 hh, mul_zero]]
    exact sum_congr rfl fun h hh => by rw [test, if_neg (mem_filter.1 hh).2, mul_comm]
  have c17 : (Fintype.card (Sets 25 17) : ℝ) = 1081575 := by rw [card_sets]; norm_num [Nat.choose]
  have c16 : (Fintype.card (Sets 25 (17 - 1)) : ℝ) = 2042975 := by rw [card_sets]; norm_num [Nat.choose]
  have a3 : ∑ S, ∑ h, v S h ⬝ᵥ v S h ≤ 1081575 * (17 * 2.21) := by
    refine (sum_le_sum (g := fun _ => (17 * 2.21 : ℝ)) fun S _ => ?_).trans_eq ?_
    · have := hF S
      rw [factor, div_lt_iff₀ (by norm_num)] at this
      push_cast at this; linarith
    · rw [sum_const, card_univ, nsmul_eq_mul, c17]
  have a4 := sum_le_sum fun S (_ : S ∈ univ) => a1 S
  rw [sum_const, card_univ, nsmul_eq_mul, c17] at a4
  obtain ⟨t1, t2, t3⟩ := tables
  have t1' : (221 * 17 * 2042975 * 2 ^ 34 * rowSum : ℝ) < 100 * 1081575 * ((2 ^ 17 - 1) * total) ^ 2 := by exact_mod_cast t1
  have t2' : (0 : ℝ) < total := by exact_mod_cast t2
  have t3' : (0 : ℝ) < rowSum := by exact_mod_cast t3
  rw [c16] at key
  generalize (total : ℝ) = s at t1' t2' a4
  generalize (rowSum : ℝ) = c at t1' t3' key
  have b := (pow_le_pow_left₀ (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) t2'.le)) a4 2).trans
    (key.trans (mul_le_mul_of_nonneg_right a3 (mul_nonneg (by norm_num) t3'.le)))
  nlinarith

end LowerBounds.Reject.Rests
