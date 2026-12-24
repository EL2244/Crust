import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
import Ml87.Glaze.Joined.Proof.Session.Parts
-- A copy of `Glaze.Joined.Proof.Premises.Crew` at the constants of ML-DSA-87.
/-! # The hidden members of a set, and the sum of their rests -/
noncomputable section
namespace Glaze.Game.Joined.Prem
open Common hiding Vec
open Classical JointTest Glaze.Game.Prem
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {r : ℕ} {S : Finset (Party Γ.ρ)}

theorem set_card (h : Γ.OnLines) (hS : #S = (Γ.line r).T') :
    1 ≤ #(S \ U.1) ∧ #(S \ U.1) ≤ Γ.ρ.m ∧ #(S \ U.1) + #(S ∩ U.1) = (Γ.line r).T' ∧ (Γ.line r).fewest ≤ #(S \ U.1) := by
  have u : 0 < Γ.ρ.T ∧ Γ.ρ.T ≤ (Γ.line r).T' ∧ (Γ.line r).T' ≤ Γ.ρ.N := let s := lines_sizes _ (h.2 r); ⟨s.1, s.2.1, s.2.2.1⟩
  have a := (card_sdiff_add_card_inter S U.1).trans hS
  have b := (card_le_card (inter_subset_right (s₁ := S) (s₂ := U.1))).trans_eq U.2
  have c : #(S \ U.1) ≤ #(univ \ U.1) := card_le_card (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
  rw [card_univ_diff, U.2, Fintype.card_fin] at c
  show _ ∧ _ ≤ Γ.ρ.N - Γ.ρ.T + 1 ∧ _ ∧ (Γ.line r).T' - Γ.ρ.T + 1 ≤ _
  omega
theorem crew (h : Γ.OnLines) (A : Team Γ) : A.order.line.Crew (A.set ∩ U.1) #(A.set \ U.1) :=
  let s := set_card (U := U) h A.served.1; ⟨s.2.2.2, s.2.1, s.2.2.1⟩
theorem lead_in (h : Γ.OnLines) (hS : #S = (Γ.line r).T') (j) : lead U S j ∈ S \ U.1 := by
  rw [lead]
  split_ifs with c
  · exact c
  · obtain ⟨a, ha⟩ := min_of_nonempty (card_pos.1 (set_card (U := U) h hS).1)
    rw [ha, WithTop.untopD_coe]
    exact mem_of_min ha
/-- A sum over pieces, with the piece of `U` set apart. -/
theorem sum_update_piece {s : Finset (PieceSet Γ.ρ)} (hU : U ∈ s) (f : PieceSet Γ.ρ → Pair → Pair) (f0 : f U 0 = 0)
    (p : PieceSet Γ.ρ → Pair) : ∑ V ∈ s, f V (p V) = f U (p U) + ∑ V ∈ s, f V (Function.update p U 0 V) := by
  rw [← add_sum_erase s _ hU, ← add_sum_erase s _ hU, Function.update_self, f0, zero_add]
  exact congrArg _ (sum_congr rfl fun V hV => by rw [Function.update_of_ne (ne_of_mem_erase hV)])
theorem sums (h : Γ.OnLines) (Z : ℝ) (d : Deal Γ.ρ) (A : Team Γ) :
    ∑ i ∈ A.set \ U.1, realRest Γ d A.set i = real d.secret + (Γ.test U Z).off ((Γ.test U Z).seen d) A := by
  obtain ⟨c1, c2, -⟩ := set_card (U := U) h A.served.1
  set o : Deal Γ.ρ := ⟨Function.update d.piece U 0, d.estimate⟩ with ho
  have dvd : #(A.set \ U.1) ∣ Γ.ρ.D := dvd_lcm (f := id) (mem_Icc.2 ⟨c1, c2⟩)
  have D0 : (Γ.ρ.D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (lcm_ne_zero_iff.2 fun x hx => by have := (mem_Icc.1 hx).1; simp only [id]; omega)
  have s : d.secret = d.piece U + o.secret := by
    rw [Deal.secret, Deal.secret, sum_update_piece (mem_univ U) (fun _ x => x) rfl, add_sub_assoc]
  have r (i) (hi : i ∈ A.set \ U.1) : Γ.Δ.rest d A.set i = (Γ.ρ.D / #(A.set \ U.1)) • d.piece U + Γ.Δ.rest o A.set i := by
    have := sum_update_piece (s := {V | i ∉ V.1}) (U := U) (by simpa using (mem_sdiff.1 hi).2)
      (fun V x => (Γ.ρ.D / #(A.set \ V.1)) • if i ∈ V.1 then 0 else x) (by simp) d.piece
    rw [if_neg (mem_sdiff.1 hi).2] at this
    rw [Dealer.rest, Dealer.rest, ← add_sub_assoc]
    exact congrArg₂ (· - ·) this rfl
  show _ = real d.secret + (∑ i ∈ A.set \ U.1, realRest Γ o A.set i - real o.secret)
  rw [s, real_add, add_assoc, add_sub_cancel]
  simp only [realRest]
  rw [sum_congr rfl fun i hi => by rw [r i hi, real_add, smul_add], sum_add_distrib, sum_const, real_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, mul_right_comm, ← Nat.cast_mul, Nat.mul_div_cancel' dvd, mul_inv_cancel₀ D0, one_smul]

end Glaze.Game.Joined.Prem
