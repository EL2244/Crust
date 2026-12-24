import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
import Ml87.Glaze.Groups.Proof.Session.Parts
import Ml87.Glaze.Groups.Proof.Key.Splits
import Ml87.Glaze.Groups.Proof.Key.Held
-- A copy of `Ml87.Glaze.Joined.Proof.Premises.Crew` for keys on small groups.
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
/-- The facts on the key, for a set of the size of a line. -/
theorem split (h : Γ.OnLines) (hS : #S = (Γ.line r).T') (d : Deal Γ.ρ) :
    (∀ i ∈ S \ U.1, Γ.Δ.rest d S i = (Γ.ρ.D / #(S \ U.1)) • d.hidden U + Γ.Δ.rest (seen U d) S i) ∧
    ∑ i ∈ S \ U.1, modp (d.share S i).1 = Γ.ρ.D • modp (d.hidden U).1 + ∑ i ∈ S \ U.1, modp ((seen U d).share S i).1 ∧
    d.secret = d.hidden U + (seen U d).secret ∧ Γ.ρ.D.Coprime 1048573 :=
  let s := Groups.splits _ (Groups.keys_class h.1) U S d (hS ▸ (lines_sizes _ (h.2 r)).2.1)
  ⟨s.1 (hS ▸ (Groups.classes _ (h.2 r)).2.1), s.2.1, s.2.2.1, s.2.2.2.2.2⟩
theorem sums (h : Γ.OnLines) (Z : ℝ) (d : Deal Γ.ρ) (A : Team Γ) :
    ∑ i ∈ A.set \ U.1, realRest Γ d A.set i = real d.secret + (Γ.test U Z).off ((Γ.test U Z).seen d) A := by
  obtain ⟨c1, c2, -⟩ := set_card (U := U) h A.served.1
  obtain ⟨r, -, s, -⟩ := split (U := U) h A.served.1 d
  set o : Deal Γ.ρ := seen U d with ho
  have dvd : #(A.set \ U.1) ∣ Γ.ρ.D := dvd_lcm (f := id) (mem_Icc.2 ⟨c1, c2⟩)
  have D0 : (Γ.ρ.D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (lcm_ne_zero_iff.2 fun x hx => by have := (mem_Icc.1 hx).1; simp only [id]; omega)
  show _ = real d.secret + (∑ i ∈ A.set \ U.1, realRest Γ o A.set i - real o.secret)
  rw [s, real_add, add_assoc, add_sub_cancel]
  simp only [realRest]
  rw [sum_congr rfl fun i hi => by rw [r i hi, real_add, smul_add], sum_add_distrib, sum_const, real_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, mul_right_comm, ← Nat.cast_mul, Nat.mul_div_cancel' dvd, mul_inv_cancel₀ D0, one_smul]

end Glaze.Game.Joined.Prem
