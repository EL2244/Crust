import Ml87.Glaze.Centred.Game.Statement.Protocol
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Common.Tools.Ring
-- A copy of `Glaze.Centred.Game.Proof.Honest.Shares` at the constants of ML-DSA-87.
/-! # Sums over the members: shares of the key, masks and shares of the coin -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Classical JointTest
open Finset hiding image
variable {ρ : Row} {Γ : Setting}

theorem rows_share : ∀ ρ ∈ rows, (0 < ρ.T ∧ ρ.T ≤ ρ.T') ∧ ρ.T' ≤ ρ.N ∧ ρ.D.Coprime q := by decide +kernel
/-- Between 1 and `m` members hold a piece, so their number divides `D`. -/
theorem card_holders_dvd (h : ρ ∈ rows) {S : Finset (Party ρ)} (hS : ρ.T ≤ #S) (U : PieceSet ρ) : #(S \ U.1) ∣ ρ.D := by
  obtain ⟨t, t', -⟩ := rows_share ρ h
  have a := card_sdiff_add_card_inter S U.1
  have b := (card_le_card (inter_subset_right (s₁ := S) (s₂ := U.1))).trans_eq U.2
  have c : #(S \ U.1) ≤ #(univ \ U.1) := card_le_card (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
  rw [card_univ_sdiff, U.2, Fintype.card_fin] at c
  have l : 1 ≤ #(S \ U.1) ∧ #(S \ U.1) ≤ ρ.m := by rw [Row.m]; omega
  exact dvd_lcm (f := id) (mem_Icc.2 l)
/-- The shares of `T` or more members sum to `D` times the sum of all pieces. -/
theorem sum_share (h : ρ ∈ rows) (d : Deal ρ) {S : Finset (Party ρ)} (hS : ρ.T ≤ #S) :
    ∑ i ∈ S, (d.heldBy i).share S i = ρ.D • ∑ U, d.piece U := by
  simp only [Deal.share, Deal.heldBy, sum_filter]
  rw [sum_comm, smul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [← sum_filter, sum_congr rfl fun i hi => by rw [if_neg (mem_filter.1 hi).2], sum_const, filter_notMem_eq_sdiff, smul_smul,
    Nat.mul_div_cancel' (card_holders_dvd h hS U)]
theorem Deal.heldBy_heldBy (d : Deal ρ) (i : Party ρ) : (d.heldBy i).heldBy i = d.heldBy i := by
  simp only [Deal.heldBy]
  congr 1 <;> funext _ <;> split <;> rfl
/-- A rest reads only what its party holds. -/
theorem rest_heldBy (Δ : Dealer ρ) (d : Deal ρ) (S : Finset (Party ρ)) (i : Party ρ) : Δ.rest (d.heldBy i) S i = Δ.rest d S i := by
  rw [Dealer.rest, Deal.heldBy_heldBy, Dealer.rest]
theorem timesShare_sum {ι : Type} (s : Finset ι) (c : Chal) (x : ι → Pair) :
    ∑ i ∈ s, timesShare (Γ := Γ) c (x i) = timesShare (Γ := Γ) c (∑ i ∈ s, x i) := by
  simp only [timesShare, Prod.fst_sum, modq_sum, scale_sum, smul_sum]
theorem timesShare_smul (h : Γ.ρ ∈ rows) (c : Chal) (x : Pair) : timesShare (Γ := Γ) c (Γ.ρ.D • x) = scale c (modq x.1) := by
  rw [timesShare, Prod.smul_fst, ← natCast_zsmul, modq_smul, scale_smul, smul_smul, Int.cast_natCast, mul_comm (_ : Fq),
    ZMod.coe_mul_inv_eq_one _ (rows_share _ h).2.2, one_smul]
/-- The products of the challenge with the shares sum to its product with the key, up to `u₀`. -/
theorem sum_timesShare (h : Γ.ρ ∈ rows) (d : Deal Γ.ρ) {S : Finset (Party Γ.ρ)} {r : ℕ} (sized : Γ.row r ∈ rows) (hS : #S = (Γ.row r).T') (c : Chal) :
    ∑ i ∈ S, timesShare (Γ := Γ) c ((d.heldBy i).share S i) - scale c (modq (d.estimate ∅).1) = scale c (modq d.secret.1) := by
  rw [timesShare_sum, sum_share h d ((rows_share _ sized).1.2.trans hS.ge), timesShare_smul h, Deal.secret, Prod.fst_sub, modq_sub, scale_sub]
/-- Masks of pairs cancel. -/
theorem sum_signed {ι α : Type} [LinearOrder ι] [DecidableEq ι] [AddCommGroup α] (S : Finset ι) (r : ι → ι → α)
    (symm : ∀ i l, r i l = r l i) : ∑ i ∈ S, ∑ l ∈ S.erase i, (if i < l then r i l else -r i l) = 0 := by
  have e (i l : ι) (hl : l ∈ S.erase i) : (if i < l then r i l else -r i l) = (if i < l then r i l else 0) - if l < i then r l i else 0 := by
    rcases lt_trichotomy i l with c | c | c
    · simp [c, c.not_gt]
    · exact absurd c.symm (ne_of_mem_erase hl)
    · simp [c, c.not_gt, symm i l]
  have a (i : ι) (f : ι → α) (z : f i = 0) : ∑ l ∈ S.erase i, f l = ∑ l ∈ S, f l := sum_erase S z
  rw [sum_congr rfl fun i _ => sum_congr rfl (e i)]
  simp only [sum_sub_distrib]
  rw [sum_congr rfl fun i _ => a i (fun l => if i < l then r i l else 0) (by simp),
    sum_congr rfl fun i _ => a i (fun l => if l < i then r l i else 0) (by simp), sub_eq_zero, sum_comm]
/-- Shares that are drawn for a total have that total. -/
theorem sum_of_mem_given {S : Finset (Party ρ)} (hS : S.Nonempty) {E : Score} {u : Party ρ → Score}
    (hu : u ∈ (given (Common.unif (Party ρ → Score)) fun u => ∑ l ∈ S, u l = E).support) : ∑ l ∈ S, u l = E := by
  obtain ⟨j, hj⟩ := hS
  exact given_passes (event_ne_zero_iff.2 ⟨Pi.single j E, by simp [hj], PMF.mem_support_uniformOfFintype _⟩) hu
theorem map_sum_given {S : Finset (Party ρ)} (hS : S.Nonempty) (E : Score) :
    (given (Common.unif (Party ρ → Score)) fun u => ∑ l ∈ S, u l = E).map (fun u => ∑ l ∈ S, u l) = PMF.pure E := by
  rw [← PMF.map_const (given (Common.unif (Party ρ → Score)) fun u => ∑ l ∈ S, u l = E) E]
  refine PMF.ext fun x => ?_
  simp only [PMF.map_apply]
  refine tsum_congr fun u => ?_
  by_cases hu : u ∈ (given (Common.unif (Party ρ → Score)) fun u => ∑ l ∈ S, u l = E).support
  · rw [sum_of_mem_given hS hu]; rfl
  · simp [(PMF.apply_eq_zero_iff _ _).2 hu]
/-- The shares of the members sum to the coin. -/
theorem sharing_eq {S : Finset (Party Γ.ρ)} (hS : S.Nonempty) (r : ℕ) :
    (sharing S r).map (fun u => ∑ l ∈ S, u l) = (Γ.row r).coin.map fun E => (E.1 : Score) := by
  change PMF.map _ (PMF.bind _ _) = _
  simp only [PMF.map_bind, map_sum_given hS]
  rfl

end Glaze.Game
