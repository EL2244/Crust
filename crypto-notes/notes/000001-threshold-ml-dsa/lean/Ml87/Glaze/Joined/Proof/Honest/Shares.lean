import Ml87.Glaze.Centred.Game.Proof.Honest.Shares
import Ml87.Glaze.Joined.Statement.Protocol
-- A copy of `Glaze.Joined.Proof.Honest.Shares` at the constants of ML-DSA-87.
/-! # The honest run of the joined form: sums over the members, modulo `p'` -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Classical JointTest
open Finset hiding image
variable {Γ : Setting}

theorem rows_prime : ∀ ρ ∈ keys, ρ.D.Coprime 1048573 := by decide +kernel
theorem sum_share {ρ : Row} (h : ρ ∈ keys) (d : Deal ρ) {S : Finset (Party ρ)} (hS : ρ.T ≤ #S) : ∑ i ∈ S, (d.heldBy i).share S i = ρ.D • ∑ U, d.piece U := by
  have dvd (U : PieceSet ρ) : #(S \ U.1) ∣ ρ.D := by
    have t := (by decide +kernel : ∀ ρ ∈ keys, 0 < ρ.T ∧ ρ.T ≤ ρ.N) ρ h
    have a := card_sdiff_add_card_inter S U.1
    have b := (card_le_card (inter_subset_right (s₁ := S) (s₂ := U.1))).trans_eq U.2
    have c : #(S \ U.1) ≤ #(univ \ U.1) := card_le_card (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
    rw [card_univ_sdiff, U.2, Fintype.card_fin] at c
    have l : 1 ≤ #(S \ U.1) ∧ #(S \ U.1) ≤ ρ.m := by rw [Row.m]; omega
    exact dvd_lcm (f := id) (mem_Icc.2 l)
  simp only [Deal.share, Deal.heldBy, sum_filter]
  rw [sum_comm, smul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [← sum_filter, sum_congr rfl fun i hi => by rw [if_neg (mem_filter.1 hi).2], sum_const, filter_notMem_eq_sdiff, smul_smul, Nat.mul_div_cancel' (dvd U)]
theorem lines_signers : ∀ L ∈ lines, 0 < L.T ∧ L.T ≤ L.T' ∧ 0 < L.K := by decide +kernel
theorem modp_sum {ι : Type} (s : Finset ι) (z : ι → Common.Vec 7 ℤ) : modp (∑ j ∈ s, z j) = ∑ j ∈ s, modp (z j) := funext fun i => by
  simp [modp]
theorem modp_sub (u v : Common.Vec 7 ℤ) : modp (u - v) = modp u - modp v := funext fun i => by simp [modp]
/-- The products of the challenge with the shares sum to its product with the key, up to `u₀`. -/
theorem sum_timesShare (h : Γ.ρ ∈ keys) (d : Deal Γ.ρ) {S : Finset (Party Γ.ρ)} (hS : Γ.ρ.T ≤ #S) (c : Chal) :
    ∑ i ∈ S, timesShare (Γ := Γ) c ((d.heldBy i).share S i) - scale c (modp (d.estimate ∅).1) = scale c (modp d.secret.1) := by
  have e (x : Pair) : modp (Γ.ρ.D • x).1 = (Γ.ρ.D : ZMod 1048573) • modp x.1 := funext fun i => by simp [modp]
  simp only [timesShare]
  rw [← smul_sum, ← scale_sum, ← modp_sum, ← Prod.fst_sum, sum_share h d hS, e, scale_smul, smul_smul, mul_comm (_ : ZMod _),
    ZMod.coe_mul_inv_eq_one _ (rows_prime _ h), one_smul, Deal.secret, Prod.fst_sub, modp_sub, scale_sub]
/-- What pairs share cancels in the sum. -/
theorem sum_pairs {α : Type} [AddCommGroup α] (S : Finset (Party Γ.ρ)) (r : Party Γ.ρ → Party Γ.ρ → α) :
    ∑ i ∈ S, signed S i (fun l => r (min i l) (max i l)) = 0 :=
  sum_signed S (fun i l => r (min i l) (max i l)) fun i l => by rw [min_comm, max_comm]
theorem signed_ite {α : Type} [AddCommGroup α] (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (r : Party Γ.ρ → α) {_ : ∀ l, Decidable (l ∈ S.erase i)} :
    signed S i (fun l => if l ∈ S.erase i then r l else 0) = signed S i r := sum_congr rfl fun l hl => by simp only [if_pos hl]
theorem onSet_ite {α : Type} (S : Finset (Party Γ.ρ)) (f : Party Γ.ρ → α) (d : α) {_ : ∀ l, Decidable (l ∈ S)} :
    onSet S (fun l => if l ∈ S then f l else d) = onSet S f := funext fun l => by simp only [onSet]; split_ifs <;> rfl
theorem onSet_congr {α : Type} {S : Finset (Party Γ.ρ)} {f f' : Party Γ.ρ → α} (h : ∀ l ∈ S, f l = f' l) : onSet S f = onSet S f' :=
  funext fun l => by simp only [onSet]; split_ifs with m; exacts [congrArg _ (h l m), rfl]
theorem number_lt {B : Order Γ} {b : ℕ} (hb : b < B.blocks) (k : Fin B.K) : B.number b k < B.size :=
  lt_of_lt_of_le (Nat.add_lt_add_left k.2 _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb)
theorem number_div (B : Order Γ) (b : ℕ) (k : Fin B.K) : B.number b k / B.K = b := by
  rw [Order.number, mul_comm, Nat.mul_add_div k.pos, Nat.div_eq_of_lt k.2, add_zero]
theorem number_mod (B : Order Γ) (b : ℕ) (k : Fin B.K) : B.number b k % B.K = k := by
  rw [Order.number, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
theorem quartet_lt {B : Order Γ} {n : ℕ} (h : n < B.size) : n / 4 < B.quartets := by rw [Order.quartets]; omega

end Glaze.Game.Joined.Run
