import Ml87.Glaze.Centred.Game.Proof.Honest.Shares
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Groups.Proof.Key.Splits
import Ml87.Glaze.Groups.Statement.Protocol
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Shares` for keys on small groups.
/-! # The honest run of the joined form: sums over the members, modulo `p'` -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Classical JointTest
open Finset hiding image
variable {Γ : Setting}

theorem bind_on {α β : Type} (p : PMF α) {f f' : α → PMF β} (h : ∀ a ∈ p.support, f a = f' a) : p.bind f = p.bind f' :=
  ext_mean fun φ => by rw [mean_bind, mean_bind]; exact mean_congr _ fun a ha => by rw [h a ha]
theorem rest_heldBy (d : Deal Γ.ρ) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : Γ.Δ.rest (d.heldBy i) S i = Γ.Δ.rest d S i := by
  rw [Dealer.rest, Dealer.rest, Groups.heldBy_heldBy]
theorem dealt_of {pass : Deal Γ.ρ → Prop} {d} (h : d ∈ (given (deal Γ.ρ) pass).support) : Groups.Dealt d := support_given_subset h
theorem lines_signers : ∀ L ∈ lines, 0 < L.T ∧ L.T ≤ L.T' ∧ 0 < L.K := by decide +kernel
theorem modp_sum {ι : Type} (s : Finset ι) (z : ι → Common.Vec 7 ℤ) : modp (∑ j ∈ s, z j) = ∑ j ∈ s, modp (z j) := funext fun i => by
  simp [modp]
theorem modp_sub (u v : Common.Vec 7 ℤ) : modp (u - v) = modp u - modp v := funext fun i => by simp [modp]
/-- The products of the challenge with the shares sum to its product with the key. -/
theorem sum_timesShare (h : Γ.ρ ∈ keys) {d : Deal Γ.ρ} (hdl : Groups.Dealt d) {S : Finset (Party Γ.ρ)} (hS : Γ.ρ.T ≤ #S) (c : Chal) :
    ∑ i ∈ S, timesShare (Γ := Γ) c ((d.heldBy i).share S i) - scale c (modp (0 : Pair).1) = scale c (modp d.secret.1) := by
  have k := Groups.keys_class h
  simp only [timesShare, Groups.share_held]
  rw [← smul_sum, ← scale_sum, Groups.shares_sum d k hS hdl, ← Nat.cast_smul_eq_nsmul (ZMod 1048573), scale_smul, smul_smul, mul_comm (_ : ZMod _),
    ZMod.coe_mul_inv_eq_one _ (Groups.scale_prime k), one_smul, show modp (0 : Pair).1 = (0 : Response) from funext fun _ => Int.cast_zero, scale_zero, sub_zero]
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
