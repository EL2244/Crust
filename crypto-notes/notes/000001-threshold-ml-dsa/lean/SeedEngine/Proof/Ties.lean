import SeedEngine.Statement.Ties
import SeedEngine.Proof.LinkCoins
import SeedEngine.Proof.Sharing
import Mathlib.Tactic.NormNum.Prime

/-! # The link from bits to leaves, and its two coins in order -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common
open scoped ENNReal

theorem sum_bitSlack {L B T : Type} [Fintype L] [Fintype B] [Fintype T] {n : ℕ} (q : ℕ) (wt : L → B → ℕ) (a : T → L → ℕ)
    (e : T → ℕ) (χ : T → ZMod n) (β : DealerBit L B T → Bool) :
    ∑ t, χ t * (bitSlack q wt a e β t : ZMod n) = ∑ i, exponent q wt a χ i * (β i).toNat - claimed q e χ := by
  have h1 : ∑ l, ∑ i, ((wt l i : ZMod n) * ∑ t, χ t * a t l) * (β (.inl (l, i))).toNat =
      ∑ t, χ t * ∑ l, (a t l : ZMod n) * ∑ i, (wt l i : ZMod n) * (β (.inl (l, i))).toNat := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm (s := univ) (t := univ (α := L))]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring
  have h2 : ∑ t, ∑ i : Fin 23, -((gammaWeight i : ZMod n) * χ t) * (β (.inr (.inl (t, i)))).toNat =
      -∑ t, χ t * ∑ i : Fin 23, (gammaWeight i : ZMod n) * (β (.inr (.inl (t, i)))).toNat := by
    simp only [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring
  have h3 : ∑ t, ∑ i : Fin 43, -((q : ZMod n) * 2 ^ i.val * χ t) * (β (.inr (.inr (t, i)))).toNat =
      -∑ t, χ t * (q * ∑ i : Fin 43, (2 : ZMod n) ^ i.val * (β (.inr (.inr (t, i)))).toNat) := by
    simp only [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, exponent]
  rw [h1, h2, h3, claimed, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [bitSlack, slack, number]
  push_cast
  ring

theorem exponents : Exponents := fun _ _ _ _ _ _ n q _ wt a e χ β =>
  ⟨sum_bitSlack q wt a e χ β, fun K _ _ w hw => by
    rw [Multiplies, leaves K _ n w hw, sum_bitSlack, sub_eq_zero]⟩

theorem linkCoins : LinkCoins := by
  intro K D L B T _ _ _ _ _ _ r n _ w hw wt a side ν bits bitsN note bitsK hL hwt hg
  have : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
  have := link_coins_sized (r := r) (n := n) (fun p l => number (wt p l) fun i => bits p (l, i)) a side (fun t p => ν p t)
    (fun t p => number gammaWeight fun i => bitsN p (t, i)) (fun lam t p => note lam p t)
    (fun lam t p => number (fun i : Fin 43 => 2 ^ i.val) fun i => bitsK lam p (t, i)) hg hL
    (fun p l => number_lt _ _ (hwt p l)) (fun t p => gamma.2.2.1 _) fun lam t p => number_bits_lt _
  refine le_trans (mean_mono _ fun lam _ => mean_ind_mono _ fun χ _ h => ⟨h.1, fun p => ?_⟩) (this.trans (le_of_eq (by
    norm_num)))
  simpa only [bitSlack, Sum.elim_inl, Sum.elim_inr] using ((exponents L B (Fin r) n 8380417 _ _ _ χ _).2 K w hw).1 (h.2 p)

end SeedEngine.Proof
