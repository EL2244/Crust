import SeedEngine.Specified.Statement.Refused
import SeedEngine.Specified.Proof.JoinPrice
import SeedEngine.Specified.Proof.JoinClosed
import SeedEngine.Specified.Proof.CipherSizedClosed
/-! Both set-ups at any price of refused strings. -/
namespace SeedEngine.Specified.Proof
open Finset Common Dealing
open Setup.Setting (reorder unhedged)

theorem priceSplits : PriceSplits := by
  intro E _ Y X z N p m
  unfold price Setting.readCost
  dsimp only
  ring

theorem priceRefused : PriceRefused := by
  intro E _ Y X l s r z N p m hk hl ha most hη cap hm fresh first sets
  rw [priceSplits]
  exact add_lt_add_of_lt_of_le (priceAtSize E Y X l s r { z with δ := 0 } N p m hk hl ha most hη (by simp) cap hm fresh first sets) le_rfl

set_option exponentiation.threshold 512 in
theorem wholeAtPrice : WholeAtPrice := by
  intro E _ Y S P ok T X M C z h hC I L N p m n c hc' hK hD
  obtain ⟨fresh, dealt⟩ := whole E Y S P ok T X M C z h hC I L N p m n
  refine ⟨fun W D A hn hN hf hF hc hb hq => ?_, fun D A hF hc hb hd hq => ?_⟩
  · have a := fresh W D A (2 ^ 128) (2 ^ 128) hc hb
      (hq.of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> first | rfl | cases h))
      (hq.of_le (by rintro (((_ | _) | _) | _) h <;> first | rfl | cases h))
    have b := Setup.atSize P W (unhedged D ((above T X I L.fn A).via (reorder D))) (2 ^ 128) hK hD hn hN hf le_rfl
    have n : (Fintype.card P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
    have e : ((2 : ℝ) ^ 128 + Fintype.card P.Id) * Fintype.card P.Id / 2 ^ 512 ≤ (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 := by gcongr
    have f : (1 : ℝ) / 2 ^ 125 + (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 ≤ 1 / 2 ^ 124 := by norm_num
    dsimp only at a ⊢
    rw [hF, Nat.cast_pow 2 512, Nat.cast_pow 2 128, Nat.cast_ofNat] at a
    linarith
  · have a := dealt D A _ _ hc hb hd hq
    have f : (2 : ℝ) ^ 64 * (2 ^ 128 + 2 ^ 64) / 2 ^ 512 + (2 ^ 64) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 124 := by norm_num
    dsimp only at a ⊢
    rw [dealtCost, hF, hD, Nat.cast_pow 2 512, Nat.cast_pow 2 128, Nat.cast_pow 2 64, Nat.cast_ofNat] at a
    generalize dealtTerms D _ _ = t at a ⊢
    linarith

set_option exponentiation.threshold 600 in
theorem sizeAtPrice : SizeAtPrice := by
  intro E _ Y S P ok T X M C z h hC I L N β γ sp K p m o V V' c pos hc' two hb hl c₁ c₂ c₃ c₄ hE hK hD
  obtain ⟨fresh, dealt⟩ := wholeSize E Y S P ok T X M C z h hC I L N β γ sp K p m o _ V V' hb hl
  have k : (1 + 2 ^ 24) * K.calls E + 2 ^ 24 * Fintype.card E.Sets * m + K.salts + p ≤ 2 ^ 184 :=
    calc _ ≤ (1 + 2 ^ 24) * 2 ^ 128 + 2 ^ 24 * 2 ^ 31 * 2 ^ 128 + 2 ^ 128 + 2 ^ 128 := by gcongr <;> omega
      _ ≤ _ := by norm_num
  generalize (1 + 2 ^ 24) * K.calls E + 2 ^ 24 * Fintype.card E.Sets * m + K.salts + p = q₀ at fresh dealt k
  have k' : (#C : ℝ) * (V + V' + 2 * q₀ ^ 2 / Fintype.card E.Dg) ≤ 2 * (V + V') + 1 / 2 ^ 140 := by
    have x : (q₀ : ℝ) ≤ 2 ^ 184 := by exact_mod_cast k
    have y : (#C : ℝ) ≤ 2 := by exact_mod_cast two
    rw [hE]
    refine le_trans (b := 2 * (V + V' + 2 * (2 ^ 184) ^ 2 / ((2 ^ 512 : ℕ) : ℝ))) (by gcongr) ?_
    rw [mul_add]
    exact add_le_add le_rfl (by norm_num)
  refine ⟨fun W D A hn hN hf hF hc hb hq => ?_, fun D A hF hc hb hd hq => ?_⟩
  · have a := fresh W D A (2 ^ 128) (2 ^ 128) hc hb
      (hq.of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> first | rfl | cases h))
      (hq.of_le (by rintro (((_ | _) | _) | _) h <;> first | rfl | cases h))
    have b := Setup.atSize P W (unhedged D ((above T X I L.fn A).via (reorder D))) (2 ^ 128) hK hD hn hN hf le_rfl
    have n : (Fintype.card P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
    have e : ((2 : ℝ) ^ 128 + Fintype.card P.Id) * Fintype.card P.Id / 2 ^ 512 ≤ (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 := by gcongr
    have f : (1 : ℝ) / 2 ^ 125 + (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 + 1 / 2 ^ 140 ≤ 1 / 2 ^ 124 := by norm_num
    dsimp only at a ⊢
    rw [hF, Nat.cast_pow 2 512, Nat.cast_pow 2 128, Nat.cast_ofNat] at a
    linarith
  · have a := dealt D A _ _ hc hb hd hq
    have f : (2 : ℝ) ^ 64 * (2 ^ 128 + 2 ^ 64) / 2 ^ 512 + (2 ^ 64) ^ 2 / 2 ^ 512 + 1 / 2 ^ 140 ≤ 1 / 2 ^ 124 := by norm_num
    dsimp only at a ⊢
    rw [dealtCost, hF, hD, Nat.cast_pow 2 512, Nat.cast_pow 2 128, Nat.cast_pow 2 64, Nat.cast_ofNat] at a
    generalize dealtTerms D _ _ = t at a ⊢
    linarith

set_option exponentiation.threshold 800 in
theorem refusedFigures : RefusedFigures := by
  intro x hx s hs δ hδ
  have p : 0 ≤ refusedAbove x.2.1 x.2.2.1 := by unfold refusedAbove; norm_num [q]; positivity
  have up : (s : ℝ) * 2 ^ 128 * δ ≤ x.1 * 2 ^ 128 * refusedAbove x.2.1 x.2.2.1 :=
    (mul_le_mul_of_nonneg_left hδ (by positivity)).trans (by gcongr)
  refine lt_of_le_of_lt (add_le_add (add_le_add (add_le_add le_rfl up) le_rfl) le_rfl) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> norm_num [refusedAbove, q]

end SeedEngine.Specified.Proof
