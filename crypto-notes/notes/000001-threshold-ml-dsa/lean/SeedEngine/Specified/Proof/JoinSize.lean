import SeedEngine.Specified.Proof.JoinClosed
/-! Both set-ups at the sizes of the specification. -/
namespace SeedEngine.Specified.Proof
open Common Dealing
open Setup.Setting (reorder unhedged)

set_option exponentiation.threshold 512 in
theorem wholeAtSize : WholeAtSize := by
  intro E _ Y S P ok T X M C z h hC I L N p m n c hK hD
  obtain ⟨fresh, dealt⟩ := whole E Y S P ok T X M C z h hC I L N p m n
  refine ⟨fun W D A hn hN hf hF hc hb hq => ?_, fun D A hF hc hb hd hq => ?_⟩
  · have a := fresh W D A (2 ^ 128) (2 ^ 128) hc hb
      (hq.of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> first | rfl | cases h))
      (hq.of_le (by rintro (((_ | _) | _) | _) h <;> first | rfl | cases h))
    have b := Setup.atSize P W (unhedged D ((above T X I L.fn A).via (reorder D))) (2 ^ 128) hK hD hn hN hf le_rfl
    have n : (Fintype.card P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
    have e : ((2 : ℝ) ^ 128 + Fintype.card P.Id) * Fintype.card P.Id / 2 ^ 512 ≤ (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 := by gcongr
    have f : (1 : ℝ) / 2 ^ 125 + (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 + (1 / 2 ^ 120 + 1 / 2 ^ 128) ≤ 1 / 2 ^ 119 := by norm_num
    dsimp only at a ⊢
    rw [hF, Nat.cast_pow 2 512, Nat.cast_pow 2 128, Nat.cast_ofNat] at a
    linarith
  · have a := dealt D A _ _ hc hb hd hq
    have f : (2 : ℝ) ^ 64 * (2 ^ 128 + 2 ^ 64) / 2 ^ 512 + (2 ^ 64) ^ 2 / 2 ^ 512 + (1 / 2 ^ 120 + 1 / 2 ^ 128) ≤ 1 / 2 ^ 119 := by norm_num
    dsimp only at a ⊢
    rw [dealtCost, hF, hD, Nat.cast_pow 2 512, Nat.cast_pow 2 128, Nat.cast_pow 2 64, Nat.cast_ofNat] at a
    generalize dealtTerms D _ _ = t at a ⊢
    linarith

end SeedEngine.Specified.Proof
