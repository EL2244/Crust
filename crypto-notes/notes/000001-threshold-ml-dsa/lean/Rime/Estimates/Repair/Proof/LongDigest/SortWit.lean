import Rime.Estimates.Repair.Proof.LongDigest.Plan
noncomputable section
set_option exponentiation.threshold 800
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Function Shared.Games Shared.GamesRime Common
def bitsOf (d : Coin) (i : Fin 768) : ZMod 2 := if (d ⟨i / 8, by omega⟩).val.testBit (i % 8) then 1 else 0
theorem bitsOf_xor (a b : Coin) : bitsOf (xor a b) = bitsOf a + bitsOf b := by
  funext i
  simp only [bitsOf, xor, Nat.testBit_xor, Pi.add_apply]
  generalize Nat.testBit _ _ = p
  generalize Nat.testBit _ _ = q
  revert p q; decide
theorem bitsOf_injective : Injective bitsOf := fun a b e => by
  funext k
  refine Fin.ext (Nat.eq_of_testBit_eq fun n => ?_)
  by_cases h : n < 8
  · have := congrFun e ⟨8 * k + n, by omega⟩
    simp only [bitsOf, show (8 * k.val + n) / 8 = k.val by omega, show (8 * k.val + n) % 8 = n by omega, Fin.eta] at this
    revert this
    generalize Nat.testBit _ _ = p
    generalize Nat.testBit _ _ = q
    revert p q; decide
  · have l (x : Fin 256) : x.val < 2 ^ n := x.2.trans_le (Nat.pow_le_pow_right (n := 2) (i := 8) (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow (l _), Nat.testBit_lt_two_pow (l _)]
theorem glue_xor (y : Dig) (c m : Key) : glue y (xor c m) = xor (glue 0 c) (glue y m) := by
  funext i
  by_cases h : i.val < 64 <;> simp [glue, xor, h]
theorem xorsMet : XorsMet := fun Γ _ code => by
  let code' (β : Type) (b : β) : Γ × (Fin 768 → ZMod 2) := if h : β = Coin then (0, bitsOf (cast h b)) else (code β b, 0)
  have e (d : Coin) : code' Coin d = (0, bitsOf d) := dif_pos rfl
  have one : Injective (code' Coin) := fun a b h => bitsOf_injective (by rw [e, e] at h; exact congrArg Prod.snd h)
  refine ⟨code', fun y c => ⟨(0, bitsOf (glue 0 c)), fun m => ?_⟩, one, fun β i => ?_⟩
  · rw [e, e, glue_xor, bitsOf_xor, Prod.mk_add_mk, add_zero]
  · by_cases h : β = Coin
    · exact h ▸ one
    · exact fun a b k => i (by simpa only [code', dif_neg h] using congrArg Prod.fst k)
theorem glue_injective (y : Dig) : Injective (glue y) := LeftInverse.injective (drop_glue y)
theorem xorsFail : XorsFail := by
  refine ⟨?_, fun code one h => ?_⟩
  · have e : Coin ≃ ZMod (2 ^ 768) := Fintype.equivOfCardEq (by
      rw [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul])
    exact ⟨fun β b => if h : β = Coin then e (cast h b) else 0, fun a b k => e.injective (by simpa using k)⟩
  have half (c : Key) (n : c ≠ 0) : ∃ b : ZMod (2 ^ 768), 2 * b.val = 2 ^ 768 ∧ code Coin (glue 0 c) = b + code Coin (glue 0 0) := by
    obtain ⟨b, hb⟩ := h 0 c
    have z : xor c 0 = c := by funext i; simp [xor]
    have s : xor c c = 0 := by funext i; simp [xor]
    have u := hb 0; have v := hb c
    rw [z] at u; rw [s, u, ← add_assoc, right_eq_add] at v
    rcases (ZMod.neg_eq_self_iff b).1 (neg_eq_of_add_eq_zero_left v) with rfl | w
    · exact (n (glue_injective 0 (one (u.trans (zero_add _))))).elim
    · exact ⟨b, w, u⟩
  obtain ⟨b, p, q⟩ := half (fun _ => 1) fun e => absurd (congrFun e 0) (by decide)
  obtain ⟨b', p', q'⟩ := half (fun _ => 2) fun e => absurd (congrFun e 0) (by decide)
  obtain rfl : b = b' := ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left two_pos (p.trans p'.symm))
  exact absurd (congrFun (glue_injective 0 (one (q.trans q'.symm))) 0) (by decide)
theorem flat : Flat := by
  rintro G T ((x | x) | x) <;> exact ⟨inferInstance, inferInstance, rfl⟩
end Rime.Estimates.Repair.Still.Keygen.Cd
