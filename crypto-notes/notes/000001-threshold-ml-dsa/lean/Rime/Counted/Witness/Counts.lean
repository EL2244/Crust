import Rime.Counted.Numbers
import Rime.Counted.Witness.Claims
/-! # Witness: the example counts and prices are met together with the hypotheses -/
open Cost Rime.Counted.Numbers Rime.Encoding
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Witness
open Finset Rime
open Common (Bytes)
open Cost.Data (code)
open Cost.Met (fun_size bytes_size)

/-- At each row a world with t - 1 corrupt parties, five counts of 2^64 and ML-DSA-87 as code meets the hypotheses and the
example counts. The prices are met as numbers, and are not shown to be true prices. -/
theorem counts_met (m h e : ℕ) (hm : m ≤ 72) (hh : h ≤ 128) : ∀ ρ ∈ Rime.rows, ∀ (k : Kit) F suite weak,
    ∃ (W₀ : World ρ.n) (U : _) (dl : _) (D : _),
      let x : Caps := ⟨ρ, W₀, k, suite, Shake.Stock.scheme _, U, dl, weak, 2 ^ m, 2 ^ 23, 16206, 2 ^ 15, 511, 2 ^ h, 1 / 2 ^ 1000⟩
      Hyps x D ∧ Chosen x ∧ Within x m ∧ Priced ⟨2 ^ 24, 2 ^ 32, 2 ^ 40, 2 ^ 32, 2 ^ 28, 2 ^ e, 2 ^ e, 2 ^ 20⟩ e ∧
      #W₀.C = ρ.t - 1 ∧ W₀.prf = F ∧ W₀.qG = 2 ^ 64 ∧ W₀.qRun = 2 ^ 64 ∧ W₀.qOff = 2 ^ 64 ∧ W₀.qC = 2 ^ 64 ∧ W₀.qS = 2 ^ 64 := by
  intro ρ hρ k F suite weak
  obtain ⟨t1, tn⟩ := (by decide : ∀ ρ ∈ Rime.rows, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) ρ hρ
  let s : Fin ρ.n := ⟨0, by omega⟩
  obtain ⟨C, sub, card⟩ := exists_subset_card_eq (s := univ.erase s) (n := ρ.t - 1) (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  have : 2 ^ m ≤ 2 ^ 72 := Nat.pow_le_pow_right (by decide) hm
  have : 2 ^ h ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) hh
  obtain ⟨U, dl, D, H, c⟩ := claims.1.2 ρ hρ ⟨C, s, Shake.marks Shake.Stock.pad Bytes, k.kem, F, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64⟩
    k suite weak (by dsimp only; omega) (fun q => notMem_erase s univ (sub q)) (by dsimp only; omega) (by dsimp only; omega)
    (2 ^ m) (2 ^ 23) 511 (2 ^ h) (by omega) (by decide)
  exact ⟨_, U, dl, D, H, c, ⟨le_rfl, le_rfl, show 511 < 2 ^ 9 by decide, le_rfl, show 16206 ≤ 2 ^ 14 by decide, le_rfl⟩,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, card, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- A move of the example length holds each request to reveal with a context and a message of 2^16 bytes together. -/
theorem request_bits (x : Caps) (hρ : x.ρ ∈ Rime.rows) (m : ℕ) (hm : m < 2 ^ 256) (u S cms padded) (ctx M : Bytes)
    (h : ctx.length + M.length ≤ 2 ^ 16) : (code (.inr (.request m (.reveal u S cms padded ctx M)) : Call x)).size ≤ 2 ^ 23 := by
  obtain ⟨n5, b, kb⟩ := (by decide : ∀ ρ ∈ Rime.rows, ρ.n ≤ 5 ∧ Rime.bits 1 ≤ 13 ∧ ρ.K ≤ 250) _ hρ
  have w : (code padded).size ≤ x.ρ.K * (23041 + 1) + 1 := fun_size padded fun i => (fun_size (b := 14) (padded i) fun j => by
    have : (padded i j).val.size ≤ Rime.bits 1 := Nat.size_le.2 (ZMod.val_lt _)
    show (padded i j).val.size + 1 ≤ 14; omega).trans (by norm_num)
  have c : (code cms).size ≤ x.ρ.n * (514 + 1) + 1 := fun_size cms fun i => (b_size (n := 64) (cms i)).le
  have s : (setNo S.1).size ≤ 8 := Nat.size_le.2 (by
    have : setNo S.1 ≤ x.ρ.n * 2 ^ 4 := (sum_le_card_nsmul S.1 _ (2 ^ 4) fun i _ => Nat.pow_le_pow_right (by decide) (by
      have : i.val < x.ρ.n := i.2; omega)).trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans (Fintype.card_fin _).le))
    omega)
  have := Nat.size_le.2 hm; have := b_size (n := 64) u; have := Cost.bytes_size ctx; have := Cost.bytes_size M
  show Nat.size 1 + 1 + (Nat.size 5 + 1 + (m.size + 1 + (Nat.size 2 + 1 + ((code u).size + ((setNo S.1).size + 1 +
    ((code cms).size + ((code padded).size + ((code ctx).size + (code M).size + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 ≤ _
  rw [show Nat.size 1 = 1 from rfl, show Nat.size 5 = 3 from rfl, show Nat.size 2 = 2 from rfl]; omega
end Rime.Counted.Witness
