import Refine.OwnKeys.Main
import Refine.OwnKeys.Proof.Game
import Seed.OwnKeys.Main
/-! # The bound on secrecy, at the crate's types and on the code

secrecy_here is the bound of Seed.OwnKeys.secrecy at the crate's types and numbers. It speaks of the model alone.
secrecy_code carries it to the game on bytes that the translated code plays (Refine.OwnKeys.Game). At N = 100 and
q = 2^64 the terms besides the KEM's sum to less than 2^-181. -/
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Rust Seed Seed.OwnKeys
variable {N : ℕ}

theorem secrecy_here (k : MlKem) (hN : N ≤ 128) (𝒜 : Adversary N Value Word Long Place Long Key Key) (q : ℕ)
    (hq : 𝒜.Calls (· matches .announce _ | .seed _ | .expand _ | .mask _ | .wrap _ | .verdict ..) q) :
    |guess point k 𝒜 true - guess point k 𝒜 false| ≤
      ∑ j, (k.cca (toCca point k 𝒜 j) true - k.cca (toCca point k 𝒜 j) false) + N * k.fails +
        3 * N * q / 2 ^ 256 + q / 3329 ^ 21 + (q + 3329 ^ 21) / 2 ^ 512 := by
  have h := secrecy point k (fun j h => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega) 𝒜 q (by convert hq using 2 with u; cases u <;> rfl)
  have v : Fintype.card Value = 3329 ^ 21 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [v, card_array, card_array] at h
  have e1 : ((256 ^ (32#usize).val : ℕ) : ℝ) = 2 ^ 256 := by
    norm_num
  have e2 : ((256 ^ (64#usize).val : ℕ) : ℝ) = 2 ^ 512 := by
    rw [show (64#usize).val = 64 from rfl, show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  rwa [e1, e2, Nat.cast_pow, Nat.cast_ofNat] at h

set_option exponentiation.threshold 600 in
theorem secrecy_code (hN : N ≤ 128) (k : MlKem) (cx : Long) : OnBytes.Hidden hN k cx := by
  intro X hX 𝒜 q hq
  have h := secrecy_here k hN (OnBytes.reduction cx 𝒜) q (OnBytes.calls_reduction cx 𝒜 q hq)
  have h1 := OnBytes.close hN k cx X true hX 𝒜 q hq
  have h2 := OnBytes.close hN k cx X false hX 𝒜 q hq
  rw [show (3 * N + 2 : ℝ) * q / 2 ^ 256 = 3 * N * q / 2 ^ 256 + q / 2 ^ 256 + q / 2 ^ 256 by ring]
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, h1.1, h1.2, h2.1, h2.2]
theorem tables_covered (hN : N ≤ 128) : OnBytes.Covers hN := OnBytes.covers hN
end Refine.OwnKeys
