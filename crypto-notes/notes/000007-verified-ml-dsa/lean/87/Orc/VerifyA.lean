import Orc.Ntt
import Orc.EnvA
/-! The vector that the verifier on arrays hashes is the one of verifyProg. -/
namespace MlDsa.Orc
open Lean.Grind Sig Sig.NP Sig.Polys Sig.Encode MlDsa.Pm
open Sig.Codec (brv8 ζ ζ_pow_256)
open Problems (Key Mat tab rhoBytes)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Fips.poly Fips.nttInv simpleBitUnpack Sig.sumTo

theorem ofInts_shift (f : Nat → Int) : ofInts (fun j => f j * 2 ^ 13) = ofInts f * 8192 := ext_coeff fun j hj => by
  rw [CommSemiring.mul_comm _ (8192 : Rq), ofNat_eq, coeff, coeff, C_mul_f]
  show (ofInts fun j => f j * 2 ^ 13).coeff j = 8192 * (ofInts f).coeff j
  rw [ofInts, ofInts, coeff_ofCoeffs _ hj, coeff_ofCoeffs _ hj, Ring.intCast_mul, CommSemiring.mul_comm]
  rfl
theorem toq_ofCoeffs (c : Nat → Int) : toq (ofCoeffs c) = ofInts c := ext_coeff fun j hj => by
  rw [toq, map_coeff, ofInts, coeff_ofCoeffs _ hj, coeff_ofCoeffs _ hj]
theorem t1_lt (k : Key) (i j : Nat) : k.t1 i j < 2 ^ 10 := by
  have := Rounding.power2Round_spec (k.t.getD (256 * i + j) 0).val
  unfold Key.t1; omega
theorem rhoBytes_lt (ρ) : ∀ b ∈ rhoBytes ρ, b < 256 := fun _ m => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; omega
theorem pk_facts (k : Key) : k.pk.length = 2592 ∧ k.pk.take 32 = rhoBytes k.ρ ∧
    ∀ i, i < 8 → Codec.pkT1 k.pk i = ofInts fun j => k.t1 i j :=
  Codec.pk_roundtrip _ (rhoBytes_len _) (rhoBytes_lt _) _ (t1_lt k)
theorem pk_rho (k : Key) : Fips.rho k.pk = rhoBytes k.ρ := by
  rw [Fips.rho_eq (by rw [(pk_facts k).1]; decide) (by rw [(pk_facts k).2.1]; exact rhoBytes_lt _), (pk_facts k).2.1]

theorem length_w1 (w : Nat → Nat → Int) : (w1Encode w).length = 1024 := length_w1Encode w
theorem wOf_eq (k : Key) (σ : Bytes) (h : Nat → Nat → Bool) (A : Mat) (c : Nat → Int) {r j : Nat} (hr : r < 8) (hj : j < 256) :
    wOf k.pk σ h (tab 56 (hats A)) c r j =
      useHints A (fun i => ofInts fun j => k.t1 i j) (toq (ofCoeffs c)) (sigZ σ) h r j := by
  have H := fun n => isHom_slot (ψ := ζ) ζ_pow_256 n
  unfold wOf useHints
  dsimp only
  rw [range_get _ hr]
  refine congrArg _ (nttInv_coef (fun n hn => ?_) hj)
  have t : ofInts (fun j => (simpleBitUnpack 10 ((k.pk.drop (32 + 320 * r)).take 320) j : Int)) = ofInts fun j => k.t1 r j := by
    rw [← (pk_facts k).2.2 r hr, Codec.pkT1, List.drop_drop, Nat.mul_comm r]
  rw [poly_cast _ hn, Ring.intCast_sub, Ring.intCast_mul, ntt_hat _ hn, ntt_hat _ hn, ofInts_shift, t, intCast_sumTo, approx,
    (H _).map_sub, matVec, (H _).map_sumTo, toq_ofCoeffs, Semiring.mul_assoc, (H _).map_mul (ofInts c)]
  refine congrArg (· - _) (sumTo_congr fun s hs => ?_)
  rw [Ring.intCast_mul, range_get _ hs, ntt_hat _ hn, (H _).map_mul, tab, range_get _ (by omega : 7 * r + s < 56), hats, tab,
    range_get _ hn, Ring.intCast_natCast, cast_hat, show (7 * r + s) / 7 = r by omega, show (7 * r + s) % 7 = s by omega]
end MlDsa.Orc
