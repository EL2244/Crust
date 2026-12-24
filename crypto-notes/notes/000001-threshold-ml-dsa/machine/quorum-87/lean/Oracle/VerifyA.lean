import Oracle.Ntt
import Oracle.EnvA
/-! The vector that the verifier on arrays hashes is the one of verifyProg. -/
namespace Threshold.Orc
open Lean.Grind Sig Sig.NP Sig.Assemble Sig.Encode Threshold.Pm
open Sig.Stock (brv8 ζ ζ_pow_256)
open E2E (Key Mat tab rhoBytes)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Fips.poly Fips.ntt Fips.nttInv simpleBitUnpack Sig.sumTo

/-- Steps 9 and 10 of Algorithm 8 of FIPS 204. -/
def wOf (pk σ : Bytes) (h : Nat → Nat → Bool) (A : List (List Nat)) (c : Nat → Int) : Nat → Nat → Int :=
  let z := (List.range 7).map fun s => Fips.ntt (Fips.poly (sigZ σ s))
  let c := Fips.ntt (Fips.poly c)
  let w := (List.range 8).map fun r =>
    let t := Fips.ntt (Fips.poly fun j => simpleBitUnpack 10 ((pk.drop (32 + 320 * r)).take 320) j * 2 ^ 13)
    Fips.nttInv (Fips.poly fun j => Sig.sumTo 7 (fun s => (A[7 * r + s]![j]! : Int) * z[s]![j]!) - c[j]! * t[j]!)
  fun r j => MLDSA.useHint 261888 (h r j) w[r]![j]!

theorem range_get {α : Type} [Inhabited α] (f : Nat → α) {n i : Nat} (h : i < n) : ((List.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using h), List.getElem_map, List.getElem_range]
theorem wOf_sum (pk σ : Bytes) (h : Nat → Nat → Bool) (A : List (List Nat)) (c : Nat → Int) (r j : Nat) (hr : r < 8) (_ : j < 256) :
    wOf pk σ h A c r j = MLDSA.useHint 261888 (h r j) (Fips.nttInv (Fips.poly fun j =>
      ((List.range 7).map fun s => (A[7 * r + s]![j]! : Int) * (Fips.ntt (Fips.poly (sigZ σ s)))[j]!).sum - (Fips.ntt (Fips.poly c))[j]! *
        (Fips.ntt (Fips.poly fun j => simpleBitUnpack 10 ((pk.drop (32 + 320 * r)).take 320) j * 2 ^ 13))[j]!))[j]! := by
  simp only [wOf, range_get _ hr]
  simp [Sig.sumTo, List.range_succ, Int.add_assoc]
/-- The seed of the matrix in a key. -/
def rhoOf (pk : Bytes) : Bytes := OnLists.nats (OnLists.fit 32 pk).toList
theorem rhoOf_take {pk : Bytes} (l : 32 ≤ pk.length) (b : IsBytes (pk.take 32)) : rhoOf pk = pk.take 32 := by
  rw [rhoOf, OnLists.toList_fit l, OnLists.nats_bytes b]
theorem ofInts_shift (f : Nat → Int) : ofInts (fun j => f j * 2 ^ 13) = ofInts f * 8192 := ext_coeff fun j hj => by
  rw [CommSemiring.mul_comm _ (8192 : Rq), ofNat_eq, coeff, coeff, C_mul_f]
  show (ofInts fun j => f j * 2 ^ 13).coeff j = 8192 * (ofInts f).coeff j
  rw [ofInts, ofInts, coeff_ofCoeffs _ hj, coeff_ofCoeffs _ hj, Ring.intCast_mul, CommSemiring.mul_comm]
  rfl
theorem toq_ofCoeffs (c : Nat → Int) : toq (ofCoeffs c) = ofInts c := ext_coeff fun j hj => by
  rw [toq, map_coeff, ofInts, coeff_ofCoeffs _ hj, coeff_ofCoeffs _ hj]
theorem t1_lt (k : Key) (i j : Nat) : k.t1 i j < 2 ^ 10 := by
  have := MLDSA.power2Round_spec (k.t.getD (256 * i + j) 0).val
  unfold Key.t1; omega
theorem pk_facts (k : Key) : k.pk.length = 2592 ∧ k.pk.take 32 = rhoBytes k.ρ ∧
    ∀ i, i < 8 → Stock.pkT1 k.pk i = ofInts fun j => k.t1 i j :=
  Stock.pk_roundtrip _ (rhoBytes_len _) (E2E.rhoBytes_lt _) _ (t1_lt k)
theorem rhoOf_pk (k : Key) : rhoOf k.pk = rhoBytes k.ρ :=
  (rhoOf_take (by rw [(pk_facts k).1]; decide) ((pk_facts k).2.1 ▸ E2E.rhoBytes_lt _)).trans (pk_facts k).2.1

theorem length_w1 (w : Nat → Nat → Int) : (w1Encode w).length = 1024 := by
  rw [w1Encode_rows, length_flatMap_const _ _ 128 fun _ => length_simpleBitPack 4 _, List.length_range]
theorem wOf_eq (k : Key) (σ : Bytes) (h : Nat → Nat → Bool) (A : Mat) (c : Nat → Int) {r j : Nat} (hr : r < 8) (hj : j < 256) :
    wOf k.pk σ h (tab 56 (hats A)) c r j =
      useHints A (fun i => ofInts fun j => k.t1 i j) (toq (ofCoeffs c)) (sigZ σ) h r j := by
  have H := fun n => isHom_slot (ψ := ζ) ζ_pow_256 n
  unfold wOf useHints
  dsimp only
  rw [range_get _ hr]
  refine congrArg _ (nttInv_coef (fun n hn => ?_) hj)
  have t : ofInts (fun j => (simpleBitUnpack 10 ((k.pk.drop (32 + 320 * r)).take 320) j : Int)) = ofInts fun j => k.t1 r j := by
    rw [← (pk_facts k).2.2 r hr, Stock.pkT1, List.drop_drop, Nat.mul_comm r]
  rw [poly_cast _ hn, Ring.intCast_sub, Ring.intCast_mul, ntt_hat _ hn, ntt_hat _ hn, ofInts_shift, t, intCast_sumTo, approx,
    (H _).map_sub, matVec, (H _).map_sumTo, toq_ofCoeffs, Semiring.mul_assoc, (H _).map_mul (ofInts c)]
  refine congrArg (· - _) (sumTo_congr fun s hs => ?_)
  rw [Ring.intCast_mul, range_get _ hs, ntt_hat _ hn, (H _).map_mul, tab, range_get _ (by omega : 7 * r + s < 56), hats, tab,
    range_get _ hn, Ring.intCast_natCast, cast_hat, show (7 * r + s) / 7 = r by omega, show (7 * r + s) % 7 = s by omega]
end Threshold.Orc
