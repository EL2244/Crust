import Refine.RimeEarned.Witness.Plain.Public
import Refine.Mldsa.Proof.Pack
/-! # A packed vector of equal entries -/
noncomputable section
namespace Refine.RimeEarned.Plain
open Finset Fips204 Rust RimeCapped
theorem packed_length (m n : ℕ) (v : ℕ → ℤ) : (packed m n v).length = 32 * m * n := by
  rw [packed, length_flatMap_const _ _ (32 * m) fun w => by rw [simpleBitPack_length, Mldsa.bitlen_mask], Vector.length_toList]
theorem packed_congr {m n : ℕ} {u v : ℕ → ℤ} (h : ∀ p < 256 * n, u p = v p) : packed m n u = packed m n v := by
  rw [packed, packed, show polys n u = polys n v from Vector.ext fun l hl => Vector.ext fun t ht => by
    simp only [polys, Vector.getElem_ofFn]; exact h _ (by omega)]
theorem unpacked_packed {m p : ℕ} {v : ℤ} (hv : 0 ≤ v ∧ v.toNat < 2 ^ m) (hp : p < 1792) : unpacked m (packed m 7 fun _ => v) p = v := by
  let w : R := .ofFn fun _ => v
  have := Nat.mod_lt p (show 0 < 256 by norm_num)
  have e := congrArg (·[p % 256]) (simpleBitUnpack_pack w (2 ^ m - 1) fun i => by
    simpa only [w, Fin.getElem_fin, Vector.getElem_ofFn, Mldsa.bitlen_mask] using hv)
  simp only [simpleBitUnpack, Vector.getElem_ofFn, Mldsa.bitlen_mask] at e
  have f : (polys 7 fun _ => v).toList = List.replicate 7 w := by rw [polys, Vector.toList_ofFn, List.ofFn_const]
  have l : (bytesToBits (simpleBitPack w (2 ^ m - 1))).length = 256 * m := by
    rw [bytesToBits, length_flatMap_const _ _ 8 fun _ => by simp [integerToBits], simpleBitPack_length, Mldsa.bitlen_mask]; ring
  rw [unpacked, packed, f, bytesToBits, List.flatMap_assoc, List.flatMap_replicate, ← bytesToBits,
    show m * p = (bytesToBits (simpleBitPack w (2 ^ m - 1))).length * (p / 256) + p % 256 * m by
      rw [l]; conv_lhs => rw [← Nat.div_add_mod p 256]
      ring, part_copies _ (by rw [l]; nlinarith) _ _ (by omega), e]
  exact Vector.getElem_ofFn _
theorem times_none (z : R) : times z 0 = 0 := funext fun p => by simp [times]
end Refine.RimeEarned.Plain
