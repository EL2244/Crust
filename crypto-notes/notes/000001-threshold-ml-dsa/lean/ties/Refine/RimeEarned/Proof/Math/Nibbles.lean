import Refine.RimeEarned.Proof.Math.Pick
import Fips204.Proof.Forms
/-! # The bytes of high bits, and residues of numbers -/
noncomputable section
namespace Refine.RimeEarned.Picks
open Classical Finset Rust Fips204 RimeCapped
theorem pack_cons (a : Bits) (ha : a.length = 8) (r : Bits) :
    bitsToBytes (a ++ r) = Fin.ofNat 256 (bitsToInteger a) :: bitsToBytes r := by
  (rewrite [bitsToBytes_fun]; beta_reduce)
  rw [List.length_append, ha, show (8 + r.length + 7) / 8 = (r.length + 7) / 8 + 1 by omega, List.range_succ_eq_map, List.map_cons,
    List.map_map]
  congr 1
  · rw [part, Nat.mul_zero, List.drop_zero, ← ha, List.take_left]
  · refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, part]
    rw [show 8 * j.succ = a.length + 8 * j by omega, List.drop_length_add_append]
theorem two_nibbles : ∀ a < 16, ∀ b < 16, bitsToInteger (integerToBits a 4 ++ integerToBits b 4) = a + 16 * b := by decide +kernel
theorem pack_pairs (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 16) :
    bitsToBytes ((List.range (2 * n)).flatMap fun i => integerToBits (f i) 4) =
      (List.range n).map fun p => Fin.ofNat 256 (f (2 * p) + 16 * f (2 * p + 1)) := by
  induction n generalizing f with
  | zero => simp [bitsToBytes]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ_eq_map, List.range_succ_eq_map, List.range_succ_eq_map (n := n)]
    simp only [List.map_cons, List.flatMap_cons, List.map_map, List.flatMap_map, ← List.append_assoc]
    rw [pack_cons _ (by simp [integerToBits]), two_nibbles _ (hf _) _ (hf _)]
    congr 1
    exact ih (fun i => f (i + 2)) fun i => hf _
theorem range_blocks {α : Type} (n m : ℕ) (f : ℕ → α) :
    ((List.range n).flatMap fun l => (List.range m).map fun i => f (m * l + i)) = (List.range (m * n)).map f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append]; simp
theorem ofFn_range {α : Type} (n : ℕ) (f : ℕ → α) : (Vector.ofFn fun i : Fin n => f i).toList = (List.range n).map f := by
  rw [Vector.toList_ofFn]
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp
/-- w1Encode puts two values in a byte. -/
theorem w1_bytes {P : Params} (hP : P = ml65 ∨ P = ml87) (w : ℕ → ℤ) (hw : ∀ p, w p < 16) : w1Encode P (polys P.k w) =
    (List.range (128 * P.k)).map fun p => Fin.ofNat 256 ((w (2 * p)).toNat + 16 * (w (2 * p + 1)).toNat) := by
  have e : bitlen ((q - 1) / (2 * P.gamma2) - 1) = 4 := by rcases hP with rfl | rfl <;> decide +kernel
  rw [w1Encode, polys, ofFn_range P.k fun l => (Vector.ofFn fun i : Fin 256 => w (256 * l + i)), List.flatMap_map,
    ← range_blocks]
  refine List.flatMap_congr fun l _ => ?_
  rw [simpleBitPack, e, ofFn_range 256 fun i => w (256 * l + i), List.flatMap_map]
  refine (pack_pairs 128 (fun i => (w (256 * l + i)).toNat) fun i => by have := hw (256 * l + i); omega).trans ?_
  refine List.map_congr_left fun p _ => ?_
  rw [show 2 * (128 * l + p) = 256 * l + 2 * p by ring, Nat.add_assoc]
/-- One more byte, read from the end. -/
theorem residue_step (b : Bytes) {i : ℕ} (hi : i < b.length) (k : ℕ) :
    number (b.drop i) % k = (256 * (number (b.drop (i + 1)) % k) + (b[i]).val) % k := by
  rw [List.drop_eq_getElem_cons hi, number_cons, Nat.add_comm, Nat.add_mod, Nat.mul_mod, Nat.add_mod (256 * _), Nat.mul_mod 256 (_ % k),
    Nat.mod_mod]
end Refine.RimeEarned.Picks
