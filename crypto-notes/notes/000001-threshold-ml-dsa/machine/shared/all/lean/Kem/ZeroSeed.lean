import Kem.Spec
import Lang.KeccakProofA
/-! The key of the seed of zeros, in a form that the kernel evaluates. -/
namespace Threshold.Kem
open Threshold.Lang Threshold.Keccak
open Sig.Encode (simpleBitUnpack)

def flatF (A : State) : State := (List.range 24).foldl (fun A n => (Kp.roundList A (roundConstant n)).toArray) A
def flatAbsorb (rate : Nat) : Nat → State → Bytes → State
  | 0, A, _ => A
  | n + 1, A, P => flatAbsorb rate n (flatF (xorBlock A (P.take rate))) (P.drop rate)
def flatSha (rate d n : Nat) (M : Bytes) : Bytes := (List.range n).map fun p =>
  byte (Nat.repeat flatF (p / rate) (flatAbsorb rate ((pad rate d M).length / rate) (Array.replicate 25 0) (pad rate d M))) (p % rate)
theorem f_flat : f = flatF := funext fun A => congrArg (List.foldl · A _) (funext fun A => funext (Kp.round_eq A))
theorem absorb_flat (rate n : Nat) : ∀ A P, absorb rate n A P = flatAbsorb rate n A P := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => intro A P; rw [absorb, flatAbsorb, ih, f_flat]
theorem sha_flat : sha = flatSha := by
  funext rate d n M; simp only [sha, flatSha, ← absorb_flat, ← f_flat]; rfl
/-- The entries of poly f. -/
def entry (f : Nat → Nat) (j : Nat) : Nat := if j < 256 then f j % q else 0
theorem get_poly (f : Nat → Nat) (j : Nat) : (poly f)[j]! = entry f j := by
  rw [get_eq, entry]; split
  · next h => exact rd_poly f h
  · next h => exact rd_of_le (by rw [size_poly]; omega)
def flatFwd (w : Nat → Nat) : Nat → Nat → Nat
  | 0 => w
  | l + 1 => entry fun j => let len := 128 / 2 ^ l; let z := zeta (128 / len + j / (2 * len))
    if j % (2 * len) < len then flatFwd w l j + z * flatFwd w l (j + len) else flatFwd w l (j - len) + (q - 1) * (z * flatFwd w l j)
theorem get_fwdTo (w : Poly) : ∀ l j, (fwdTo w l)[j]! = flatFwd (w[·]!) l j
  | 0, _ => rfl
  | l + 1, j => by simp only [fwdTo, fwd, get_poly, flatFwd, get_fwdTo w l]
theorem nibble (v : Bytes) (j : Nat) : simpleBitUnpack 4 v j = simpleBitUnpack 4 (v.drop (j / 2)) (j % 2) := by
  rw [simpleBitUnpack, simpleBitUnpack, KCode.bits_drop, List.drop_drop, show 8 * (j / 2) + j % 2 * 4 = j * 4 by omega]
theorem noise_eq (s : Bytes) (b : Nat) : noise s b = poly fun j => let x := simpleBitUnpack 4 ((PRF s b).drop (j / 2)) (j % 2)
    x % 2 + x / 2 % 2 + (q - 1) * (x / 4 % 2 + x / 8) := by simp only [noise, ← nibble]
theorem first_entry (p : Poly) : simpleBitUnpack 12 (encode p) 0 = p[0]! % 2 ^ 12 := by
  rw [bitUnpack_eq, encode, bitPack_eq, Pm.unpack_pack (by decide) (by decide)]
theorem zero_seed {n : Nat} (h : 384 ≤ n) : (keyGen (.replicate 64 0)).1.take n ≠ .replicate n 0 := fun e => by
  generalize hs : List.replicate 64 0 = s at e
  have z := congrArg (fun x => simpleBitUnpack 12 (x.take 384) 0) e
  simp only [keyGen_eq, cat, List.append_assoc, List.take_take, Nat.min_eq_left h, List.take_left' (length_encode _), List.take_replicate, first_entry] at z
  revert z
  simp only [add, dot, mul, matrix, sampleNTT, noise_eq, ntt_eq, get_fwdTo, get_poly, G, PRF, XOF, sha_flat]
  subst hs
  decide +kernel
end Threshold.Kem
