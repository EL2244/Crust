import Ogive.Statement.Vectors
import Fips204.Witness.Keccak
/-! # The lines of round.txt, by the kernel -/
noncomputable section
namespace Ogive.Ints
open Common Fips204.Twin
open Fips204.Keccak (shake256)
namespace Lines
/-- The output of SHAKE256, read from the number of its first m blocks. -/
theorem shake_eq (x : Bytes) (m i : ℕ) (h : i < 136 * m) : shake256 x i = .ofNat 256 (hN x m / 256 ^ i) :=
  Fips204.Keccak.shake256_form ▸ Fin.ext (sponge_eq 136 (by omega) _ (by decide) x m i h)
theorem digest_eq (γ : Grid) (A : ℕ) : γ.digest A =
    bytesOf 32 (hN ((List.range (2 * γ.h)).flatMap fun j => bytesOf 14 ((γ.weights A).take (j + 1)).sum) 1) :=
  List.ext_getElem (by simp [Grid.digest, bytesOf]) fun i h _ => by
    simp only [Grid.digest, bytesOf, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact shake_eq _ 1 _ (by simp [Grid.digest] at h; omega)
end Lines
open Lines

theorem roundVectors : RoundVectors := by
  simp only [RoundVectors, digest_eq]
  decide +kernel
end Ogive.Ints
