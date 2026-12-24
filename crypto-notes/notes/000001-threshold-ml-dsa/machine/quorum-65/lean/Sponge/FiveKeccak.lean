import Sponge.FiveSpot
import Sponge.OKemGives
/-! Over Keccak-f, ML-KEM on the five functions is ML-KEM of FIPS 203. -/
namespace Threshold.Sponge.Five
open Skel
attribute [local irreducible] sponge Kem.sha Kem.Ora.sha

theorem H_keccak : Kem.Ora.H (sponge keccakF) = Kem.H := funext fun _ => sha_keccak (.inr (.inr (.inl ⟨rfl, rfl⟩))) _
theorem G_keccak : Kem.Ora.G (sponge keccakF) = Kem.G := funext fun _ => sha_keccak (.inr (.inr (.inr ⟨rfl, rfl⟩))) _
theorem J_keccak : Kem.Ora.J (sponge keccakF) = Kem.J := funext fun _ => sha_keccak (.inr (.inl ⟨rfl, rfl⟩)) _
theorem noise_keccak : Kem.Ora.noise (sponge keccakF) = Kem.noise := funext fun s => funext fun b => by
  have e : Kem.Ora.PRF (sponge keccakF) s b = Kem.PRF s b := sha_keccak (.inr (.inl ⟨rfl, rfl⟩)) _
  unfold Kem.Ora.noise Kem.noise
  rw [e]
theorem matrix_keccak {ρ : Bytes} (h : ρ.length ≤ 32) : Kem.Ora.matrix (sponge keccakF) ρ = Kem.matrix ρ := funext fun i => funext fun j => by
  have e : Kem.Ora.XOF (sponge keccakF) (ρ ++ [j, i]) = Kem.XOF (ρ ++ [j, i]) :=
    sha_keccak (.inl ⟨rfl, rfl, by rw [List.length_append]; show _ + 2 < _; omega⟩) _
  unfold Kem.Ora.matrix Kem.matrix Kem.Ora.sampleNTT Kem.sampleNTT
  rw [e]
theorem encrypt_keccak {ek : Bytes} (h : ek.length ≤ 1184) (m r : Bytes) : Kem.Ora.encrypt (sponge keccakF) ek m r = Kem.encrypt ek m r := by
  unfold Kem.Ora.encrypt Kem.encrypt
  rw [noise_keccak, matrix_keccak (by rw [List.length_drop]; omega)]
theorem keyGen_keccak (seed : Bytes) : Gives (sponge keccakF) (KemO.keyGen seed) (Kem.keyGen seed) := by
  have e : Kem.Ora.keyGen (sponge keccakF) seed = Kem.keyGen seed := by
    rw [Kem.Ora.keyGen_eq, Kem.keyGen_eq]
    dsimp only
    rw [noise_keccak, G_keccak, H_keccak, matrix_keccak (List.length_take_le ..)]
  exact e ▸ Kem.Ora.keyGen_gives _ seed
theorem encaps_keccak {ek : Bytes} (h : ek.length ≤ 1184) (m : Bytes) : Gives (sponge keccakF) (KemO.encaps ek m) (Kem.encaps ek m) := by
  have e : Kem.Ora.encaps (sponge keccakF) ek m = Kem.encaps ek m := by
    rw [Kem.Ora.encaps_eq, Kem.encaps_eq]
    dsimp only
    rw [G_keccak, H_keccak, encrypt_keccak h]
  exact e ▸ Kem.Ora.encaps_gives _ ek m
theorem decaps_keccak (dk c : Bytes) : Gives (sponge keccakF) (KemO.decaps dk c) (Kem.decaps dk c) := by
  have e : Kem.Ora.decaps (sponge keccakF) dk c = Kem.decaps dk c := by
    rw [Kem.Ora.decaps_parts, Kem.decaps_parts]
    dsimp only
    rw [G_keccak, J_keccak, encrypt_keccak (List.length_take_le ..)]
  exact e ▸ Kem.Ora.decaps_gives _ dk c
end Threshold.Sponge.Five
