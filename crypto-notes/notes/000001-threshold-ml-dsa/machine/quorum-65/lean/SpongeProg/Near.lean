import SpongeProg.Kit
import Sponge.OKemFacts
import Kem.Honest
import Oracle.Octets
/-! On keys, coins and ciphertexts of the right form, ML-KEM reads the named points only. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Classical
open Lang (Oracle)
open Kem (bytes_append bytes_take bytes_drop)
open Kem.Ora (H G J noise matrix encrypt length_H length_G H_bytes G_bytes)
variable {O O' : Oracle}
theorem stream_near {d x n} (k : ∀ j, j < (n + 63) / 64 → O (d, x, j) = O' (d, x, j)) : Lang.stream O d x n = Lang.stream O' d x n :=
  congrArg (List.take n) (Sig.Encode.flatMap_congr' fun j m => congrArg Chunk.bytes (k j (List.mem_range.1 m)))
theorem bytes_one {b : Nat} (h : b < 256) : IsBytes [b] := fun _ m => List.mem_singleton.1 m ▸ h
theorem spot_in {t j : Nat} {x : Bytes} (ht : t < 256) (b : IsBytes x) (l : x.length < 1600) (hj : j < 16) :
    TPt (.shake128, .replicate 168 0 ++ t :: x, j) :=
  ⟨bytes_append (fun _ m => List.eq_of_mem_replicate m ▸ by decide) (bytes_append (bytes_one ht) b),
    .inl ⟨rfl, by rw [List.length_append, List.length_replicate, List.length_cons]; omega, hj⟩⟩
variable (h : ∀ p, JPt p ∨ TPt p → O p = O' p)
include h
theorem G_near {x : Bytes} (b : IsBytes x) (l : x.length < 1600) : G O x = G O' x :=
  stream_near fun _ j => h _ (.inr (spot_in (by decide) b l (by omega)))
theorem H_near {ek : Bytes} (e : Octs 1184 ek) : Kem.Ora.H O ek = Kem.Ora.H O' ek :=
  stream_near fun _ j => h _ (.inr (spot_in (by decide) e.2 (by have := e.1; omega) (by omega)))
theorem noise_near {s : Bytes} (e : Octs 32 s) (b : Nat) (l : b < 256) : noise O s b = noise O' s b := by
  have y := bytes_append e.2 (bytes_one l)
  have n : (s ++ [b]).length = 33 := by rw [List.length_append, e.1]; rfl
  have k : Kem.Ora.PRF O s b = Kem.Ora.PRF O' s b := stream_near fun j _ =>
    h _ (if z : j = 0 then .inl ⟨rfl, z, y, .inl n⟩ else .inr ⟨y, .inr ⟨rfl, n, by dsimp only; omega⟩⟩)
  unfold noise
  rw [k]
theorem matrix_near {ρ : Bytes} (e : Octs 32 ρ) (i j : Nat) (a : i < 256) (b : j < 256) : matrix O ρ i j = matrix O' ρ i j := by
  have k : Kem.Ora.XOF O (ρ ++ [j, i]) = Kem.Ora.XOF O' (ρ ++ [j, i]) := stream_near fun _ _ =>
    h _ (.inr ⟨bytes_append e.2 (bytes_append (bytes_one b) (bytes_one a)), .inl ⟨rfl, by
      show (ρ ++ [j, i]).length < _
      rw [List.length_append, e.1]; exact (by decide : 32 + 2 < 1800), by dsimp only; omega⟩⟩)
  unfold matrix Kem.Ora.sampleNTT
  rw [k]
omit h in
theorem halves (x : Bytes) : Octs 32 ((G O x).take 32) ∧ Octs 32 ((G O x).drop 32) :=
  ⟨⟨by rw [List.length_take, length_G]; rfl, bytes_take (G_bytes _) _⟩, by rw [List.length_drop, length_G], bytes_drop (G_bytes _) _⟩
attribute [local irreducible] G H J noise matrix Kem.ntt Kem.nttInv Kem.add Kem.mul Kem.encode Kem.decode Kem.compress Kem.decompress
theorem encrypt_near {ek r : Bytes} (e : Octs 1184 ek) (m : Bytes) (c : Octs 32 r) : encrypt O ek m r = encrypt O' ek m r := by
  have a := matrix_near h (ρ := ek.drop 1152) ⟨by rw [List.length_drop, e.1], bytes_drop e.2 _⟩
  simp (disch := decide) only [encrypt, Kem.cat, Kem.dot, a, noise_near h c]
theorem keyGen_near {seed : Bytes} (s : Octs 64 seed) : Kem.Ora.keyGen O seed = Kem.Ora.keyGen O' seed := by
  have g := G_near h (bytes_append (bytes_take s.2 32) (bytes_one (b := 3) (by decide))) (by simp; omega)
  have a := matrix_near h (halves (O := O') (seed.take 32 ++ [3])).1
  have b := noise_near h (halves (O := O') (seed.take 32 ++ [3])).2
  have e : (Kem.Ora.keyGen O seed).1 = (Kem.Ora.keyGen O' seed).1 := by
    simp (disch := decide) only [Kem.Ora.keyGen_eq, Kem.cat, Kem.dot, g, a, b]
  refine Prod.ext e ?_
  rw [Kem.Ora.dk_eq, Kem.Ora.dk_eq, e, H_near h ⟨Kem.Ora.length_ek _, Kem.Ora.ek_bytes _⟩]
  simp (disch := decide) only [Kem.Ora.secret, Kem.cat, g, b]
theorem encaps_near {ek m : Bytes} (e : Octs 1184 ek) (c : Octs 32 m) : Kem.Ora.encaps O ek m = Kem.Ora.encaps O' ek m := by
  rw [Kem.Ora.encaps_eq, Kem.Ora.encaps_eq]
  dsimp only
  rw [H_near h e, G_near h (bytes_append c.2 (H_bytes _)) (by rw [List.length_append, c.1, length_H]; decide), encrypt_near h e _ (halves _).2]
theorem decaps_near {dk c : Bytes} (d : Octs 2400 dk) (e : Octs 1088 c) : Kem.Ora.decaps O dk c = Kem.Ora.decaps O' dk c := by
  have j : J O (dk.drop 2368 ++ c) = J O' (dk.drop 2368 ++ c) := by
    unfold J
    exact stream_near fun _ _ => h _ (.inl ⟨rfl, by dsimp only; omega, bytes_append (bytes_drop d.2 _) e.2, .inr (by
      show (dk.drop 2368 ++ c).length = _
      rw [List.length_append, List.length_drop, d.1, e.1])⟩)
  have m : IsBytes (Kem.decrypt dk c) := by rw [Kem.decrypt_eq]; exact Kem.compress_bytes _ _
  rw [Kem.Ora.decaps_parts, Kem.Ora.decaps_parts]
  dsimp only
  rw [j, G_near h (bytes_append m (bytes_take (bytes_drop d.2 _) _)) (by
      rw [List.length_append, Kem.length_decrypt, List.length_take]; omega),
    encrypt_near h ⟨by rw [List.length_take, List.length_drop, d.1]; rfl, bytes_take (bytes_drop d.2 _) _⟩ _ (halves _).2]
omit h
theorem check_keyGen (seed : Bytes) : Kem.checkKey (Kem.Ora.keyGen O seed).1 = true :=
  Kem.Ora.keyGen_eq O seed ▸ Kem.check_cat (fun _ => Kem.add_poly ..) (Kem.Ora.length_rho seed)
theorem kem_good {γ : Rat} (k : ¬ ∃ x c, (Perm.mlkemAt O).gen.Supp x ∧ γ < ((Perm.mlkemAt O).enc x.1).Pr fun r => decide (r.1 = c)) :
    ∃ δ, (Perm.mlkemAt O).toKem.Good δ γ :=
  ⟨_, (PF.mass_map _ _).trans (Orc.octets_mass 64), fun _ => (PF.mass_map _ _).trans (@PF.unifT_mass _ _ ⟨fun _ => 0⟩),
    fun _ hx => by obtain ⟨s, _, rfl⟩ := Dist.supp_map hx; exact check_keyGen s, Rat.le_refl, fun x hx c => by
      refine Eq.mp ?_ (Rat.not_lt.1 fun l => k ⟨x, c, hx, l⟩)
      exact congrArg (· ≤ γ) (congrArg (Dist.Pr _) (funext fun _ => decide_eq_decide.2 Iff.rfl))⟩
end Threshold.Moulin.Ora
