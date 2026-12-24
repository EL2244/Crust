import Kem.Agree
/-! ML-KEM-1024 on arrays. -/
namespace Threshold.Kem
open KemArrays
attribute [local instance] kem

/-- Vectors have four entries. -/
def dot (u v : Nat → Poly) : Poly := add (add (add (mul (u 0) (v 0)) (mul (u 1) (v 1))) (mul (u 2) (v 2))) (mul (u 3) (v 3))
def cat (f : Nat → Bytes) : Bytes := f 0 ++ f 1 ++ f 2 ++ f 3
/-- Algorithm 14. -/
def encrypt (ek m r : Bytes) : Bytes :=
  let y := fun i => ntt (noise r i)
  cat (fun i => compress 11 (add (nttInv (dot (matrix (ek.drop 1536) · i) y)) (noise r (4 + i)))) ++
    compress 5 (add (add (nttInv (dot (fun i => decode (ek.drop (384 * i))) y)) (noise r 8)) (decompress 1 m))

theorem arrays_fit : Fits cat dot where
  η := ⟨rfl, rfl⟩
  cat f := by simp [cat, show Standards.Fips203.k = 4 from rfl, List.range_succ]
  dot f g (u : Fin 4 → _) h := by
    show _ = view (Standards.sum 4 u)
    rw [dot, show mul (f 0) (g 0) = view (u 0) from h (0 : Fin 4),
      show mul (f 1) (g 1) = view (u 1) from h (1 : Fin 4),
      show mul (f 2) (g 2) = view (u 2) from h (2 : Fin 4),
      show mul (f 3) (g 3) = view (u 3) from h (3 : Fin 4),
      Agree.MlKem.sum_last, Agree.MlKem.sum_last, Agree.MlKem.sum_last, sum_one]
    simp only [add_eq]; rfl
theorem samples : Samples sha3 sampleNTT noise where
  sample x := sample_eq _ x (congrFun (congrFun sha_128 x) 840) ((List.length_map _).trans List.length_range) fun _ m => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 m
    exact Nat.mod_lt _ (by decide)
  noise s N := (cbd_eq _).trans (by rw [On.noise, sha_256]; rfl)

theorem encrypt_eq (ek m r : Bytes) : On.encrypt sha3 ek m r = encrypt ek m r := KemArrays.encrypt_eq arrays_fit samples ek m r
theorem keyGen_eq (seed : Bytes) : keyGen seed =
    let g := G (seed.take 32 ++ [4])
    let s := fun i => ntt (noise (g.drop 32) i)
    let ek := cat (fun i => encode (add (dot (matrix (g.take 32) i) s) (ntt (noise (g.drop 32) (4 + i))))) ++ g.take 32
    (ek, cat (fun i => encode (s i)) ++ ek ++ H ek ++ seed.drop 32) := KemArrays.keyGen_eq arrays_fit samples sha_H sha_G seed
theorem decrypt_eq (dk c : Bytes) : decrypt dk c = compress 1 (sub (decompress 5 (c.drop 1408))
    (nttInv (dot (fun i => decode (dk.drop (384 * i))) fun i => ntt (decompress 11 (c.drop (352 * i)))))) := KemArrays.decrypt_eq arrays_fit dk c
theorem encaps_eq (ek m : Bytes) : encaps ek m =
    let g := G (m ++ H ek)
    (g.take 32, encrypt ek m (g.drop 32)) := by
  simp only [encaps, On.encaps, sha_H, sha_G, bind, pure, encrypt_eq]
theorem decaps_parts (dk c : Bytes) : decaps dk c =
    let m := decrypt dk c
    let g := G (m ++ (dk.drop 3104).take 32)
    if encrypt ((dk.drop 1536).take 1568) m (g.drop 32) = c then g.take 32 else J (dk.drop 3136 ++ c) := by
  simp only [decaps, On.decaps, sha_G, sha_256, bind, pure, encrypt_eq]; rfl
theorem checkKey_eq {ek : Bytes} (b : ∀ x ∈ ek.take 1536, x < 256) : checkKey ek =
    decide (ek.length = 1568 ∧ cat (fun i => encode (decode (ek.drop (384 * i)))) = ek.take 1536) := KemArrays.checkKey_eq arrays_fit b
end Threshold.Kem
