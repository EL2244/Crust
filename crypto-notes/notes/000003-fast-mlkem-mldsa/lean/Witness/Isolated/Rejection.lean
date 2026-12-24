import Witness.Claims.KemInputs
/-! # Two ciphertexts of ML-KEM-512 of which every key rejects one -/
set_option maxRecDepth 100000
namespace PQ.Isolated.Generation
open Spec Kem Kem.Claims Spec.Kem

abbrev P := p512

/-- Ciphertexts with u = 0. -/
def flat (b : Byte) : Bytes := zeros (ctSize P - 1) ++ [b]

theorem transforms_zero : ntt (List.replicate 256 (0 : Zq)) = List.replicate 256 0 ∧ nttInv (List.replicate 256 (0 : Zq)) = List.replicate 256 0 := by
  have z (i : Nat) : (List.replicate 256 (0 : Zq))[i]! = 0 := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  have p : Math.Kem.poly (fun _ => 0) = List.replicate 256 0 := by decide +kernel
  have f (n) : Math.Kem.forward (List.replicate 256 0) n = List.replicate 256 0 := by
    simp only [Math.Kem.forward, z, Fin.mul_zero, Fin.add_zero, Fin.sub_self, ite_self, p]
  have b (n) : Math.Kem.backward (List.replicate 256 0) n = List.replicate 256 0 := by
    simp only [Math.Kem.backward, z, Fin.mul_zero, Fin.add_zero, Fin.sub_self, ite_self, p]
  rw [Math.Kem.ntt_layers _ List.length_replicate, Math.Kem.nttInv_layers _ List.length_replicate]
  simp only [Math.Kem.lens, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl, f, b, List.map_replicate, Fin.mul_zero, and_self]

/-- Both decrypt to the same message under every key, so at most one of them is the encryption of that message. -/
theorem decrypt_flat (s : Bytes) : pkeDecrypt P s (flat 0) = pkeDecrypt P s (flat 1) := by
  have u : ∀ b ∈ [0, 1], ∀ i < P.k, (byteDecode P.du (piece (flat b) (32 * P.du) i)).map (decompress P.du) = List.replicate 256 0 := by
    simp only [Math.Kem.byteDecode_eq]; decide +kernel
  have e (f : Nat → Poly) : ∀ b ∈ [0, 1], dot P.k f (fun i => ntt ((byteDecode P.du (piece (flat b) (32 * P.du) i)).map (decompress P.du))) =
      dot P.k (fun _ => List.replicate 256 0) fun _ => List.replicate 256 0 := fun b hb => dot_congr fun i hi => by
    rw [u b hb i hi, transforms_zero.1, mul_comm']; exact multiply_zero ..
  have d : dot P.k (fun _ => List.replicate 256 0) (fun _ => List.replicate 256 0) = List.replicate 256 0 := by decide +kernel
  simp only [pkeDecrypt]
  rw [e _ 0 (by decide), e _ 1 (by decide), d, transforms_zero.2, Math.Kem.byteDecode_eq, Math.Kem.byteDecode_eq]
  decide +kernel

theorem rejections : ∀ c ∈ [0, 1], J (zWith 0 ++ flat c) ≠ J (zWith 1 ++ flat c) := by
  have d : ([0, 1].all fun c => Fast.hashed 136 31 (zWith 0 ++ flat c) 32 fun a => Fast.hashed 136 31 (zWith 1 ++ flat c) 32 fun b => a != b) = true := by
    decide +kernel
  simp only [Fast.hashed_eq, Nat.reduceLT, List.all_eq_true, bne_iff_ne] at d
  exact d

theorem parts {s ek h z : Bytes} (ls : s.length = 768) (le : ek.length = 800) (lh : h.length = 32) (lz : z.length = 32) :
    Spec.Kem.slice (s ++ ek ++ h ++ z) 0 (384 * P.k) = s ∧ ekOf P (s ++ ek ++ h ++ z) = ek ∧ hashOf P (s ++ ek ++ h ++ z) = h ∧
      Spec.Kem.slice (s ++ ek ++ h ++ z) (768 * P.k + 64) (768 * P.k + 96) = z := by
  unfold ekOf hashOf Spec.Kem.slice
  rw [show P.k = 2 from rfl]
  refine ⟨by simp [← ls], ?_, ?_, ?_⟩
  · rw [List.append_assoc (s ++ ek), List.take_left' (by simp; omega), List.drop_left' ls]
  · rw [List.take_left' (by simp; omega), List.drop_left' (by simp; omega)]
  · rw [List.take_of_length_le (by simp; omega), List.drop_left' (by simp; omega)]

/-- Keys that differ in z only give different results for one of the two ciphertexts. -/
theorem one_differs {s ek h : Bytes} (ls : s.length = 768) (le : ek.length = 800) (lh : h.length = 32)
    (ends : Ends P (seedOf P (ekOf P (s ++ ek ++ h ++ zWith 0))))
    (a : ∀ c ∈ [0, 1], ∃ K, Decaps P (s ++ ek ++ h ++ zWith 0) (flat c) K ∧ Decaps P (s ++ ek ++ h ++ zWith 1) (flat c) K) : False := by
  have p (z) := parts ls le lh (show (zWith z).length = 32 from rfl)
  simp only [Decaps, decapsWith, (p _).1, (p _).2.1, (p _).2.2.1, (p _).2.2.2] at a ends
  obtain ⟨A, e⟩ := ends
  have same : ∀ c ∈ [0, 1], flat c = pkeEncrypt P A ek (pkeDecrypt P s (flat c)) (G (pkeDecrypt P s (flat c) ++ h)).2 :=
    fun c hc => Classical.byContradiction fun n => by
      obtain ⟨K, ⟨_, e0, a0⟩, _, e1, a1⟩ := a c hc
      rw [encrypt_congr e0 e, ite_eq_left n] at a0
      rw [encrypt_congr e1 e, ite_eq_left n] at a1
      exact rejections c hc (a0.symm.trans a1)
  have s0 := same 0 (by decide)
  rw [decrypt_flat, ← same 1 (by decide)] at s0
  exact absurd (List.append_cancel_left s0) (by decide)

end PQ.Isolated.Generation
