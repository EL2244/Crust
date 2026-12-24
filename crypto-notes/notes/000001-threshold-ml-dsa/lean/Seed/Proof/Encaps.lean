import Seed.Statement.Timelock
import Standards.Fips203.Lemmas
/-! On the parts of FIPS 203 in note 000014, the model's Encaps and Decaps are Algorithms 17 and 18. -/
namespace Seed.Timelock
open Standards Standards.Fips203
variable [ParameterSet]

theorem parts (a : 𝔹 (384 * k)) (b : 𝔹 (384 * k + 32)) (c d : 𝔹 32) (h) :
    let dk : 𝔹 (768 * k + 96) := (a ++ b ++ c ++ d).cast h
    slice dk 0 (384 * k) = a ∧ slice dk (384 * k) (768 * k + 32) = b ∧
    slice dk (768 * k + 32) (768 * k + 64) = c ∧ slice dk (768 * k + 64) (768 * k + 96) = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext1 <;> simp only [getElem_slice, Vector.getElem_cast, Vector.getElem_append] <;>
    split_ifs <;> first | omega | (congr 1; omega)

variable [Fips202.Functions]
variable (w : Word ≃ 𝔹 32) (e : Ek → 𝔹 (384 * k + 32)) (d : Keys.Vec → 𝔹 (384 * k)) (p : Kem (𝔹 (32 * (du * k + dv))))

/-- K-PKE.Encrypt, K-PKE.Decrypt, G, H and J of FIPS 203, where w, e and d give the bytes of words, keys and secrets. The
parts of key generation are those of p. -/
noncomputable def Kem.standard : Kem (𝔹 (32 * (du * k + dv))) := { p with
  enc := fun ek m r => (K_PKE.Encrypt (e ek) (w m) (w r)).getD 0
  dec := fun s c => w.symm (K_PKE.Decrypt (d s) c)
  G := fun m h => (Fips203.G (w m ++ w h)).map w.symm w.symm
  H := fun ek => w.symm (Fips203.H (e ek))
  J := fun z c => w.symm (Fips203.J (w z ++ c)) }

theorem encaps_standard (ek : Ek) (m : Word) {x} (h : ML_KEM.Encaps_internal (e ek) (w m) = some x) :
    (p.standard w e d).encaps ek m = (w.symm x.1, x.2) := by
  simp only [ML_KEM.Encaps_internal, bind_pure_comp, Option.map_eq_map, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  simp only [Kem.encaps, Kem.standard, Prod.map, Equiv.apply_symm_apply, hc, Option.getD_some]

theorem decaps_standard (x : Ek × Keys.Vec) (z : Word) (c) {K}
    (h : ML_KEM.Decaps_internal ((d x.2 ++ e x.1 ++ Fips203.H (e x.1) ++ w z).cast (by omega)) c = some K) :
    (p.standard w e d).decaps x z c = w.symm K := by
  simp only [ML_KEM.Decaps_internal, parts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c', hc, h⟩ := h
  simp only [Kem.decaps, Kem.encaps, Kem.standard, Prod.map, Equiv.apply_symm_apply, hc, Option.getD_some]
  by_cases q : c' = c
  · rw [if_neg (not_not.2 q.symm)] at h; rw [if_pos q]; exact congrArg _ (Option.some.inj h)
  · rw [if_pos (Ne.symm q)] at h; rw [if_neg q]; exact congrArg _ (Option.some.inj h)

end Seed.Timelock
