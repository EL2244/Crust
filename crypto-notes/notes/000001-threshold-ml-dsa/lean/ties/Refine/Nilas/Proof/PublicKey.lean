import Refine.Nilas.Values
import Refine.Mldsa.Proof.Keys
import Fips204.Proof.Model
import Rust.Std.Spec

/-! # The encoded public key -/

namespace Refine.Nilas
open Aeneas Aeneas.Std Result Common Rust nilas

/-- SimpleBitPack of six polynomials with values below 1,024 is the flat packing at ten bits. -/
theorem pack_ten (w : Vector Fips204.R 6) (h : ∀ (i : Fin 6) (j : Fin 256), 0 ≤ w[i][j] ∧ w[i][j] < 1024) :
    (w.toList.flatMap fun x => Fips204.simpleBitPack x (2 ^ (Fips204.bitlen (q - 1) - Fips204.d) - 1)) =
      bitPack 10 fun i => (Fips204.toVec w i).toNat := by
  have ten : Fips204.bitlen (2 ^ (Fips204.bitlen (q - 1) - Fips204.d) - 1) = 10 := Fips204.bitlens.2.1
  let v : Vec 6 ℕ := fun i => (Fips204.toVec w i).toNat
  have hv : ∀ i, v i < 2 ^ 10 := fun i => by
    have := h i.divNat i.modNat
    simp only [v, Fips204.toVec]; omega
  have row : ∀ x ∈ w.toList, Fips204.simpleBitPack x (2 ^ (Fips204.bitlen (q - 1) - Fips204.d) - 1) =
      bitPack 10 fun j : Fin 256 => x[j].toNat := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hi' : i < 6 := by simpa using hi
    rw [Fips204.simpleBitPack_eq _ _ fun j => ?_, ten]
    have := h ⟨i, hi'⟩ j
    rw [ten]; simp only [Vector.getElem_toList, Fin.getElem_fin] at this ⊢; omega
  rw [List.flatMap_congr row]
  refine Eq.trans ?_ (Fips204.flatMap_bitPack 10 v hv)
  have : w.toList = List.ofFn fun i : Fin 6 => w[i] :=
    List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_ofFn, Vector.getElem_toList, Fin.getElem_fin]
  rw [this, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => congrArg _ (funext fun j => ?_)
  simp only [Fips204.Ntt.elt, v, Fips204.toVec]
  have h := finProdFinEquiv.symm_apply_apply (i, j)
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [h.1, h.2]

/-- pkEncode of the high parts of a vector is the games' encoding of its key. -/
theorem pkEncode_high (rho : Rho) (A : Mat) (T : Vector Fips204.Rq 6) :
    Fips204.pkEncode Fips204.ml65 (List.ofFn rho) (T.map (·.map fun x => (Fips204.power2Round x).1)) =
      (PK.of (rho, A) (Fips204.toVec T)).encode := by
  have at' (i : Fin 6) (j : Fin 256) :
      (T.map (·.map fun x => (Fips204.power2Round x).1))[i][j] = (Fips204.power2Round T[i][j]).1 := by simp
  (rewrite [Fips204.pkEncode_fun, PK.encode_fun]; beta_reduce; unfold PK.of)
  refine congrArg (List.ofFn rho ++ ·) ((pack_ten _ fun i j => ?_).trans (congrArg _ (funext fun i => ?_)))
  · rw [at']; have := Fips204.power2Round_spec T[i][j]; exact ⟨this.2.1, this.2.2.1⟩
  · have := Fips204.power2Round_spec T[i.divNat][i.modNat]
    have e : (Fips204.power2Round T[i.divNat][i.modNat]).1 =
        ((Fips204.toVec T i).val - modpm (Fips204.toVec T i).val 8192) / 8192 := by rewrite [Fips204.power2Round_fun]; rfl
    have h1 := this.2.1
    have h2 := this.2.2.1
    simp only [Fips204.toVec] at e ⊢
    rw [at', high_form, Fin.val_ofNat]
    simp only [Fips204.toVec]
    rw [← e]; omega

theorem toVec_vq (v : List Words) (n : ℕ) : Fips204.toVec (Refine.Mldsa.vq v n) = modQ n v := by
  funext i
  simp only [Fips204.toVec, Refine.Mldsa.vq, Refine.Mldsa.rq, modQ, nat, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl

theorem allRed_of_within {n : ℕ} {v : List Words} (hl : n ≤ v.length) (h : Within q n v) : Refine.Mldsa.AllRed v n :=
  ⟨hl, fun i hi j hj => by
    have := h (256 * i + j) (by omega)
    rwa [nat, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at this⟩

theorem encode_length (k : PK) : k.encode.length = 1952 := by
  rw [PK.encode_form, List.length_append, bitPack, List.length_ofFn, List.length_ofFn]

/-- split_public writes the games' encoding of the key with the vector t. -/
theorem split_key_spec (rho : Std.Array U8 32#usize) (A : Mat) (t : Slice Words) (pk : Slice U8) (hl : 6 ≤ t.val.length)
    (ht : Within q 6 t.val) (hp : pk.val.length = 1952) :
    mldsa.sign.split_public suite.SET rho t pk ⦃ r =>
      bytes r.2.val = (PK.of (Rust.fixed 32 rho.val, A) (modQ 6 t.val)).encode ∧ r.2.val.length = 1952 ⦄ := by
  have hs : suite.SET = .MlDsa65 := by simp [suite.SET]
  rw [hs]
  refine WP.spec_mono (Refine.Mldsa.split_public_spec .MlDsa65 rho t pk (allRed_of_within hl ht)
    (by rw [hp]; decide)) ?_
  rintro ⟨t0, r⟩ ⟨-, -, -, hw, -⟩
  have e := pkEncode_high (Rust.fixed 32 rho.val) A (Refine.Mldsa.vq t.val 6)
  rw [toVec_vq, ofFn_fixed 32 _ (by simp)] at e
  have hw' : bytes r.val = (bytes pk.val).take 0 ++ (PK.of (Rust.fixed 32 rho.val, A) (modQ 6 t.val)).encode ++
      (bytes pk.val).drop (0 + (PK.of (Rust.fixed 32 rho.val, A) (modQ 6 t.val)).encode.length) := by
    rw [← e]; exact hw
  rw [encode_length, List.take_zero, List.nil_append, List.drop_of_length_le (by simp [hp]), List.append_nil] at hw'
  exact ⟨hw', by rw [← bytes_length, hw', encode_length]⟩

end Refine.Nilas
