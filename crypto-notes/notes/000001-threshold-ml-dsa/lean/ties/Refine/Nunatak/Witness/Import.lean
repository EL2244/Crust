import Refine.Nunatak.Statement.Import
import Fips204.Proof.Derived.Values
import Fips204.Proof.RoundTrips
import Common.Tools.Norm
/-! # split takes each key of ML-DSA-65, and refuses a key of another length -/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Common _root_.Nunatak Fips204

/-- The secret key of FIPS 204 for ρ, the seed k of signing and s. -/
def secretKey (ρ : Rho) (k : Bytes) (s : Pair) : Bytes :=
  let t := image (Keygen.expandA ρ) s
  skEncode ml65 ⟨.ofFn ρ, k, real.h (PK.of (ρ, Keygen.expandA ρ) t).encode 64, ofVec s.1, ofVec s.2, ofVec (low t)⟩
/-- Under each list of identity keys that are distinct and not empty, and one exists, split deals each key whose coefficients lie in [-4, 4], with its ρ and t,
and refuses the empty string. Under each other list it refuses all strings. -/
def Splittable : Prop := (∃ keys, Distinct keys) ∧ ∀ (H : Hashes) (seed : Bytes) keys,
  (¬ Distinct keys → ∀ sk, splitFor H sk seed keys = .error .Malformed) ∧ (Distinct keys → splitFor H [] seed keys = .error .Malformed ∧
  ∀ (ρ : Rho) (k : Bytes) (s : Pair), k.length = 32 → size s.1 ≤ 4 → size s.2 ≤ 4 →
    ∃ K, splitFor H (secretKey ρ k s) seed keys = .ok K ∧ K.rho = ρ ∧ K.t = image (Keygen.expandA ρ) s)
theorem norm_ofVec {n B : ℕ} {v : Vec n ℤ} (h : size v ≤ B) : Fips204.norm (ofVec v) ≤ B :=
  (norm_le _ _).2 fun i j => by simpa [ofVec] using size_le_iff.1 h _
theorem splittable : Splittable := by
  refine ⟨⟨fun p => [.ofNat 256 p], by decide, by decide⟩, fun H seed keys => ⟨fun n _ => if_neg n, fun apart =>
    ⟨by rw [splitFor, if_pos apart, splitOf]; exact if_neg fun h => absurd h.1 (by decide), fun ρ k s hk h1 h2 => ?_⟩⟩⟩
  have l : (List.ofFn ρ).length = 32 := List.length_ofFn
  have d : skDecode ml65 (secretKey ρ k s) = _ :=
    skDecode_skEncode (.inr (.inl rfl)) _ ⟨l, hk, h_length _ _⟩ (norm_ofVec h1) (norm_ofVec h2) fun i j => by
      simp only [ofVec, Fin.getElem_fin, Vector.getElem_ofFn, low_form, modpm]
      split <;> omega
  have n : (secretKey ρ k s).length = 4032 := skEncode_length _ l hk (h_length _ _)
  have r : Rust.fix 32 (secretKey ρ k s) = ρ := by
    funext i
    simp only [Rust.fix, secretKey, skEncode, List.append_assoc]
    rw [List.getD_append _ _ _ _ (i.isLt.trans_eq l.symm), List.getD_eq_getElem _ _ (i.isLt.trans_eq l.symm), List.getElem_ofFn]
  rw [splitFor, if_pos apart, splitOf]
  simp only [d, r, Fips204.Derived.toVec_ofVec, n, h1, h2, and_self, if_true]
  exact ⟨_, rfl, rfl, rfl⟩

end Refine.Nunatak.Keygen.Witness
