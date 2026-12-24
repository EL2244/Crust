import OnProgram.Alike
import Signer.Mid
/-! The claims that pin the specification and give witnesses. -/
namespace MlDsa.PPf
open Signer Lang

attribute [local irreducible] Spec.keygen Spec.sign keyView signView Fips.keyGen Fips.signMu Fips.verify
theorem views (O : Oracle) (l : Lang.Events) : (∀ ξ, Gives O (Spec.exec .keygen [[], [], [], ξ]) l → Gives O (keyView ξ) (l.map outside)) ∧
    ∀ quick ext M sk rnd, Gives O (Spec.exec (.sign quick ext) [[], M, sk, rnd]) l →
      ∃ k, Gives O (signView (if quick then some k else none) ext sk M rnd) (l.map outside) :=
  ⟨fun ξ h => h.unique (gives_keygen O ξ) ▸ key_view O ξ, fun quick ext M sk rnd h => h.unique (gives_sign O quick ext sk M rnd) ▸ sign_view O ..⟩
theorem fits : (∀ ξ, Fit .keygen [[], [], [], ξ] ↔ ξ.length = 32 ∧ IsBytes ξ) ∧
    ∀ O ξ pk sk, Gives O (Fips.keyGen ξ) (some (pk, sk)) → IsBytes sk ∧ ∀ quick ext M x rnd,
      Fit (.sign quick ext) [[], M, x, rnd] ↔ IsBytes M ∧ x.length = sk.length ∧ IsBytes x ∧ rnd.length = 32 ∧ IsBytes rnd :=
  ⟨fun ξ => ⟨fun ⟨_, e, h⟩ => by cases e; exact h, fun h => ⟨ξ, rfl, h⟩⟩, fun _ _ _ _ h => ⟨(key_fits h).2, fun _ _ M x rnd => by
    rw [(key_fits h).1]; exact ⟨fun ⟨_, _, _, e, h⟩ => by cases e; exact h, fun h => ⟨M, x, rnd, rfl, h⟩⟩⟩⟩
theorem signs (ξ M rnd : Bytes) (hM : M ≠ []) : ∃ pk sk σ, Gives still (Fips.keyGen ξ) (some (pk, sk)) ∧ Gives still (Fips.sign sk M rnd) (some σ) ∧
    Gives still (Fips.verify pk M σ) (some true) ∧
    (∀ c, IsBytes c → c.length = (Sig.Encode.sigC σ).length → c ≠ Sig.Encode.sigC σ → Gives still (Fips.verify pk M (c ++ σ.drop c.length)) (some false)) ∧
    ∀ b, Gives still (Fips.verify (pk ++ [b]) M σ) (some false) ∧ Gives still (Fips.verify pk M (σ ++ [b])) (some false) := by
  obtain ⟨⟨pk, sk⟩, k⟩ := still_key ξ
  obtain ⟨σ, g⟩ := still_signs k (stream still .shake256 ((sk.drop 64).take 64 ++ M) 64) rnd
  have s : Gives still (Fips.sign sk M rnd) (some σ) := by
    unfold Fips.sign
    try rw [if_neg hM]
    exact gives_bind _ (hash_gives ..) g
  have v := fips_correct still ξ pk sk M rnd σ k s
  exact ⟨pk, sk, σ, k, s, v, still_refuses v, longer_refused v⟩
end MlDsa.PPf
