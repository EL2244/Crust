import Refine.Seed.Witness.Sign
/-! # Both halves of a key of ML-DSA hold one hash tr -/
namespace Refine.Seed.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.Mldsa Fips204
open Refine.Mldsa.Witness (Made)

theorem made_tr {set seed pk sk vk key} (h : Made set seed pk sk) (ev : mldsa.verify.PublicKey.expand set pk = ok (some vk))
    (ek : mldsa.sign.SigningKey.expand set sk = ok (some key)) : vk.tr = key.parts.tr := by
  obtain ⟨pk0, sk0, e⟩ := h
  obtain ⟨-, -, _, -, -, -, -, -, tr⟩ :=
    (Main.correct _ (par_stock set) _ _ _ _).1 _ (((spec_ok _).1 (e ▸ keygen_spec set seed pk0 sk0)).2.2 rfl)
  obtain ⟨-, -, -, -, -, h1⟩ := ((spec_ok _).1 (ev ▸ public_expand_spec set pk)).2 _ rfl
  obtain ⟨rfl, -, -, -, h2, -⟩ := ((spec_ok _).1 (ek ▸ signing_expand_spec set sk)).2 _ rfl
  exact Aeneas.Std.Array.ext _ _ (bytes_injective (h1.trans (tr.symm.trans h2.symm)))

/-- The key that is read from the listed bytes of a pair holds the hash of its signing key. -/
theorem pair_tr (set s) : varve_sign.ext.pair set s ⦃ r =>
    ∀ y ∈ r, ∀ v, mldsa.verify.PublicKey.expand set y.2.slice = ok (some v) → v.tr = y.1.1.parts.tr ⦄ :=
  spec_mono (Witness.pair_spec set s) fun _ h y hy _ ev => let ⟨_, _, _, made, e⟩ := h y hy; made_tr made ev e

/-- Keys for toy calls. -/
theorem keys_tied (set : mldsa.params.Set) : ∃ (v : mldsa.verify.PublicKey) (k : varve.ext.SigningKey), Log.PublicOk v ∧ Log.SigningOk k ∧ v.tr = k.1.parts.tr := by
  obtain ⟨seed, pk, sk, -, h, -⟩ := Mldsa.Witness.published_keys set
  obtain ⟨vk, key, e1, e2, h1, h2⟩ := Mldsa.Witness.expands h
  exact ⟨vk, (key, set), ⟨_, h1⟩, ⟨_, h2⟩, made_tr h e1 e2⟩

end Refine.Seed.Proof
