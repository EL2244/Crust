import Refine.Gyre.Proof.Hash
import Refine.Gyre.Statement.Bound
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Sign
import Rust.GyreExt.Funs
/-! # Laws on outside calls, for the crate's own bodies -/
noncomputable section
namespace Refine.Gyre.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust Mldsa
open _root_.Gyre

/-- The constant of ext.rs is the one that `Answers.kemBytes` names. -/
theorem kemBytes : gyre_ext.ext.KEM_BYTES = 1568#usize := by unfold gyre_ext.ext.KEM_BYTES; rfl

/-- The call for link seeds gives the first 64 bytes of cSHAKE256 under its label. -/
theorem linksBy (Y : gyre.Ext) :
    LinksBy (Hash.hashed Y) fun x i => Fips204.Keccak.cshake256 (Party.text "gyre/link-seed") x.1 i := by
  intro k a u v _
  show gyre_hash.hash.link_seed k a u v ⦃ _ ⦄
  unfold gyre_hash.hash.link_seed; simp only [lift, bind_tc_ok]
  refine spec_bind (labelled_spec _ (by decide) (by decide)) fun _ h => spec_bind (with_spec _ _ h) fun _ h =>
    spec_bind (with_spec _ _ h) fun _ h => spec_bind (with_spec _ _ h) fun _ h => spec_bind (with_spec _ _ h) fun _ h =>
    spec_bind (digest64_spec _ h) fun y hy => (spec_ok _).2 ?_
  show bytes y.val = _
  rw [hy, ← labelled_eq _ _ (by decide)]
  simp only [to_slice_val, List.append_assoc, Mldsa.read, Nat.zero_add]
  rfl

/-- The calls of ML-DSA-87 that task.rs makes give the values at which `Answers.verify` and `Answers.sign` fix the oracle. Sign
writes into 4,627 zeros. -/
theorem stock (key ctx m : Slice U8) :
    (∀ σ, mldsa.verify.verify .MlDsa87 key ctx m σ ⦃ b => b = true ↔
      Fips204.verify Fips204.ml87 Fips204.real Mldsa.used (bytes key.val) (bytes m.val) (bytes σ.val) (bytes ctx.val) = some (some true) ⦄) ∧
    ∀ rnd (σ : Slice U8), bytes σ.val = Party.zeros 4627 → mldsa.sign.sign .MlDsa87 key ctx m rnd σ ⦃ _ r => bytes r.val =
      if (bytes key.val).length = Fips204.ml87.skLen then (Fips204.sign Fips204.ml87 Fips204.real Mldsa.used (bytes key.val) (bytes m.val)
        (bytes ctx.val) (bytes rnd.val)).join.getD (Party.zeros 4627) else Party.zeros 4627 ⦄ := by
  refine ⟨verify_spec _ _ _ _, fun rnd σ z => spec_mono (sign_spec .MlDsa87 key ctx m rnd σ) ?_⟩
  rintro ⟨b, r⟩ ⟨a1, a2, a3⟩
  have l : σ.val.length = (par .MlDsa87).sigLen := by rw [← bytes_length, z]; exact List.length_replicate
  show bytes r.val = if _ = (par .MlDsa87).skLen then (Fips204.sign (par .MlDsa87) _ _ _ _ _ _).join.getD _ else _
  rw [bytes_length]
  cases b
  · rw [a2 rfl, z]
    split_ifs with k
    · rw [Option.not_isSome_iff_eq_none.1 fun s => nomatch a1.2 ⟨k, l, s⟩]; rfl
    · rfl
  · rw [if_pos (a1.1 rfl).1, a3 rfl]; rfl
end Refine.Gyre.Laws
