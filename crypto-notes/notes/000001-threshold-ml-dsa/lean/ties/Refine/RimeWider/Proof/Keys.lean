import Refine.RimeWider.Proof.Keygen
import Refine.RimeWider.Proof.Keys.Parts
/-! # Rows, records and keys -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

open Load Keys in
theorem keyClaims [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {R : Links} (e₁ : R.group = IsGroup φ)
    (e₂ : R.signer = IsSigner φ) : KeyClaims φ R where
  find := find_form_spec
  ramp := find_spec
  row x ρ h := by
    have ⟨_, ht, _, hf, hm, _⟩ := h.sizes
    refine ⟨parties_spec h, ?_, ?_, (spec_ok _).2 h.session.2.2.2.1, (spec_ok _).2 hm, cover_spec h, clone_spec h⟩
    · simpa [params.Row.signers, core.convert.IntoFrom.into] using ht
    · simpa [params.Row.corrupt, core.convert.IntoFrom.into] using hf
  read b hF := e₁ ▸ read_spec hX b hF
  group x g h := by
    rw [e₁] at h
    exact ⟨(spec_ok _).2 (by simpa using h.pk), (spec_ok _).2 h.row, (spec_ok _).2 h.origin, parts_key_spec h⟩
  enrol := enrol_spec hX
  describe x ρ e h hn hF := describe_spec hX hF e h hn
  deal x ρ e s h hF := deal_spec hX hF e s h
  load _ _ s i record e parcel h hF := e₂ ▸ Keys.load_spec hX s i hF h record e parcel
  untested x s i record e parcel h := by simp [party.Signer.load, parts.load_checking, params.Row.tested, h]
  loadOn _ _ s i record e parcel h hF := e₂ ▸ load_on_spec hX s i hF h record e parcel
  check d record certificate hd := e₁ ▸ check_record_spec hX d record certificate hd
  signer x a h := by
    rw [e₂] at h
    refine ⟨h.checked, (spec_ok _).2 (e₁ ▸ h.group), (spec_ok _).2 h.party.1, ?_, sets_spec h.toIsKeyed, fun l hl => ?_,
      pair_key_spec h.toIsKeyed, fun s => parts_share_spec h.toIsKeyed s (by simp [party.Signer.serves, h.free]) (share_spec h.toIsKept s)⟩
    · simp [party.Signer.cached, h.kept]
    · refine spec_mono (checked_in_spec h.toIsKept l hl) fun b hb => hb.trans (forall₂_congr fun s _ => ?_)
      exact ⟨And.left, fun q => ⟨q, h.checked _ q.1 q.2⟩⟩
end Refine.RimeWider
