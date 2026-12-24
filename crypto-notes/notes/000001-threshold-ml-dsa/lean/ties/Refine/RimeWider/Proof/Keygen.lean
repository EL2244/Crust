import Refine.RimeWider.Proof.Keygen.Check
import Refine.RimeWider.Proof.Keygen.Start
import Refine.RimeWider.Proof.Keygen.Reply
import Refine.RimeWider.Proof.Keygen.Relay
import Refine.RimeWider.Proof.Keygen.Images
/-! # Key generation -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

section
variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem enrol_spec (s : Array U8 64#usize) : keygen.enrol s ⦃ (Same · (enrol φ (bytes s.val))) ⦄ :=
  spec_mono (enrol_spec' hX s) fun _ h => h.2
theorem describe_spec {x : params.Row} {ρ : Row} (hF : Fills φ ρ) (e : Values) (h : IsRow x ρ) (hn : ρ ∈ nine) :
    keygen.describe x e ⦃ (Gives Same · (describe φ ρ (owned e.val))) ⦄ := describe_spec' hX hF e h hn
theorem check_record_spec (d record certificate : Slice U8) (hd : Served φ (bytes d.val)) :
    keygen.check_record d record certificate
    ⦃ (Gives (IsGroup φ) · (checkRecord φ (bytes d.val) (bytes record.val) (bytes certificate.val))) ⦄ :=
  check_record_spec' hX d record certificate hd
theorem runClaims {R : Links} (e₁ : R.run = IsRun φ) (e₂ : R.relay = IsRelay φ) (e₃ : R.signer = IsSigner φ) : RunClaims φ R where
  start s i d fresh hF := e₁ ▸ start_spec hX s i d fresh hF
  reply _ _ b h hb := reply_spec hX e₁ e₃ (e₁ ▸ h) hb b
  new d hF := e₂ ▸ Relaying.new_spec hX d hF
  takes _ _ j e h := Relaying.takes_spec hX (e₂ ▸ h) j e
  round _ _ v h := by rw [e₂] at h ⊢; exact Relaying.round_spec hX h v
end
theorem images : Images := images'
end Refine.RimeWider
