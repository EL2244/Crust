import Refine.RimeWider.Proof.Keygen.Check.Describe
import Refine.RimeWider.Proof.Keygen.Check.Record
/-! # describe and CheckRecord -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem describe_spec' {x : params.Row} {ρ : Row} (hF : Fills φ ρ) (e : Values) (h : IsRow x ρ) (hn : ρ ∈ nine) :
    keygen.describe x e ⦃ (Gives Same · (describe φ ρ (owned e.val))) ⦄ := Describing.describe_call hX hF e h hn
theorem check_record_spec' (d record certificate : Slice U8) (hd : Served φ (bytes d.val)) :
    keygen.check_record d record certificate
    ⦃ (Gives (IsGroup φ) · (checkRecord φ (bytes d.val) (bytes record.val) (bytes certificate.val))) ⦄ :=
  Describing.check_call hX d record certificate hd
end Refine.RimeWider
