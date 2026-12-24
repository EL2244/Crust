import Refine.RimeWider.Proof.Desk.Flagged
import Refine.RimeWider.Proof.Desk.Responded
/-! # The coordinator -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

theorem deskClaims [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {R : Links} (e : R.desk = IsDesk)
    {y : group.Group} {g : Group} (h : IsGroup φ y g) : DeskClaims φ R y g where
  committed s v := e ▸ Desks.committed_spec h s v
  steps _ _ hs fit := by
    rw [e] at hs ⊢
    exact ⟨Desks.reveal_spec h hX hs, fun v => ⟨Desks.revealed_spec h hX hs fit v, Desks.flagged_spec hX h hs fit v,
      Desks.responded_spec h hs v⟩⟩
  shows _ _ hs := by
    rw [e] at hs
    exact ⟨(spec_ok _).2 hs.counts.1, (spec_ok _).2 hs.counts.2, (spec_ok _).2 (by rw [deref_val]; exact hs.set.2.1)⟩
end Refine.RimeWider
