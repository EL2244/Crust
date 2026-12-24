import Refine.RimeWider.Proof.Keygen
import Refine.RimeWider.Proof.Desk.Tools
/-! # A reply that a run does not take -/
noncomputable section
namespace Refine.RimeWider.Heads
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : keygen.KeyGen} {u : Run} (h : IsRun φ x u)
include hX h
theorem fits_spec (b : Slice U8) : x.fits b ⦃ r => match u.tests φ (bytes b.val) with
    | .ok _ => r = .Ok ()
    | .error w => ∃ e, r = .Err e ∧ why e = if w = .malformed then w else .nobody ⦄ := by
  unfold keygen.KeyGen.fits
  refine spec_bind (split_spec hX h b) fun r k => ?_
  obtain ⟨v, _, rfl, e, -⟩ | ⟨e, rfl, k'⟩ := k.cases
  · rw [e]; exact (spec_ok _).2 rfl
  rw [k']
  cases e <;> exact (spec_ok _).2 ⟨_, rfl, by simp [why]⟩
theorem on_reply_spec {R : Links} (e₁ : R.run = IsRun φ) (e₃ : R.signer = IsSigner φ) (hb : u.d.bound → u.round ≠ 7) (b : Slice U8) :
    named.KeyGen.on_reply x b ⦃ (Gives (Hears x R.next) · (u.onReply φ (bytes b.val))) ⦄ := by
  unfold named.KeyGen.on_reply Run.onReply
  refine spec_bind (fits_spec hX h b) fun r k => ?_
  generalize u.tests φ (bytes b.val) = t at k
  cases t with
  | error w => obtain ⟨e, rfl, k⟩ := k; exact (spec_ok _).2 ⟨rfl, k⟩
  | ok _ =>
    subst k
    refine spec_bind (reply_spec hX e₁ e₃ h hb b) fun r k => ?_
    obtain ⟨v, z, rfl, e, k⟩ | ⟨e, rfl, k'⟩ := k.cases
    · rw [e]; simp only [Desks.try_ok, bind_tc_ok]; exact (spec_ok _).2 k
    · rw [k']; simp only [Desks.try_err, Desks.passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
end Refine.RimeWider.Heads
