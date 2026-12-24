import Refine.RimeSeeded.Proof.SessionLinks
/-! # session.rs: facts on rows, digests and the question mark -/
noncomputable section
namespace Rime.Tie.Seeded.Signing
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link Values)
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ}

theorem big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
theorem dig_bytes (a : Array U8 64#usize) : (dig a).bytes = bytes a.val := bytes_fixed _ a.property
theorem seed_bytes (a : Array U8 48#usize) : (seed a).bytes = bytes a.val := bytes_fixed _ a.property
theorem key_bytes (a : Array U8 32#usize) : (key a).bytes = bytes a.val := bytes_fixed _ a.property
theorem dig_of {a : Array U8 64#usize} {x : Dig} (h : bytes a.val = x.bytes) : dig a = x := inj_B.1 ((dig_bytes a).trans h)
theorem dig_inj {a b : Array U8 64#usize} : a.val = b.val ↔ dig a = dig b := by rw [← inj_B, dig_bytes, dig_bytes, Rust.bytes_inj]
theorem first_length (o : Stream) (n : ℕ) : (first o n).length = n := length_B _
theorem of_bytes {l : List U8} {y : Bytes} (h : bytes l = y) : l.length = y.length := by rw [← h, Rust.bytes_length]

/-! ## The question mark -/
section
variable {α β γ : Type} {post : β → Prop}
theorem try_ok (x : α) (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result β)
    (h : f (.Continue x) ⦃ post ⦄) : (core.result.Result.Insts.CoreOpsTry.branch (.Ok x) >>= f) ⦃ post ⦄ := by
  simpa [core.result.Result.Insts.CoreOpsTry.branch] using h
theorem try_err (e : Abort) (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result β)
    (h : f (.Break (.Err e)) ⦃ post ⦄) : (core.result.Result.Insts.CoreOpsTry.branch (.Err e) >>= f) ⦃ post ⦄ := by
  simpa [core.result.Result.Insts.CoreOpsTry.branch] using h
theorem spec_ite {c : Prop} [Decidable c] {u v : Result β} (h : c → u ⦃ post ⦄) (h' : ¬ c → v ⦃ post ⦄) :
    (if c then u else v) ⦃ post ⦄ := by split <;> simp only [*, not_false_eq_true]
theorem residual (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual γ
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end

/-! ## Rows -/
section
theorem masked_open : params.Form.Insts.CoreCmpPartialEqForm.eq .Flags .Open = ok false := by simp [form_eq]
theorem masked_masked : params.Form.Insts.CoreCmpPartialEqForm.eq .Flags .Masked = ok false := by simp [form_eq]
theorem masked_flags : params.Form.Insts.CoreCmpPartialEqForm.eq .Flags .Flags = ok true := by simp [form_eq]
theorem masked_ne : core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm .Flags .Masked = ok true :=
  (ne_of_eq _ masked_masked).trans (by simp)
theorem flags_ne : core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm .Flags .Flags = ok false :=
  (ne_of_eq _ masked_flags).trans (by simp)
variable {row : params.Row} (hr : IsRow row ρ)
include hr
theorem form_at : params.Row.form row = ok .Flags := hr.form
theorem shaped_at : params.Suite.shaped row.suite = ok false := hr.shaped
theorem bits_at : params.Row.bits row = ok 10#u32 := by
  unfold params.Row.bits; simp [form_at hr, masked_open]
theorem part_len_at : params.Row.part_len row ⦃ r => r.val = 1920 ⦄ := by
  unfold params.Row.part_len; rw [bits_at hr]
  have := hr.level.k; have := big
  simp only [bind_tc_ok, lift]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  simp at ha; scalar_tac
theorem response_len_at : params.Row.response_len row ⦃ r => r.val = 3680 ⦄ := by
  unfold params.Row.response_len
  have := hr.level.l'; have := big
  step as ⟨b, hb⟩
  scalar_tac
end
end Rime.Tie.Seeded.Signing
