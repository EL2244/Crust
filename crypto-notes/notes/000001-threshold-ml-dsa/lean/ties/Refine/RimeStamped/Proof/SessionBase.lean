import Refine.RimeStamped.Abs
import Refine.Rime87.Proof.Guards
import Refine.Rime87.Proof.Session
/-! # The lemmas on readers and refusals that do not read the form, and the owner of a state -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
namespace Sess
export MaskedForm.Tie.Sess (At start_at take_at array_at word_at byte_at rest_at done_at le16_number read_commit_spec malformed refused'
  stops_on halts place_small form_differs hedged_spec small_of both_of put_response flags_spec block_cut full_spec cast16 value_len_spec
  respond_read ones_count approves_spec told_le vq_val coef_append matches_mono le16_inj)
end Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
variable (g a) in
def Owns (o : session.Owner) : Prop := dig o.gid = g.gid ∧ IsParty o.i a.i
namespace Sess
theorem owns_spec (h : Ready O x g a) (o : session.Owner) : session.Signer.owns x o ⦃ r => r = true ↔ Owns g a o ⦄ := by
  unfold session.Signer.owns
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => (spec_ok _).2 ?_
  have := h.party
  simp only [hb, to_slice_val, dig_inj, h.keyed.gid, Owns, IsParty, Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv] at this ⊢
  rw [this]
theorem serves_key (h : Ready O x g a) (k : Array U8 64#usize) (o : session.Owner) :
    session.Signer.serves x k o ⦃ r => r = true ↔ dig k = g.gid ∧ Owns g a o ⦄ := by
  unfold session.Signer.serves
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => spec_bind (owns_spec h _) fun c hc => (spec_ok _).2 ?_
  simp only [hb, to_slice_val, dig_inj, h.keyed.gid, Bool.and_eq_true, decide_eq_true_eq, hc]
theorem form_is (y : params.Form) : params.Form.Insts.CoreCmpPartialEqForm.eq .Stamped y = ok (decide (.Stamped = y)) := form_eq _ _
variable {row : params.Row} (hr : IsRow row ρ)
include hr
theorem part_len_at : params.Row.part_len row ⦃ r => r.val = 2560 ⦄ := by
  unfold params.Row.part_len params.Row.bits
  have := hr.level.k; have := big
  simp only [hr.form, form_is, bind_tc_ok, lift, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  simp at ha; scalar_tac
theorem response_len_at : params.Row.response_len row ⦃ r => r.val = 5152 ⦄ := by
  unfold params.Row.response_len
  have := hr.level.l'; have := big
  step as ⟨b, hb⟩
  scalar_tac
theorem bases_length : row.bases.val.length = ρ.m := by simpa [nats] using congrArg List.length hr.bases
theorem total_at : content.total_len row ⦃ r => r.val = 2560 * ρ.K + 4608 * ρ.m ⦄ := by
  have := sizes ρ hr.mem; have := hr.level.k; have := hr.attempts; have := big
  have e : row.bases.len.val = ρ.m := by simp [bases_length hr]
  unfold content.total_len content.highs_len
  step*
end Sess
end Rime.Mldsa87.StampedTie
