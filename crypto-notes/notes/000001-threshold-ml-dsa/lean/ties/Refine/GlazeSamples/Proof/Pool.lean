import Refine.GlazeSamples.Statement.Pool
import Refine.GlazeLasting.Proof.Pool
import Refine.GlazeLasting.Proof.Use.Streams
import Refine.GlazeJoined.Proof.Base.Key
import Refine.GlazeLasting.Proof.Use.Group
import Refine.MoulinUnaided.Proof.StoredTask
import Refine.Glaze.Proof.KeyCheck.Tests
import Refine.GlazeLasting.Proof.Streams.Member
import Refine.GlazeLasting.Proof.Use.Store
import Refine.GlazeJoined.Proof.Keys.Lists
/-! # The member of a key in the plain form, and what the start of a pool compares -/
noncomputable section
namespace Refine.GlazeSamples.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples GlazeLasting Classical
open GlazeJoined (keyWith setting)

theorem plain_eq (f : glaze_joined.form.Form) :
    glaze_joined.form.Form.Insts.CoreCmpPartialEqForm.eq f glaze_joined.form.Form.PLAIN = ok (decide (f = glaze_joined.form.Form.PLAIN)) := by
  obtain ⟨a, b⟩ := f
  unfold glaze_joined.form.Form.Insts.CoreCmpPartialEqForm.eq glaze_joined.form.Form.PLAIN
  split_ifs <;> simp_all
theorem form_eq (f g : params.Form) : params.Form.Insts.CoreCmpPartialEqForm.eq f g = ok (decide (g = f)) := by
  obtain ⟨a, b, c, d⟩ := f; obtain ⟨x, y, z, u⟩ := g
  unfold params.Form.Insts.CoreCmpPartialEqForm.eq
  rw [GlazeJoined.Held.array_eq' core.cmp.PartialEqUsize fun _ _ => by simp]
  split_ifs with p q s <;> simp_all [eq_comm]
theorem plain_iff (f : glaze_joined.form.Form) : GlazeJoined.formOf f = (1, 192) ↔ f = glaze_joined.form.Form.PLAIN := by
  obtain ⟨a, b⟩ := f
  simp [GlazeJoined.formOf, glaze_joined.form.Form.PLAIN, glaze_joined.form.PLAIN, UScalar.eq_equiv]
theorem numbers_eq (x y : relation.Numbers) : relation.Numbers.Insts.CoreCmpPartialEqNumbers.eq x y = ok (decide (Score.numbersOf x = Score.numbersOf y)) := by
  unfold relation.Numbers.Insts.CoreCmpPartialEqNumbers.eq
  split_ifs <;> simp_all [Score.numbersOf, IScalar.eq_equiv]
theorem own_of [Ext] {L l} (hL : IsLoaded L l) : Prover.Own L.store.own.deref l.store.own := ⟨by simpa using hL.store.own, hL.store.fine.own⟩
theorem members [Ext] : Members := by
  refine ⟨fun g A Φ K ν h q => ?_, fun g K b h n => ?_⟩
  · unfold member.of Member.of
    refine spec_bind (h.serves K) fun b hb => ?_
    replace hb : b = true ↔ (keyWith K ν).Serves (setting g A Φ) := hb
    simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref, bind_tc_ok,
      plain_eq, q, decide_true, GlazeLasting.Pool.check_eq]
    cases b
    · have n : ¬ (keyWith K ν).Serves (setting g A Φ) := by simpa using hb
      simp [need, n, Alike, core.result.Result.Insts.CoreOpsTry.branch, Bind.bind, Except.bind,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · simp only [if_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, need, hb.1 rfl]
      exact spec_mono (Streams.tested_spec _ _ _ _) fun r hr => by rw [deref_val] at hr; exact hr
  · unfold member.of
    simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, h, plain_eq, GlazeLasting.Pool.check_eq]
    cases b <;> simp [n, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- On a setting in another form, the first three tests of a start refuse in the text. -/
theorem other_refused {β} {Γ : GlazeJoined.Setting} {κ : GlazeJoined.Key} (n : Γ.form ≠ (1, 192)) (p q : Prop) (h : q → κ.form = (1, 192))
    (k : Member → Except glaze_lasting.error.Abort β) :
    (do let μ ← Member.of Γ κ
        need p .Task
        need q .Task
        k μ) = .error .Task := by
  simp only [Member.of, LawfulMonad.bind_assoc, pure_bind, need_then]
  split_ifs with s _ _ _ c <;> try rfl
  exact absurd (s.2.1.symm.trans (h c)) n

end Refine.GlazeSamples.Pool
