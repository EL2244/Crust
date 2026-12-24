import Refine.GlazeJoined.Proof.Group
import Refine.GlazeJoined.Proof.Rows.Table
/-! # A law that the ties on a lasting engine key take of this crate -/
namespace Refine.GlazeJoined.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined

theorem scale_returns {r : rows.Row} (h : IsRow r) : rows.scale r ⦃ _ => True ⦄ := by
  have s := (row_sizes h).signers
  have bits : grid.bits r ⦃ b => b.val ≤ 6 ⦄ := by unfold grid.bits grid.BITS; split_ifs <;> simp
  unfold rows.scale
  step with Glaze.Wide.scale_spec r.core (by omega) (by omega) as ⟨d, h1, h2⟩
  step with bits as ⟨b, hb⟩
  step as ⟨x, hx⟩

theorem group_row [Ext] {p u i g} (h : keys.group p u i = ok (.Ok g)) : IsRow g.row := by
  unfold keys.group at h
  obtain ⟨n, en, -⟩ := spec_imp_exists (Array.index_usize_spec i.name 0#usize (by simp))
  obtain ⟨o, eo, ho, -⟩ := spec_imp_exists (RowsProof.formed_spec n i.form)
  cases o with
  | none => simp [en, eo, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
  | some r =>
    have bind {α β : Type} {x : Result α} {f : α → Result β} {y} (e : (x >>= f) = ok y) : ∃ a, f a = ok y := by
      cases x <;> first | exact ⟨_, (bind_tc_ok _ f).symm.trans e⟩ | simp_all
    simp only [en, eo, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
    iterate 4 (obtain ⟨_, h⟩ := bind h; split at h <;> try (solve | simp at h))
    iterate 4 obtain ⟨_, h⟩ := bind h
    simp only [ok.injEq, core.result.Result.Ok.injEq] at h
    exact h ▸ (ho r rfl).1

/-- **Key::serves returns on each group that group gives**, in any form and for any key. -/
theorem serves [Ext] (p u i g) (K : keys.Key) (h : keys.group p u i = ok (.Ok g)) : ∃ b, K.serves g = ok b := by
  obtain ⟨d, ed, -⟩ := spec_imp_exists (scale_returns (group_row h))
  unfold keys.Key.serves
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref, bind_tc_ok, ed, array_eq,
    form.Form.Insts.CoreCmpPartialEqForm.eq, Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqI64.eq]
  by_cases c1 : K.row = g.row.core.number <;> by_cases c2 : K.set.len = g.row.core.signers <;> by_cases c3 : K.pairs.len = g.row.core.n <;>
    by_cases c4 : K.group = g.digest <;> by_cases c5 : K.form.kind = g.row.form.kind <;> by_cases c6 : K.form.level = g.row.form.level <;>
    by_cases c7 : K.tested.bound.1 = g.follows.numbers.m0 <;> by_cases c8 : K.tested.bound.2 = g.follows.numbers.b <;> simp [c1, c2, c3, c4, c5, c6, c7, c8]

end Refine.GlazeJoined.Laws
