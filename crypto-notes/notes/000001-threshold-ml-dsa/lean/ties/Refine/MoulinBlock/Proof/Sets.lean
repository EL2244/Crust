import Refine.MoulinBlock.Statement.Game
import Refine.MoulinBlock.Proof.Online
import Refine.MoulinUnaided.Proof.Fitting
/-! # The constants of the crate, and the dithers that fit -/
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_block

theorem sets : Sets := ⟨rfl, rfl, rfl, rfl⟩
theorem fitting : Fitting := MoulinUnaided.fitting
/-- The most signers of each set. -/
theorem signers_are {p k} (h : ParamsAre p k) : p.signers.val = match k with | .small => 40 | .large => 128 := by
  obtain ⟨b, i, w, hb, rfl, -⟩ := base h
  cases k
  · unfold MoulinUnaided.ParamsAre moulin_core.params.FIPS_SMALL at hb
    obtain ⟨_, hb⟩ := MoulinUnaided.bound_ok hb; obtain ⟨_, hb⟩ := MoulinUnaided.bound_ok hb; obtain ⟨_, hb⟩ := MoulinUnaided.bound_ok hb
    obtain ⟨_, hb⟩ := MoulinUnaided.bound_ok hb
    obtain rfl := Result.ok_injective hb; rfl
  · unfold MoulinUnaided.ParamsAre moulin_core.params.FIPS_LARGE at hb
    obtain ⟨_, hb⟩ := MoulinUnaided.bound_ok hb; obtain ⟨_, hb⟩ := MoulinUnaided.bound_ok hb; obtain ⟨_, hb⟩ := MoulinUnaided.bound_ok hb
    obtain ⟨_, hb⟩ := MoulinUnaided.bound_ok hb
    obtain rfl := Result.ok_injective hb; rfl
theorem params_spec (s : U8) (n : Usize) : suite.params s n ⦃ o => match o with
    | some p => s.val = 5 ∧ n.val ≤ 40 ∧ ParamsAre p .small ∨ s.val = 6 ∧ n.val ≤ 128 ∧ ParamsAre p .large
    | none => ¬ (s.val = 5 ∧ n.val ≤ 40 ∨ s.val = 6 ∧ n.val ≤ 128) ⦄ := by
  obtain ⟨a, ha⟩ := exists_params .small
  obtain ⟨b, hb⟩ := exists_params .large
  have five : (s = moulin_unaided.committee.BLOCKS) ↔ s.val = 5 := by
    unfold moulin_unaided.committee.BLOCKS; exact ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  have six : (s = moulin_unaided.committee.WIDE_BLOCKS) ↔ s.val = 6 := by
    unfold moulin_unaided.committee.WIDE_BLOCKS; exact ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  have sa : (n ≤ UScalar.cast .Usize a.signers) ↔ n.val ≤ 40 := by
    have := signers_are ha; constructor <;> intro <;> scalar_tac
  have sb : (n ≤ UScalar.cast .Usize b.signers) ↔ n.val ≤ 128 := by
    have := signers_are hb; constructor <;> intro <;> scalar_tac
  unfold suite.params
  simp only [show suite.SMALL = ok a from ha, show suite.LARGE = ok b from hb, Std.lift, bind_tc_ok, five, six, sa, sb]
  split_ifs <;> refine (spec_ok _).2 ?_
  all_goals first | exact .inl ⟨‹_›, ‹_›, ha⟩ | exact .inr ⟨‹_›, ‹_›, hb⟩ | (dsimp only; omega)
theorem noise_spec : suite.NOISE ⦃ t => nats t.val = List.ofFn MoulinTracked.Signer.lines18.threshold ⦄ := by
  unfold suite.NOISE moulin_lines.suite.SUITE_18 moulin_core.gauss.Gaussian.plus
  step*
  rfl
theorem constants : Constants := by
  refine ⟨fun k => ?_, params_spec, noise_spec, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := exists_params k
    obtain ⟨b, i, w, hb, rfl, hw⟩ := base hp
    exact ⟨_, b, hp, hb, rfl, hw⟩
  · unfold suite.Eighteen.Insts.Moulin_blockSuiteSuite.PROFILE; rfl
  · unfold suite.Eighteen.Insts.Moulin_blockSuiteSuite.STACKS; rfl
end Refine.MoulinBlock
