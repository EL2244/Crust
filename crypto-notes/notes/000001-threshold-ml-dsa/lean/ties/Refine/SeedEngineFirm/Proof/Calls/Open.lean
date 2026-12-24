import Refine.SeedEngineFirm.Proof.Calls.Grow
/-! # Firm parties: the new state, and the start of a run -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.After (opened_spec masks_keeps twice_spec)
open seed_engine.run.firm (Phase)
variable {P : Plan} {k : keys.Keys}

theorem new_spec (crew : Option firm.crew.Crew) (phase : Phase) (id coins : Array U8 64#usize) : run.firm.State.new crew phase id coins ⦃ s =>
    ∀ y : Online, y.rid = bytes id.val → IsState s (Member.fresh y crew phase (bytes coins.val)) ⦄ := by
  have lc : coins.val.length = 64 := coins.property
  have := usize_big
  simp only [run.firm.State.new, lift, bind_tc_ok, Array.to_slice_mut, core.slice.SliceArray.as_flattened_mut, core.slice.SliceArray.as_flattened,
    Std.uncurry_apply_pair]
  rw [dif_pos (by simp; omega)]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨u, hu⟩
  · simp [lc]
  intro y e
  refine ⟨⟨rfl, rfl, ?_, rfl⟩, ⟨by simp [alloc.slice.Slice.into_vec, Member.fresh, e], by simp [alloc.slice.Slice.into_vec, Member.fresh], rfl⟩,
    .none, .nil⟩
  simp [Array.from_slice, hu, lc, Member.fresh, bytes_take, bytes_drop]

theorem firm_eq (B : Below) (F : FirmOk P) : program.firm.Plan.is_firm P = ok true := by
  obtain ⟨b, e, h⟩ := spec_imp_exists (B.reads P).1
  rw [e, h, F.kind.1]

theorem open_spec (B : Below) (W : Words64) {X : Ext} {aes} (A : Aes X aes) (L : Aligns X) (K : Either k) (F : FirmOk P)
    (id coins : Array U8 64#usize) (names : Slice (Array U8 64#usize)) : run.firm.Run.open_firm k id names P coins ⦃ o =>
      Matches Acts o (Member.open aes k (bytes id.val) (names.val.map (bytes ·.val)) P (bytes coins.val)) ⦄ := by
  simp only [run.firm.Run.open_firm, run.firm.Run.opened_firm, firm_eq B F, bind_tc_ok, if_true, Member.open, Std.uncurry_apply_pair]
  cases c : P.run
  · rw [Online.start, if_neg (by simp [c])]
    simp only [run.after.Run.opened, rule.NAMES, c, bind_assoc_eq]
    step as ⟨i, hi⟩
    step as ⟨b, hb⟩
    simp only [hb, Bool.false_eq_true, if_false, bind_tc_ok, ite_self]
    exact spec_bind (twice_spec names) fun _ _ => by simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, Matches, Except.map]
  refine spec_bind (opened_spec W K F.growing F.kind.2.2.1 (masks_drawn W A L K F c) id names _) fun o m => ?_
  generalize e : Online.start _ _ _ _ _ = y at m
  cases o <;> cases y <;> simp only [Matches] at m
  swap
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, Matches, Except.map] using m
  rename_i r y
  obtain ⟨D, dead⟩ := m
  have q : y.plan = P ∧ y.rid = bytes id.val ∧ y.g = y.rid ∧ y.stage = .Ready ∧ y.done = 0 ∧ y.coins = none ∧ y.pending = [] ∧ y.print = none := by
    unfold Online.start at e
    split at e <;> rename_i g
    swap
    · cases e
    have no : k.«seal» = none := by simpa [GuardedAs, F.kind.2.1, c] using g.2.2.2.2
    dsimp only at e
    generalize ea : Online.masks _ _ _ _ = a at e
    obtain rfl : a.2 = y := by cases h : a.1 <;> simp_all [Except.map]
    rw [← ea, masks_keeps]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Online.room, printOf, no]⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := q
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with new_spec as ⟨s, hs⟩
  obtain ⟨u1, u2, u3, u4, u5⟩ := D.unused
  have rc := D.coins
  have ra := D.pending.1.2.length_eq
  rw [q6] at rc
  rw [q7] at ra
  refine ⟨D.fixed, D.view, D.store, ⟨?_, fun l hl => ?_⟩, D.waiting, ⟨fun _ => D.tables.1, D.tables.2⟩, D.panels,
    ⟨D.bounds.1, D.bounds.2, fun z => ?_⟩, ⟨u3, u4, ?_, q6, List.length_eq_zero_iff.1 ra, q7, .inl u5⟩, D.names, ⟨D.seals.2.1, q8, D.seals.2.2⟩,
    ⟨⟨s, rfl, hs y q2⟩, by simp [dead, Member.fresh]⟩, nofun, by simp [Member.fresh, q3, q5, cap_eq], nofun⟩
  · show Option.Rel _ r.link y.link
    rw [u1, u2]; exact .none
  · cases u2.symm.trans (show y.link = some l from hl)
  · cases q4.symm.trans (show y.stage = .Sent from z)
  · show r.coins = none
    generalize r.coins = z at rc; cases rc; rfl

end Refine.SeedEngineFirm.Proof
