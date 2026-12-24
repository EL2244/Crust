import Refine.Aggregate.Proof.Decode.Rows
open aggregate_verify.table.decode

namespace Refine.Aggregate.Load.Dec
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate.Packed.Dec aggregate_verify

@[step] theorem following_spec (last : Option U64) (ch : U64) :
    rows.following last ch ⦃ r => IfOk r fun x => x.val = following (last.map (·.val)) ch.val ⦄ := by
  unfold rows.following
  rcases last with _ | k
  · simp [following]
  · dsimp only
    split
    · simp
    · step as ⟨o, ho⟩
      rcases o with _ | z
      · simp
      · simp [following, ho.2.1]

@[step] theorem read_set_spec (rd : Rd) (ntypes : Usize) (h : Good rd.s) : sections.read_set CS rd ntypes ⦃ r rd' =>
    IfOk r fun x => Good rd'.s ∧ readRising 18 19 (cd rd.s) = (nats x.val, cd rd'.s) ⦄ := by
  unfold sections.read_set sections.read_set_loop
  step as ⟨r, rd0, hr⟩
  refine tried hr fun n ⟨g0, e0⟩ => ?_
  dsimp only
  split
  · simp
  split
  · simp
  refine iter_loop (fun s : Rd × alloc.vec.Vec U64 × Option U64 => (nats s.2.1.val, s.2.2.map (·.val), cd s.1.s))
    (risingStep 19) (fun i s => Good s.1.s ∧ s.2.1.val.length = i) (by simp) ⟨g0, rfl⟩ ?_ ?_
  · rintro j it it' ⟨rd, a, last⟩ - hj e ⟨g, l⟩
    unfold sections.read_set_loop.body
    simp only [e, bind_tc_ok] at *
    step with Rows.read_following_spec rd last 19#usize ntypes g as ⟨r, rd1, hr⟩
    refine tried hr fun y ⟨g1, e2, e1⟩ => ?_
    dsimp only
    have e2 : y.val = following _ (v 19 (cd rd.s)).1 := e2
    have e1 : (v 19 (cd rd.s)).2 = _ := e1
    step as ⟨b, hb⟩
    simp [hb, g1, l, nats_push, risingStep, e1, e2]
  · rintro it ⟨rd1, a, last⟩ e ⟨g, l⟩ h
    unfold sections.read_set_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, g, ?_⟩
    have h : (nats a.val, last.map (·.val), cd rd1.s) = iter (risingStep 19) n.val 0 (#[], none, cd rd0.s) := h
    simp only [readRising, e0, ← h]

@[step] theorem read_sets_spec (rd : Rd) (ntypes : Usize) (h : Good rd.s) : sections.read_sets CS rd ntypes ⦃ r rd' =>
    IfOk r fun x => Good rd'.s ∧ counted 18 (readRising 18 19) (cd rd.s) = (arr (fun s => nats s.val) x.val, cd rd'.s) ⦄ := by
  unfold sections.read_sets sections.read_sets_loop
  step as ⟨r, rd0, hr⟩
  refine tried hr fun n ⟨g0, e0⟩ => ?_
  dsimp only
  refine iter_loop (fun s : Rd × alloc.vec.Vec (alloc.vec.Vec U64) => (arr (fun s => nats s.val) s.2.val, cd s.1.s))
    (more (readRising 18 19)) (fun i s => Good s.1.s ∧ s.2.val.length = i) (by simp) ⟨g0, rfl⟩ ?_ ?_
  · rintro j it it' ⟨rd, a⟩ - hj e ⟨g, l⟩
    unfold sections.read_sets_loop.body
    simp only [e, bind_tc_ok] at *
    step as ⟨r, rd1, hr⟩
    refine tried hr fun x ⟨g1, e1⟩ => ?_
    dsimp only
    step as ⟨b, hb⟩
    simp [hb, g1, l, arr_push, more, e1]
  · rintro it ⟨rd1, a⟩ e ⟨g, l⟩ h
    unfold sections.read_sets_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g, by rw [counted, e0]; exact h.symm⟩

end Refine.Aggregate.Load.Dec
