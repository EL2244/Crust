import Refine.LargeEngine.Proof.Run.Start
import Refine.LargeEngine.Proof.Run.Take
import Refine.LargeEngine.Proof.Run.Send
/-! Steps of a run, and what it gives after the pass. -/
noncomputable section
namespace Refine.LargeEngine.Start
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false

variable [W : Fact Words64] {r : run.Run} {s : Party}

theorem stage_eq {P : Plan} (h : Formed P) {i : Usize} (hi : i.val < 2 ^ 40) : places.stage P i = ok (stage P i.val) :=
  Build.eq_ok (((ordered_holds W.out P h).1 i).2.1 (by omega))
theorem round_lt (h : s.Ready) : s.round < 2 ^ 39 := by
  have := levels_ok h.plan.1
  have := h.plan.1.mass
  have := Build.last_le s.plan
  have := h.plan.2.2.2
  unfold rounds at this; omega
theorem stage_of (h : IsParty r s) (hs : s.Ready) : places.stage r.plan r.round = ok (stage s.plan s.round) := by
  have := round_lt hs
  rw [h.names.1, ← h.names.2.2.2.1, stage_eq hs.plan.1 (by rw [h.names.2.2.2.1]; omega)]
theorem passed_eq (h : IsParty r s) (hs : s.Ready) : run.Run.passed r = ok (decide s.Passed) := by
  simp [run.Run.passed, h.names.2.2.2.2, stage_of h hs, stageEq, Party.Passed]; congr

theorem step_dropped (h : Dropped r) (k : Keys) (b : Slice U8) (fresh : Array U8 32#usize) :
    run.Run.step r k b fresh ⦃ o r' => o = .Err .Order ∧ Dropped r' ⦄ := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
  simp only [run.Run.step, stage_eq h2 h3, stageEq, bind_tc_ok, h1, if_true, alloc.vec.Vec.clear, uncurry_apply_pair, Bool.false_eq_true,
    if_false, ite_self, spec_ok]
  exact ⟨rfl, ⟨rfl, h2, h3⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- What a step gives for the value y of the specification. -/
def Stepped (y : Except Abort (Option Bytes × Party)) (o : core.result.Result (Option (alloc.vec.Vec U8)) Abort) (r' : run.Run) : Prop := match y with
  | .ok y => (∃ m, o = .Ok m ∧ m.map (bytes ·.val) = y.1) ∧ IsParty r' y.2 ∧ y.2.Ready
  | .error e => o = .Err e ∧ Dropped r'
theorem step_running (h : IsParty r s) (hs : s.Ready) (hp : ¬ s.Passed) (k : Keys) (hk : s.Owns k) (b : Slice U8) (hb : b.val.length < 2 ^ 56)
    (fresh : Array U8 32#usize) {y : Except Abort (Option Bytes × Party)} (hy : (s.step k (bytes b.val) (bytes fresh.val)).run = some y) :
    run.Run.step r k b fresh ⦃ o r' => Stepped y o r' ⦄ := by
  have um := Calls.wide
  have lt := round_lt hs
  obtain ⟨n1, n2, n3, n4, n5⟩ := h.names
  have er : { r with stopped := false } = r := by cases r; simp_all
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (stored_spec k hk.1)
  obtain ⟨g, eg, hg⟩ := spec_imp_exists (SeedEngine.Proof.same_spec r.keys.val.deref z.val.deref)
  rw [deref_val, deref_val, ← bytes_inj, n3, hz, eq_comm (b := storedOf k)] at hg
  obtain ⟨u, eu, hu⟩ := spec_imp_exists (Pairs.blank_array fresh)
  have both : (if g = true then (do let b ← keys.blank fresh.to_slice; ok (¬ b)) else ok false : Result Bool) = ok (g && !u) := by
    cases g <;> cases u <;> simp [eu]
  have key : (g && !u) = true ↔ storedOf k = s.keys ∧ ¬ Unfilled (bytes fresh.val) := by
    rw [← hg, ← hu]; simp
  rw [Party.step, need_run, ← key] at hy
  simp only [run.Run.step, stage_of h hs, stageEq, bind_tc_ok, show ¬ stage s.plan s.round = .Over from hp, decide_false, Bool.false_eq_true,
    if_false, n5, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, ez, eg, lift, both, uncurry_apply_pair, er]
  generalize (g && !u) = good at key hy ⊢
  cases good
  · rw [if_neg (by simp)] at hy
    cases hy
    simp only [Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.clear, spec_ok]
    exact ⟨rfl, ⟨rfl, n1 ▸ hs.plan.1, show r.round.val < _ by omega⟩, rfl, rfl, rfl, rfl, rfl⟩
  have serve : Serve k s := ⟨hk.1, hk.2 (key.1 rfl).1⟩
  rw [if_pos rfl, bind_run, Option.bind_eq_some_iff] at hy
  obtain ⟨x, hx, hy⟩ := hy
  obtain ⟨⟨o, r'⟩, e, t1, t2, t3⟩ := spec_imp_exists (take_spec r s k b h hs hp serve hb x hx)
  simp only [if_true, e, bind_tc_ok, uncurry_apply_pair]
  cases x with
  | error a =>
    cases hy
    subst t3
    simp only [alloc.vec.Vec.clear, bind_tc_ok, spec_ok]
    exact ⟨rfl, ⟨rfl, t1 ▸ n1 ▸ hs.plan.1, by rw [t2]; omega⟩, rfl, rfl, rfl, rfl, rfl⟩
  | ok x =>
    obtain ⟨rfl, u1, u2, u3, u4⟩ := t3
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hy
    dsimp only
    step as ⟨i, ei⟩
    step with send_spec _ _ k fresh (u4 i (by rw [ei, t2, n4])) ⟨hk.1, u1 ▸ serve.2.1, u2 ▸ serve.2.2⟩ m hm as ⟨out, r'', v1, v2, v3⟩
    exact ⟨⟨_, rfl, v1⟩, v2, v3⟩

omit W
theorem _root_.Refine.LargeEngine.steps_holds : Steps := fun W r k b fresh hb => have := Fact.mk W
  ⟨fun h => step_dropped h k b fresh, fun s h hs => ⟨fun hp => by
    simp [run.Run.step, stage_of h hs, stageEq, show stage s.plan s.round = .Over from hp, h.names.2.2.2.2],
    fun hp hk _ hy => step_running h hs hp k hk b hb fresh hy⟩⟩

theorem _root_.Refine.LargeEngine.outputs_holds : Outputs := by
  intro W r w
  have := Fact.mk W
  refine ⟨fun h => by simp [run.Run.output, run.Run.digest, run.Run.passed, h.stopped.1], fun s h hs => ⟨fun hp => hs.stands ?_, ?_, ?_⟩⟩
  · have := stage_over.1 hp
    unfold rounds at this; omega
  · have l := h.points.length_eq
    simp only [run.Run.output, passed_eq h hs, h.names.1, (Build.reading_holds W).2.2.2.2.2.2.2.2.2.2.1, bind_tc_ok, decide_eq_true_eq]
    by_cases hp : s.Passed
    · by_cases c : Open s.plan w
      · have lt : w.val < r.points.val.length := by rw [l, hs.points.1]; exact c.1
        rw [if_pos hp, if_pos c, Build.idx _ _ lt, bind_tc_ok, if_pos ⟨hp, c⟩]
        exact (spec_ok _).2 (forall₂_getD h.points lt none)
      · rw [if_pos hp, if_neg c, if_neg fun e => c e.2]
        exact (spec_ok _).2 rfl
    · simp [hp, Matches]
  · by_cases hp : s.Passed <;> simp [run.Run.digest, passed_eq h hs, hp, Matches, h.bytes.1]

end Refine.LargeEngine.Start
