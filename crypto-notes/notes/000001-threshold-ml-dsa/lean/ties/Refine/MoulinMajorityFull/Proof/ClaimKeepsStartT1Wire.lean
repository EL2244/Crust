import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.StartOpenTests
import MoulinMajority.Proof.Packed.Base
open Moulin.Proof.Box MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
open Refine.MoulinMajorityFull.Msg (runW runW_bind)
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

theorem answer_start_no (z : World G) (st : State G) (j : Party G) (t : MoulinMajority.Task G)
    (hc : ¬ (t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.runs.length < G.maxRuns ∧ (st.share t j).isSome ∧
      (t.IsLeader j → z.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2))) :
    (MoulinMajority.answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.start j t) z).run st = (pure ((.quiet, z), st) : Box.X _) := by
  simp only [MoulinMajority.answer, mode, StateT.run_bind]
  show (pure ((st.share t j).isSome, st) >>= _ : Box.X _) = _
  rw [LawfulMonad.pure_bind]
  simp only
  rw [if_neg hc]
  rfl
theorem runW_start_no (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (j : Party G) (t : MoulinMajority.Task G)
    (hc : ¬ (t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ b.1.1.runs.length < G.maxRuns ∧ (b.1.2.share t j).isSome ∧
      (t.IsLeader j → b.1.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2))) :
    runW k X ch (MoulinMajority.down (.start j t)) w b f = ((some .quiet, w), b, f) := by
  obtain ⟨⟨z, st⟩, sb⟩ := b
  have e : coreAt X ch (.move (.start j t)) (z, st) f = (.quiet, (z, st), f) := by
    unfold coreAt
    simp only [StepCall.answer, host, answer_start_no z st j t hc]
    rfl
  show ((some (vaultAt k X ch (.start j t) ((z, st), sb) f).1, w), (vaultAt k X ch (.start j t) ((z, st), sb) f).2.1,
    (vaultAt k X ch (.start j t) ((z, st), sb) f).2.2) = _
  unfold vaultAt
  simp only [Vault.answer, bare]
  show (let w' := coreAt X ch (.move (.start j t)) (z, st) f; ((some w'.1, w), (w'.2.1, sb), w'.2.2)) = _
  rw [e]
theorem openRest_no (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (j : Party G) (parts : List Bytes)
    (t : MoulinMajority.Task G) (keys : Party G → ℕ)
    (hc : ¬ (t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ b.1.1.runs.length < G.maxRuns ∧ (b.1.2.share t j).isSome ∧
      (t.IsLeader j → b.1.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2))) :
    runW k X ch (openRest k w j parts t keys) w b f = ((none, w), b, f) := by
  unfold openRest
  rw [runW_bind, runW_count]
  simp only
  rw [runW_bind, runW_start_no k X ch w b f j t hc]
  rfl
theorem wireAt_start_some (ws : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (j : Party G) (dd : Bytes) {m : Bytes}
    (h : (wireAt k X ch (.start j dd) ws b f).1 = some m) :
    ∃ parts task keys, testsOf X ws j dd = some (parts, task, keys) ∧ task.Ok ∧ j ∈ (task.parties ∪ task.receivers) \ G.corrupt := by
  have e0 : wireAt k X ch (.start j dd) ws b f =
      (let y := runW k X ch (act k (.start j dd)) ws b f; (y.1.1, (y.1.2, y.2.1), y.2.2)) := rfl
  have e1 : act k (.start j dd) = MoulinMajority.startRun k j dd := rfl
  have e2 : runW k X ch (MoulinMajority.startRun k j dd) ws b f = runW k X ch (openWith ws j dd (openRest k ws j)) ws b f := by
    rw [opening_eq, runW_bind]; rfl
  rw [e0, e1, e2, open_tests] at h
  cases hT : testsOf X ws j dd with
  | none => simp [hT] at h
  | some v =>
    obtain ⟨parts, task, keys⟩ := v
    refine ⟨parts, task, keys, rfl, ?_⟩
    simp only [hT] at h
    by_contra hc
    have hc' : ¬ (task.Ok ∧ j ∈ (task.parties ∪ task.receivers) \ G.corrupt ∧ b.1.1.runs.length < G.maxRuns ∧ (b.1.2.share task j).isSome ∧
        (task.IsLeader j → b.1.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = task.cap.1) < task.cap.2)) :=
      fun hh => hc ⟨hh.1, hh.2.1⟩
    rw [openRest_no k X ch ws b f j parts task keys hc'] at h
    simp at h

end Refine.MoulinMajorityFull
