import Shared.Games.Base.Mean
import MoulinMajority.Model.Bytes.Game
import MoulinMajority.Proof.FlowMove
noncomputable section
namespace MoulinMajority.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup}

def Same (a a' : PrepRun G) : Prop := (a.transcript.past ≠ [] → a'.own.1.named = a.own.1.named) ∧ (2 ≤ a.transcript.past.length → a'.own.2 = a.own.2) ∧
  a.transcript.past.length ≤ a'.transcript.past.length ∧ (a.wait = none → a'.wait = none)
theorem Same.refl (a : PrepRun G) : Same a a := ⟨fun _ => rfl, fun _ => rfl, le_rfl, id⟩
def Seated (z : GameState G) : Prop := ∀ a ∈ z.1.runs, a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers
theorem Seated.set {z z' : GameState G} {c : ℕ} {a a'} (s : Seated z) (hc : z.1.runs[c]? = some a) (h : z'.1.runs = z.1.runs.set c a')
    (e : a'.party = a.party ∧ a'.transcript.task = a.transcript.task) : Seated z' := fun b m => by
  rcases List.mem_or_eq_of_mem_set (h ▸ m) with m | rfl
  · exact s b m
  · rw [e.1, e.2]; exact s a (List.mem_of_getElem? hc)
def Kept' (z z' : GameState G) : Prop :=
  (∀ (e : ℕ) (a : PrepRun G), z.1.runs[e]? = some a → ∃ a', z'.1.runs[e]? = some a' ∧ Same a a') ∧ (Seated z → Seated z')
theorem Kept'.of_eq {z z' : GameState G} (h : z'.1.runs = z.1.runs) : Kept' z z' := ⟨fun _ a e => ⟨a, h ▸ e, .refl a⟩, fun s a m => s a (h ▸ m)⟩
theorem get_set {A : Type} {l : List A} {c e : ℕ} {a a' b : A} (hc : l[c]? = some a) (he : l[e]? = some b) :
    (l.set c a')[e]? = some (if e = c then a' else b) := by
  by_cases q : e = c
  · subst q; simp [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1]
  · rw [List.getElem?_set_ne (Ne.symm q), he, if_neg q]
theorem Kept'.set {z z' : GameState G} {c : ℕ} {a a'} (hc : z.1.runs[c]? = some a) (h : z'.1.runs = z.1.runs.set c a') (s : Same a a')
    (u : a'.party = a.party ∧ a'.transcript.task = a.transcript.task) : Kept' z z' := by
  refine ⟨fun e b he => ?_, fun s => s.set hc h u⟩
  refine ⟨_, h ▸ get_set hc he, ?_⟩
  split_ifs with q
  · subst q; obtain rfl := Option.some.inj (hc.symm.trans he); exact s
  · exact .refl b
theorem settle_runs (η : Hooks G X) (w : World G) (c : ℕ) (a : PrepRun G) (y : PreCommit G (PrepResult G)) (s : State G) :
    Leaves (fun r => ∃ a', r.1.2.runs = w.runs.set c a' ∧ a'.own = a.own ∧ a'.transcript = a.transcript ∧ a'.party = a.party)
      ((w.settle (mode η fun _ _ _ => pure 0) c a y).run s) := by
  cases y with
  | send m k => exact ⟨_, rfl, rfl, rfl, rfl⟩
  | fail => exact ⟨_, rfl, rfl, rfl, rfl⟩
  | ask x => exact x.elim
  | done κ =>
    rw [settle_done]
    cases h : a.transcript.sid with
    | none => rw [pass_none (a := { a with result := some κ }) _ _ h]; exact ⟨_, rfl, rfl, rfl, rfl⟩
    | some I =>
      rw [pass_eq (a := { a with result := some κ }) _ _ h, StateT.run_bind]
      refine leaves_bind (P := fun r => r.1.runs = w.runs.set c { a with result := some κ }) ?_ fun r e => ?_
      · unfold World.firstAt; split_ifs
        · rfl
        · rw [StateT.run_map]; exact leaves_map _ fun _ => rfl
      · rw [StateT.run_map]; exact leaves_map _ fun _ => ⟨_, e, rfl, rfl, rfl⟩
def ownAfter (a : PrepRun G) (p : Private G) (d : ℕ → Pair) : Private G × (ℕ → Pair) := let n := a.transcript.past.length
  (⟨if n = 0 then p.named else a.own.1.named, a.transcript.task.receives n a.own.1.received p.received, ∅⟩, if n = 1 then d else a.own.2)
theorem reply_runs {z : GameState G} {c : ℕ} {a} (ha : z.1.runs[c]? = some a) (r p d v) : Leaves (fun y => ∃ a', y.2.1.runs = z.1.runs.set c a' ∧
    (a'.party = a.party ∧ a'.transcript.task = a.transcript.task) ∧ if ∃ y, a.heard r p = some (.inr y) then a'.own = ownAfter a p d ∧ a'.transcript.past = r :: a.transcript.past else a' = { a with wait := none })
    ((StepCall.reply c r p d v).answer z) := by
  obtain ⟨w, s⟩ := z
  simp only at ha
  rcases h : a.heard r p with _ | x | y
  · simp only [StepCall.answer, ha, h]; exact ⟨_, rfl, ⟨rfl, rfl⟩, by simp⟩
  · simp only [StepCall.answer, ha, h]; exact ⟨_, rfl, ⟨rfl, rfl⟩, by simp⟩
  · simp only [StepCall.answer, ha, h]
    refine leaves_bind (settle_runs _ w c _ y s) fun r u => ?_
    obtain ⟨a', e, o, q, u⟩ := u
    refine ⟨a', e, ⟨u, by rw [q]⟩, ?_⟩
    rw [if_pos ⟨y, rfl⟩, o, q]; exact ⟨rfl, rfl⟩
theorem reply_kept (z : GameState G) (c r p d v) : Leaves (fun y => Kept' z y.2) ((StepCall.reply c r p d v).answer z) := by
  cases ha : z.1.runs[c]? with
  | none => obtain ⟨w, s⟩ := z; simp only at ha; simp only [StepCall.answer, ha]; exact .of_eq rfl
  | some a =>
    rw [← bind_pure (StepCall.answer _ z)]
    refine leaves_bind (reply_runs ha r p d v) fun y ⟨a', e, u, q⟩ => .set ha e ?_ u
    split_ifs at q with h
    · refine ⟨fun n => ?_, fun n => ?_, by simp [q.2], fun n => ?_⟩
      · simp [q.1, ownAfter, n]
      · simp [q.1, ownAfter, show a.transcript.past.length ≠ 1 by omega]
      · obtain ⟨y, h⟩ := h; simp [Run.heard, Run.take, n] at h
    · rw [q]; exact ⟨fun _ => rfl, fun _ => rfl, le_rfl, fun _ => rfl⟩
theorem move_after (x : OnlineMove G) (z : GameState G) : Leaves (fun y => y.2.1 = z.1) ((StepCall.move (.online x)).answer z) := by
  simp only [StepCall.answer, host, answer_after, StateT.run_map, Functor.map_map]; exact leaves_map _ fun _ => rfl
theorem move_look (z : GameState G) : Leaves (fun y => y.2.1 = z.1) ((StepCall.move .look).answer z) := rfl
theorem move_start (j t) (z : GameState G) : Leaves (fun y => Kept' z y.2) ((StepCall.move (.start j t)).answer z) := by
  simp only [StepCall.answer, host, answer_start, StateT.run_bind]
  refine leaves_bind (P := fun r : (Response G × World G) × State G => z.1.runs <+: r.1.2.runs ∧
    ∀ a ∈ r.1.2.runs, a ∈ z.1.runs ∨ a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers) (leaves_bind (leaves_true _) fun b _ => ?_) fun r e =>
    show Kept' z _ from ⟨fun c a ha => ?_, fun s a m => (e.2 a m).elim (s a) id⟩
  · show Leaves _ (Prog.ret _)
    split_ifs with st
    · exact ⟨List.prefix_append .., fun a m => (List.mem_append.1 m).imp_right fun m => by
        rw [List.mem_singleton.1 m]; exact (mem_sdiff.1 st.2.1).1⟩
    · exact ⟨List.prefix_rfl, fun _ => .inl⟩
  · obtain ⟨⟨l, e⟩, -⟩ := e
    exact ⟨a, by show r.1.2.runs[c]? = _; rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1, ha], .refl a⟩
theorem next_world (c r p) (z : GameState G) : Leaves (fun y => y.2.1 = z.1) ((StepCall.next c r p).answer z) := by
  obtain ⟨w, s⟩ := z
  simp only [StepCall.answer]
  split
  · split
    · exact leaves_map _ fun _ => rfl
    · rfl
  · rfl
theorem move_stop (c) (z : GameState G) : ∃ y w, (StepCall.move (.abort c)).answer z = pure (y, w, z.2) ∧ Kept' z (w, z.2) ∧
    ∀ keys d, y = .disclosed keys d → ∃ a, z.1.runs[c]? = some a ∧ keys = (z.1.own a).streams ∧ d = a.own.2 ∧
      w.runs[c]? = some { a with wait := none } := by
  simp only [StepCall.answer, host, answer_stop]
  cases ha : z.1.runs[c]? with
  | none => exact ⟨_, _, rfl, .of_eq rfl, nofun⟩
  | some a =>
    refine ⟨_, _, rfl, .set ha rfl ⟨fun _ => rfl, fun _ => rfl, le_rfl, fun _ => rfl⟩ ⟨rfl, rfl⟩, fun keys d e => ⟨a, rfl, ?_⟩⟩
    simp only at e
    split_ifs at e
    cases e; exact ⟨rfl, rfl, by simpa using get_set ha ha⟩
end MoulinMajority.Linking.Place
