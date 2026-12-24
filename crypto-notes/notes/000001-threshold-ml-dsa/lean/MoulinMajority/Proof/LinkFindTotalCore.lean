import MoulinMajority.Proof.LinkFindTotalPure
import MoulinMajority.Proof.LinkPlaceEasy
noncomputable section
namespace MoulinMajority.ByteBlame.Finding.Total
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking
open Moulin.Proof.Box (Ora X)
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup} {f : ℕ → PrepRun G → PrepRun G} {w : World G} {z : GameState G} {c : ℕ}

def renamed (a : PrepRun G) (nm : Named G) : PrepRun G := { a with own := ({ a.own.1 with named := nm }, a.own.2) }
def Mild (f : ℕ → PrepRun G → PrepRun G) : Prop := ∀ e a, ∃ nm, f e a = renamed a nm
def remap (f : ℕ → PrepRun G → PrepRun G) (w : World G) : World G := { w with runs := w.runs.mapIdx f }
def remapZ (f : ℕ → PrepRun G → PrepRun G) (z : GameState G) : GameState G := (remap f z.1, z.2)
theorem remap_get (e : ℕ) : (remap f w).runs[e]? = (w.runs[e]?).map (f e) := List.getElem?_mapIdx
theorem set_remap (h : ∀ a, f c a = a) (L : List (PrepRun G)) (a) : (L.mapIdx f).set c a = (L.set c a).mapIdx f :=
  List.ext_getElem? fun e => by
    simp only [List.getElem?_set, List.getElem?_mapIdx, List.length_mapIdx]
    split_ifs with u
    exacts [by subst u; simp [h], rfl, rfl]
theorem settle_remap (η : Hooks G X) (h : ∀ a, f c a = a) (a : PrepRun G) (y : PreCommit G (PrepResult G)) (s : State G) :
    ((remap f w).settle (mode η fun _ _ _ => pure 0) c a y).run s =
      (fun r => ((r.1.1, remap f r.1.2), r.2)) <$> (w.settle (mode η fun _ _ _ => pure 0) c a y).run s := by
  cases y with
  | send m k => simp only [settle_fly, World.flown, remap, set_remap h]; rfl
  | fail => simp only [settle_fail, remap, set_remap h]; rfl
  | ask x => exact x.elim
  | done κ =>
    simp only [settle_done, remap, set_remap h]
    cases e : a.transcript.sid with
    | none => simp only [pass_none (a := { a with result := some κ }) _ _ e]; rfl
    | some I =>
      simp only [pass_eq (a := { a with result := some κ }) _ _ e, World.firstAt]
      split_ifs <;> simp only [StateT.run_bind, StateT.run_map, _root_.map_bind, bind_map_left, LawfulMonad.pure_bind, Functor.map_map] <;> rfl
theorem reply_remap (h : ∀ a, f c a = a) (r p d v) : (StepCall.reply c r p d v).answer (remapZ f z) =
    (fun y => (y.1, remapZ f y.2)) <$> (StepCall.reply c r p d v).answer z := by
  obtain ⟨w, s⟩ := z
  have e : (remap f w).runs[c]? = w.runs[c]? := by rw [remap_get]; cases w.runs[c]? <;> simp [h]
  rcases ha : w.runs[c]? with _ | a
  · simp only [StepCall.answer, remapZ, e, ha]; rfl
  rcases hy : a.heard r p with _ | x | y <;> simp only [StepCall.answer, remapZ, e, ha, hy]
  · simp only [remap, set_remap h]; rfl
  · simp only [remap, set_remap h]; rfl
  · rw [settle_remap _ h, Functor.map_map, Functor.map_map]
theorem next_remap (r p) : (StepCall.next c r p).answer (remapZ f z) = (fun y => (y.1, remapZ f y.2)) <$> (StepCall.next c r p).answer z := by
  obtain ⟨w, s⟩ := z
  simp only [StepCall.answer, remapZ]
  split
  · split
    · rw [Functor.map_map]
    · rfl
  · rfl
theorem after_remap (x : OnlineMove G) : (StepCall.move (.online x)).answer (remapZ f z) =
    (fun y => (y.1, remapZ f y.2)) <$> (StepCall.move (.online x)).answer z := by
  simp only [StepCall.answer, host, answer_after, StateT.run_map, Functor.map_map]; rfl
theorem look_remap : (StepCall.move .look).answer (remapZ f z) = (fun y => (y.1, remapZ f y.2)) <$> (StepCall.move .look).answer z := by
  simp only [StepCall.answer, host, answer_look, remapZ, remap, List.length_mapIdx]; rfl
theorem stop_remap (h : ∀ a, f c a = a) : (StepCall.move (.abort c)).answer (remapZ f z) =
    (fun y => (y.1, remapZ f y.2)) <$> (StepCall.move (.abort c)).answer z := by
  have e : (remap f z.1).runs[c]? = z.1.runs[c]? := by rw [remap_get]; cases z.1.runs[c]? <;> simp [h]
  simp only [StepCall.answer, host, answer_stop, remapZ, e]
  cases z.1.runs[c]? with
  | none => rfl
  | some a => simp only [remap, set_remap h]; rfl
theorem count_remap (m : Mild f) (p : PrepRun G → Bool) (hp : ∀ a nm, p (renamed a nm) = p a) (L : List (PrepRun G)) :
    (L.mapIdx f).countP p = L.countP p := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨nm, e⟩ := m 0 a
    rw [List.mapIdx_cons, List.countP_cons, List.countP_cons, ih fun e a => m (e + 1) a, e, hp]
theorem start_remap (m : Mild f) (h : ∀ a, f z.1.runs.length a = a) (j t) : (StepCall.move (.start j t)).answer (remapZ f z) =
    (fun y => (y.1, remapZ f y.2)) <$> (StepCall.move (.start j t)).answer z := by
  have st (b) : (remap f z.1).Starts j t b ↔ z.1.Starts j t b := by
    simp only [World.Starts, remap, List.length_mapIdx,
      count_remap m (fun a => decide (a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1)) fun _ _ => rfl]
  simp only [StepCall.answer, host, answer_start, remapZ, st, StateT.run_bind, _root_.map_bind]
  refine congrArg _ (funext fun b => ?_)
  split_ifs
  · have e : (remap f z.1).begun Task.plan j t = remap f (z.1.begun Task.plan j t) := by
      simp only [World.begun, remap, List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil, zero_add, h]
    rw [e]; rfl
  · rfl

def Born (z : GameState G) : Prop := ∀ a ∈ z.1.runs, a.party ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt ∧ (a.transcript.past = [] → ∀ f ∈ a.wait,
  a.log.head? = some ({}, {}) ∧ some f = (a.transcript.task.plan.party a.transcript.task a.party).cont)
def Moves' (z z' : GameState G) : Prop := (∀ (e : ℕ) a, z.1.runs[e]? = some a → ∃ a', z'.1.runs[e]? = some a' ∧ a'.party = a.party ∧
  a'.transcript.task = a.transcript.task ∧ (a' = a ∨ a'.wait = none ∧ a'.transcript = a.transcript ∨ a'.transcript.past.length = a.transcript.past.length + 1)) ∧ (Born z → Born z')
theorem Moves'.of_eq {z z' : GameState G} (h : z'.1 = z.1) : Moves' z z' :=
  ⟨fun _ a e => ⟨a, h ▸ e, rfl, rfl, .inl rfl⟩, fun b a m => b a (h ▸ m)⟩
theorem Moves'.set {z z' : GameState G} {a a'} (hc : z.1.runs[c]? = some a) (h : z'.1.runs = z.1.runs.set c a') (u : a'.party = a.party ∧ a'.transcript.task = a.transcript.task)
    (v : a'.wait = none ∧ a'.transcript = a.transcript ∨ a'.transcript.past.length = a.transcript.past.length + 1) : Moves' z z' := by
  refine ⟨fun e b he => ⟨_, h ▸ Place.get_set hc he, ?_⟩, fun B b m => ?_⟩
  · split_ifs with q
    · subst q; obtain rfl := Option.some.inj (hc.symm.trans he); exact ⟨u.1, u.2, .inr v⟩
    · exact ⟨rfl, rfl, .inl rfl⟩
  · rcases List.mem_or_eq_of_mem_set (h ▸ m) with m | rfl
    · exact B b m
    · refine ⟨u.1 ▸ u.2 ▸ (B a (List.mem_of_getElem? hc)).1, fun n f m => ?_⟩
      rcases v with v | v
      · rw [v.1] at m; cases m
      · rw [n] at v; cases v
theorem reply_moves (z : GameState G) (c r p d v) : Leaves (fun y => Moves' z y.2 ∧ ∀ a ∈ z.1.runs[c]?, ∀ a' ∈ y.2.1.runs[c]?,
    (a'.wait = none ∨ a'.transcript.past.length = a.transcript.past.length + 1) ∧
    ((∃ y, a.heard r p = some (.inr y)) → a'.transcript.past.length = a.transcript.past.length + 1)) ((StepCall.reply c r p d v).answer z) := by
  cases ha : z.1.runs[c]? with
  | none => obtain ⟨w, s⟩ := z; simp only at ha; simp only [StepCall.answer, ha]; exact ⟨.of_eq rfl, nofun⟩
  | some a =>
    refine Place.leaves_mono (Place.reply_runs ha r p d v) fun y ⟨a', e, u, q⟩ => ?_
    have v : a'.wait = none ∧ a'.transcript = a.transcript ∨ a'.transcript.past.length = a.transcript.past.length + 1 := by
      split_ifs at q
      exacts [.inr (by rw [q.2]; rfl), .inl (by rw [q]; exact ⟨rfl, rfl⟩)]
    refine ⟨.set ha e u v, ?_⟩
    rintro _ ⟨⟩ b m
    rw [e, Place.get_set ha ha, if_pos rfl] at m; cases m
    exact ⟨v.imp_left (·.1), fun h => by rw [if_pos h] at q; rw [q.2]; rfl⟩
theorem stop_moves (z : GameState G) (c) : Leaves (fun y => Moves' z y.2 ∧ ∀ a' ∈ y.2.1.runs[c]?, a'.wait = none)
    ((StepCall.move (.abort c)).answer z) := by
  simp only [StepCall.answer, host, answer_stop]
  cases ha : z.1.runs[c]? with
  | none => exact ⟨.of_eq rfl, fun a m => by rw [show _ = _ from ha] at m; cases m⟩
  | some a =>
    refine ⟨.set ha rfl ⟨rfl, rfl⟩ (.inl ⟨rfl, rfl⟩), fun b m => ?_⟩
    have := Place.get_set (a' := { a with wait := none }) ha ha
    rw [if_pos rfl] at this; cases this.symm.trans m; rfl
theorem start_moves (z : GameState G) (j t) : Leaves (fun y => Moves' z y.2) ((StepCall.move (.start j t)).answer z) := by
  simp only [StepCall.answer, host, answer_start, StateT.run_bind]
  refine leaves_bind (P := fun r : (Response G × World G) × State G => r.1.2 = z.1 ∨ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ r.1.2 = z.1.begun Task.plan j t)
    (leaves_bind (leaves_true _) fun b _ => ?_) fun r e => show Moves' z _ from ?_
  · show Leaves _ (Prog.ret _)
    split_ifs with st
    exacts [.inr ⟨st.2.1, rfl⟩, .inl rfl]
  · rcases e with e | ⟨hj, e⟩
    · exact .of_eq e
    · refine ⟨fun c a ha => ⟨a, ?_, rfl, rfl, .inl rfl⟩, fun B a m => ?_⟩
      · show r.1.2.runs[c]? = _
        rw [e, World.begun, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1, ha]
      · change a ∈ r.1.2.runs at m; rw [e] at m
        rcases List.mem_append.1 m with m | m
        · exact B a m
        · obtain rfl := List.mem_singleton.1 m; exact ⟨hj, fun _ f m => ⟨rfl, Eq.symm m⟩⟩
end MoulinMajority.ByteBlame.Finding.Total
