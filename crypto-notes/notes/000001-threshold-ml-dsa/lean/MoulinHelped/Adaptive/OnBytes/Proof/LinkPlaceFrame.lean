-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPlaceFrame`.
import Shared.Games.Base.Mean
import MoulinHelped.Adaptive.OnBytes.Proof.ByteFacts
import MoulinHelped.Adaptive.Static.Proof.FlowMove
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup}

def Same (a a' : PrepRun G) : Prop := (a.transcript.past ≠ [] → ∀ i A, a.own.1.named i = some A → a'.own.1.named i = some A) ∧ (2 ≤ a.transcript.past.length → a'.own.2 = a.own.2) ∧
  a.transcript.past.length ≤ a'.transcript.past.length ∧ (a.wait = none → a'.wait = none)
theorem Same.refl (a : PrepRun G) : Same a a := ⟨fun _ _ _ h => h, fun _ => rfl, le_rfl, id⟩
def Seated (z : Stand G) : Prop := (∀ a ∈ z.w.runs, a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers) ∧ ∀ y ∈ z.w.committed, y.2 = 0
def Kept' (z z' : Stand G) : Prop :=
  (∀ (e : ℕ) (a : PrepRun G), z.w.runs[e]? = some a → ∃ a', z'.w.runs[e]? = some a' ∧ Same a a') ∧ (Seated z → Seated z') ∧
  (∀ (e : ℕ) (a : OnlineRun G), z.s.runs[e]? = some a → ∃ a', z'.s.runs[e]? = some a' ∧ a'.party = a.party ∧ a'.own.2 .wideMask = a.own.2 .wideMask) ∧
  ∀ (e : ℕ) (a a' : PrepRun G), z.w.runs[e]? = some a → z'.w.runs[e]? = some a' → a'.party = a.party
/-- A step that is no fall. -/
def Stays (z z' : Stand G) : Prop := Kept' z z' ∧ z'.falls = z.falls
theorem Kept'.refl (z : Stand G) : Kept' z z := ⟨fun _ a e => ⟨a, e, .refl a⟩, id, fun _ a e => ⟨a, e, rfl, rfl⟩, fun _ _ _ e e' => by rw [e] at e'; cases e'; rfl⟩
theorem Stays.refl (z : Stand G) : Stays z z := ⟨.refl z, rfl⟩
theorem Stays.fallen {z z' : Stand G} (h : Stays z z') : z'.fallen = z.fallen := by unfold Stand.fallen; rw [h.2]
theorem get_set {A : Type} {l : List A} {c e : ℕ} {a a' b : A} (hc : l[c]? = some a) (he : l[e]? = some b) :
    (l.set c a')[e]? = some (if e = c then a' else b) := by
  by_cases q : e = c
  · subst q; simp [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1]
  · rw [List.getElem?_set_ne (Ne.symm q), he, if_neg q]
def ownAfter (a : PrepRun G) (p : Private G) (d : ℕ → Pair) : Private G × (ℕ → Pair) := let n := a.transcript.past.length
  (⟨if n = 0 then p.named else a.own.1.named, a.transcript.task.receives n a.own.1.received p.received, ∅⟩, if n = 1 then d else a.own.2)
theorem leaves_weaken {Z β : Type} {V : Z → Type} {P P' : β → Prop} {p : Prog Z V β} (h : Leaves P p) (u : ∀ b, P b → P' b) : Leaves P' p := by
  rw [← bind_pure p]; exact leaves_bind h u
theorem leaves_map' {Z β γ : Type} {V : Z → Type} {P : β → Prop} {P' : γ → Prop} {p : Prog Z V β} {f : β → γ} (h : Leaves P p) (u : ∀ b, P b → P' (f b)) :
    Leaves P' (f <$> p) := leaves_bind h u
theorem Same.trans {a b c : PrepRun G} (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨fun n i A e => h'.1 (fun q => n (List.length_eq_zero_iff.1 (by have := h.2.2.1; rw [q] at this; simpa using this))) i A (h.1 n i A e),
    fun n => (h'.2.1 (n.trans h.2.2.1)).trans (h.2.1 n), h.2.2.1.trans h'.2.2.1, fun n => h'.2.2.2 (h.2.2.2 n)⟩
/-- Runs after the commit point keep their parties and wide masks. -/
def Holds (s s' : State G) : Prop := ∀ (e : ℕ) (a : OnlineRun G), s.runs[e]? = some a → ∃ a', s'.runs[e]? = some a' ∧ a'.party = a.party ∧ a'.own.2 .wideMask = a.own.2 .wideMask
theorem Holds.of_eq {s s' : State G} (h : s'.runs = s.runs) : Holds s s' := fun _ a e => ⟨a, h ▸ e, rfl, rfl⟩
theorem Holds.trans {s s' s'' : State G} (h : Holds s s') (h' : Holds s' s'') : Holds s s'' := fun e a q =>
  let ⟨b, hb, x, y⟩ := h e a q; let ⟨c, hc, x', y'⟩ := h' e b hb; ⟨c, hc, x'.trans x, y'.trans y⟩
theorem Holds.set {s s' : State G} {c : ℕ} {a a'} (hc : s.runs[c]? = some a) (h : s.runs.set c a' <+: s'.runs) (p : a'.party = a.party) (o : a'.own = a.own) :
    Holds s s' := fun e b he => by
  obtain ⟨m, hm⟩ := h
  have q := get_set (a' := a') hc he
  refine ⟨_, by rw [← hm, List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1, q], ?_⟩
  split_ifs with u
  · subst u; obtain rfl := Option.some.inj (hc.symm.trans he); exact ⟨p, by rw [o]⟩
  · exact ⟨rfl, rfl⟩
theorem Holds.more {s s' : State G} (h : s.runs <+: s'.runs) : Holds s s' := fun e b he => by
  obtain ⟨m, hm⟩ := h
  exact ⟨b, by rw [← hm, List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he], rfl, rfl⟩
theorem Kept'.trans {z z' z'' : Stand G} (h : Kept' z z') (h' : Kept' z' z'') : Kept' z z'' := by
  refine ⟨fun e a q => ?_, fun s => h'.2.1 (h.2.1 s), Holds.trans h.2.2.1 h'.2.2.1, fun e a a'' q q'' => ?_⟩
  · obtain ⟨b, hb, x⟩ := h.1 e a q; obtain ⟨c, hc, y⟩ := h'.1 e b hb; exact ⟨c, hc, x.trans y⟩
  · obtain ⟨b, hb, -⟩ := h.1 e a q; exact (h'.2.2.2 e b a'' hb q'').trans (h.2.2.2 e a b q hb)
/-- No commit has added anything. -/
abbrev Zero (w : World G) : Prop := ∀ y ∈ w.committed, y.2 = 0
theorem Kept'.late {z z' : Stand G} (h : z'.w = z.w) (o : Holds z.s z'.s) : Kept' z z' :=
  ⟨fun _ a e => ⟨a, h ▸ e, .refl a⟩, fun s => by unfold Seated; rw [h]; exact s, o, fun _ _ _ e e' => by rw [h, e] at e'; cases e'; rfl⟩
theorem Kept'.set {z z' : Stand G} {c : ℕ} {a a'} (hc : z.w.runs[c]? = some a) (h : z'.w.runs = z.w.runs.set c a') (s : Same a a')
    (u : a'.party = a.party ∧ a'.transcript.task = a.transcript.task) (zero : Zero z.w → Zero z'.w) (o : Holds z.s z'.s) : Kept' z z' := by
  refine ⟨fun e b he => ?_, fun st => ⟨fun b m => ?_, zero st.2⟩, o, fun e b b' he he' => ?_⟩
  · refine ⟨_, h ▸ get_set hc he, ?_⟩
    split_ifs with q
    · subst q; obtain rfl := Option.some.inj (hc.symm.trans he); exact s
    · exact .refl b
  · rcases List.mem_or_eq_of_mem_set (h ▸ m) with m | rfl
    · exact st.1 b m
    · rw [u.1, u.2]; exact st.1 a (List.mem_of_getElem? hc)
  · rw [h, get_set hc he] at he'
    obtain rfl := Option.some.inj he'
    split_ifs with q
    · subst q; obtain rfl := Option.some.inj (hc.symm.trans he); exact u.1
    · rfl

section Steps
variable [Bad]
/-- The hooks of the game, with any source of wide masks. -/
abbrev hooks (v : Bool → X Vals) : Hooks G X := { realHooks with wideMask := v }
theorem serve_runs (s : State G) (a : OnlineRun G) (x : Ask) : Leaves (fun r => r.2.runs = s.runs) (s.serve a x) := by
  cases x <;> first | exact leaves_map _ fun _ => rfl | rfl
theorem settle_holds (v) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, Leaves (fun r => Holds s r.2) (State.settle (hooks v) c p s) := by
  induction p with
  | done b =>
    intro s e a q
    refine ⟨_, (List.getElem?_modify ..).trans (by rw [q]; rfl), ?_⟩
    split_ifs
    · refine ⟨rfl, ?_⟩
      simp only [OnlineRun.ready]
      cases b <;> simp [Function.update_of_ne]
    · exact ⟨rfl, rfl⟩
  | fail => exact fun s => Holds.of_eq rfl
  | send m k ih =>
    intro s
    cases h : s.runs[c]? with
    | none => simp only [State.settle, h]; exact Holds.of_eq rfl
    | some a =>
      simp only [State.settle, h, Option.elim, realHooks, pure_bind, Option.getD_some]
      exact Holds.set h List.prefix_rfl rfl rfl
  | ask x k ih =>
    intro s
    cases h : s.runs[c]? with
    | none => simp only [State.settle, h]; exact Holds.of_eq rfl
    | some a =>
      simp only [State.settle, h, Option.elim]
      exact leaves_bind (serve_runs s a x) fun r e => leaves_weaken (ih r.1 r.2) fun _ q => (Holds.of_eq e).trans q
theorem enter_holds (v) (e : Entry G) (s : State G) : Leaves (fun r => Holds s r.2) (State.enter (hooks v) e s) := by
  unfold State.enter
  rcases e.transcript.task with ρ | _ | _
  all_goals
    refine leaves_bind (leaves_true _) fun y _ => leaves_weaken (settle_holds v _ _ _) fun _ q => Holds.trans ?_ q
    exact Holds.more (List.prefix_append ..)
theorem enter_wide (v : Vals) (e : Entry G) (s : State G) (mk : e.transcript.task matches .keygen _) :
    Leaves (fun r => ∃ a', r.2.runs[s.runs.length]? = some a' ∧ a'.party = e.party ∧ a'.own.2 Output.wideMask = e.out Output.wideMask + v)
      (State.enter (hooks fun _ => pure v) e s) := by
  unfold State.enter
  rcases ht : e.transcript.task with ρ | _ | _
  · simp only [map_pure, pure_bind]
    refine leaves_weaken (settle_holds _ _ _ _) fun r q => ?_
    obtain ⟨a', h1, h2, h3⟩ := q s.runs.length _ (List.getElem?_concat_length)
    exact ⟨a', h1, h2, by rw [h3]; simp⟩
  all_goals simp [ht] at mk
theorem settle_runs (v) (w : World G) (c : ℕ) (a : PrepRun G) (y : PreCommit G (PrepResult G)) (s : State G) :
    Leaves (fun r => ∃ a', r.1.2.runs = w.runs.set c a' ∧ a'.own = a.own ∧ a'.transcript = a.transcript ∧ a'.party = a.party ∧
      (Zero w → Zero r.1.2) ∧ Holds s r.2) ((w.settle (mode (hooks v) fun _ _ _ => pure 0) c a y).run s) := by
  cases y with
  | send m k => exact ⟨_, rfl, rfl, rfl, rfl, id, .of_eq rfl⟩
  | fail => exact ⟨_, rfl, rfl, rfl, rfl, id, .of_eq rfl⟩
  | ask x => exact x.elim
  | done κ =>
    rw [settle_done]
    cases h : a.transcript.sid with
    | none => rw [pass_none (a := { a with result := some κ }) _ _ h]; exact ⟨_, rfl, rfl, rfl, rfl, id, .of_eq rfl⟩
    | some I =>
      rw [pass_eq (a := { a with result := some κ }) _ _ h, StateT.run_bind]
      refine leaves_bind (P := fun r => r.1.runs = w.runs.set c { a with result := some κ } ∧ (Zero w → Zero r.1) ∧ r.2 = s) ?_ fun r e => ?_
      · unfold World.firstAt; split_ifs
        · exact ⟨rfl, id, rfl⟩
        · exact ⟨rfl, fun z y m => (List.mem_append.1 m).elim (z y) fun m => by rw [List.mem_singleton.1 m], rfl⟩
      · rw [StateT.run_map]
        exact leaves_map' (enter_holds v _ r.2) fun _ q => ⟨_, e.1, rfl, rfl, rfl, e.2.1, e.2.2 ▸ q⟩
theorem early_runs {w : World G} {s : State G} {c : ℕ} {a} (ha : w.runs[c]? = some a) (r p d v) :
    Leaves (fun y => ∃ a', y.2.1.runs = w.runs.set c a' ∧ (a'.party = a.party ∧ a'.transcript.task = a.transcript.task) ∧
      (if ∃ y, a.heard r p = some (.inr y) then a'.own = ownAfter a p d ∧ a'.transcript.past = r :: a.transcript.past else a' = { a with wait := none }) ∧
      (Zero w → Zero y.2.1) ∧ Holds s y.2.2) (replyEarly c r p d v w s) := by
  rcases h : a.heard r p with _ | x | y
  · simp only [replyEarly, ha, h]; exact ⟨_, rfl, ⟨rfl, rfl⟩, by simp, id, .of_eq rfl⟩
  · simp only [replyEarly, ha, h]; exact ⟨_, rfl, ⟨rfl, rfl⟩, by simp, id, .of_eq rfl⟩
  · simp only [replyEarly, ha, h]
    refine leaves_map' (settle_runs _ w c _ y s) fun r u => ?_
    obtain ⟨a', e, o, q, u, z, hd⟩ := u
    refine ⟨a', e, ⟨u, by rw [q]⟩, ?_, z, hd⟩
    rw [if_pos ⟨y, rfl⟩, o, q]; exact ⟨rfl, rfl⟩
theorem early_wide {w : World G} {s : State G} {c : ℕ} {a} (ha : w.runs[c]? = some a) (st : Zero w) (mk : a.transcript.task matches .keygen _) (r p d v) {κ}
    (h : a.heard r p = some (.inr (.done κ))) (zero : ∀ o, κ.out a.party o .wideMask = 0) :
    Leaves (fun y => ∃ a', y.2.2.runs[s.runs.length]? = some a' ∧ a'.party = a.party ∧ a'.own.2 .wideMask = v) (replyEarly c r p d v w s) := by
  simp only [replyEarly, ha, h]
  generalize hb : ({ a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := _ } : PrepRun G) = b
  have b1 : b.party = a.party := by rw [← hb]
  have b2 : b.transcript.task = a.transcript.task := by rw [← hb]
  obtain ⟨I, hI⟩ : ∃ I, b.transcript.sid = some I := by
    rw [← hb]; simp only [Transcript.sid]
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]; exact ⟨_, rfl⟩
  rw [settle_done, pass_eq (a := { b with result := some κ }) _ _ hI, StateT.run_bind]
  refine leaves_map' (P := fun y => ∃ a', y.2.runs[s.runs.length]? = some a' ∧ a'.party = a.party ∧ a'.own.2 .wideMask = v) ?_ fun _ q => q
  refine leaves_bind (P := fun r => Zero r.1 ∧ r.2 = s) ?_ fun r e => ?_
  · unfold World.firstAt; split_ifs
    · exact ⟨st, rfl⟩
    · exact ⟨fun y m => (List.mem_append.1 m).elim (st y) fun m => by rw [List.mem_singleton.1 m], rfl⟩
  rw [StateT.run_map]
  have mk' : (World.entryAt r.1 I { b with result := some κ } κ).transcript.task matches .keygen _ := by
    show b.transcript.afterCommit.task matches .keygen _
    rcases ht : a.transcript.task with ρ | _ | _
    · rw [ht] at b2; simp [Transcript.afterCommit, b2, Task.slots]
    all_goals simp [ht] at mk
  refine leaves_map' (enter_wide v _ r.2 mk') fun y ⟨a', h1, h2, h3⟩ => ⟨a', e.2 ▸ h1, h2.trans b1, ?_⟩
  have c0 : (r.1.committed.lookup I).getD 0 = 0 := by
    cases q : r.1.committed.lookup I with
    | none => rfl
    | some u =>
      obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.1 q
      exact e.1 (I, u) (by rw [hl]; simp)
  rw [h3]
  simp [World.entryAt, c0, b1, zero]
theorem early_idle {w : World G} {s : State G} {c : ℕ} (r p d v v') (h : ¬ ∃ a ∈ w.runs[c]?, ∃ κ, a.heard r p = some (.inr (.done κ))) :
    replyEarly c r p d v w s = replyEarly c r p d v' w s ∧ Leaves (fun y => y.2.2 = s) (replyEarly c r p d v w s) := by
  cases ha : w.runs[c]? with
  | none => simp only [replyEarly, ha]; exact ⟨trivial, rfl⟩
  | some a =>
    rcases q : a.heard r p with _ | x | y
    · simp only [replyEarly, ha, q]; exact ⟨trivial, rfl⟩
    · simp only [replyEarly, ha, q]; exact ⟨trivial, rfl⟩
    · simp only [replyEarly, ha, q]
      cases y with
      | send m k => exact ⟨rfl, rfl⟩
      | fail => exact ⟨rfl, rfl⟩
      | ask x => exact x.elim
      | done κ => exact (h ⟨a, ha, κ, q⟩).elim
theorem late_holds (c r p) (s : State G) : Leaves (fun y => Holds s y.2) (replyLate c r p s) := by
  cases ha : s.runs[c]? with
  | none => simp only [replyLate, ha]; exact .of_eq rfl
  | some a =>
    have st : Holds s { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } :=
      .set ha List.prefix_rfl rfl rfl
    rcases q : a.heard r p with _ | x | y <;> simp only [replyLate, ha, q]
    exacts [.of_eq rfl, st, leaves_weaken (settle_holds _ c y _) fun _ u => st.trans u]
/-- A move that is no step of four rounds. -/
def _root_.MoulinHelped.Adaptive.OnlineMove.Slow : OnlineMove G → Prop | .fastSign .. | .fastNext .. => False | _ => True
theorem online_holds (x : OnlineMove G) (sl : x.Slow) (s : State G) : Leaves (fun y => Holds s y.2) (State.answer realHooks x s) := by
  cases x with
  | fastSign => exact sl.elim
  | fastNext => exact sl.elim
  | peek c r =>
    simp only [State.answer]
    split
    · exact leaves_map _ fun _ => .of_eq rfl
    · exact .of_eq rfl
  | ora z => exact leaves_map _ fun _ => .of_eq rfl
  | look => exact .of_eq rfl
  | next c r p =>
    cases ha : s.runs[c]? with
    | none => simp only [State.answer, ha]; exact .of_eq rfl
    | some a =>
      have st : Holds s { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } :=
        .set ha List.prefix_rfl rfl rfl
      rcases q : a.take s.tags (fun _ => False) r p with _ | x | y <;> simp only [State.answer, ha, q]
      exacts [.of_eq rfl, st, leaves_weaken (settle_holds _ c y _) fun _ u => st.trans u]
  | sign c ts msg =>
    cases ha : s.runs[c]? with
    | none => simp only [State.answer, ha]; exact .of_eq rfl
    | some a =>
      rcases q : a.result with _ | _ | pool <;> simp only [State.answer, ha, q]
      · exact .of_eq rfl
      · exact .of_eq rfl
      split_ifs
      all_goals first
        | exact Holds.of_eq rfl
        | exact leaves_weaken (settle_holds _ _ _ _) fun _ u => Holds.trans (Holds.set ha (List.prefix_append ..) (by rfl) (by rfl)) u
theorem open_holds (c ts msg) (s : State G) : Leaves (fun y => Holds s y.2) (State.open realHooks c ts msg s) := by
  cases ha : s.runs[c]? with
  | none => simp only [State.open, ha]; exact .of_eq rfl
  | some a =>
    rcases q : a.result with _ | _ | pool <;> simp only [State.open, ha, q]
    · exact .of_eq rfl
    · exact .of_eq rfl
    split_ifs
    · exact leaves_map' (settle_holds _ _ _ _) fun _ u => Holds.trans (Holds.set ha (List.prefix_append ..) (by rfl) (by rfl)) u
    · exact .of_eq rfl
end Steps
theorem reply_runs {z : Stand G} {c : ℕ} {a} (ha : z.w.runs[c]? = some a) (r p d v) : letI := Bad.of z.fallen
    Leaves (fun y => ∃ a', y.2.w.runs = z.w.runs.set c a' ∧ (a'.party = a.party ∧ a'.transcript.task = a.transcript.task) ∧
      if ∃ y, a.heard r p = some (.inr y) then a'.own = ownAfter a p d ∧ a'.transcript.past = r :: a.transcript.past else a' = { a with wait := none })
    ((StepCall.reply c r p d v).answer z) :=
  leaves_map' (@early_runs G (Bad.of z.fallen) _ z.s _ _ ha r p d v) fun _ ⟨a', h1, h2, h3, _⟩ => ⟨a', h1, h2, h3⟩
theorem reply_kept (z : Stand G) (c r p d v) : Leaves (fun y => Stays z y.2) ((StepCall.reply c r p d v).answer z) := by
  letI := Bad.of z.fallen
  cases ha : z.w.runs[c]? with
  | none => simp only [StepCall.answer, replyEarly, ha]; exact .refl z
  | some a =>
    refine leaves_map' (early_runs (s := z.s) ha r p d v) fun y ⟨a', e, u, q, zero, o⟩ => ⟨.set ha e ?_ u zero o, rfl⟩
    split_ifs at q with h
    · refine ⟨fun n i A w => ?_, fun n => ?_, by simp [q.2], fun n => ?_⟩
      · simp [q.1, ownAfter, n, w]
      · simp [q.1, ownAfter, show a.transcript.past.length ≠ 1 by omega]
      · obtain ⟨y, h⟩ := h; simp [Run.heard, Run.take, n] at h
    · rw [q]; exact ⟨fun _ _ _ h => h, fun _ => rfl, le_rfl, fun _ => rfl⟩
/-- A key generation that passes its commit point enters with the given wide masks. -/
theorem reply_wide {z : Stand G} {c : ℕ} {a} (ha : z.w.runs[c]? = some a) (st : Seated z) (mk : a.transcript.task matches .keygen _) (r p d v) {κ}
    (h : @Run.heard G _ _ _ _ _ (Bad.of z.fallen) a r p = some (.inr (.done κ))) (zero : ∀ o, κ.out a.party o .wideMask = 0) :
    Leaves (fun y => ∃ a', y.2.s.runs[z.s.runs.length]? = some a' ∧ a'.party = a.party ∧ a'.own.2 .wideMask = v) ((StepCall.reply c r p d v).answer z) :=
  leaves_map' (@early_wide G (Bad.of z.fallen) _ z.s _ _ ha st.2 mk r p d v κ h zero) fun _ q => q
/-- A reply that passes no commit point reads no wide masks and adds no run. -/
theorem reply_idle {z : Stand G} {c : ℕ} (r p d v v') (h : ¬ ∃ a ∈ z.w.runs[c]?, ∃ κ, @Run.heard G _ _ _ _ _ (Bad.of z.fallen) a r p = some (.inr (.done κ))) :
    (StepCall.reply c r p d v).answer z = (StepCall.reply c r p d v').answer z ∧ Leaves (fun y => y.2.s = z.s) ((StepCall.reply c r p d v).answer z) :=
  have q := @early_idle G (Bad.of z.fallen) z.w z.s c r p d v v' h
  ⟨by simp only [StepCall.answer, q.1], leaves_map' q.2 fun _ u => u⟩
theorem look_eq (z : Stand G) : (StepCall.move (.online .look)).answer z =
    pure ((z.s.tags, z.s.runs.map (·.log.head?.elim .other (·.1.step)), z.s.stored.map fun y => (y.1, y.2.1)), z) := rfl
theorem move_after (x : OnlineMove G) (sl : x.Slow) (z : Stand G) : Leaves (fun y => Stays z y.2) ((StepCall.move (.online x)).answer z) := by
  letI := Bad.of z.fallen
  have go (x : OnlineMove G) (sl : x.Slow) : Leaves (fun y => Stays z y.2) ((fun r : x.Reply × GameState G => (r.1, { z with w := r.2.1, s := r.2.2 })) <$>
      host (mode realHooks fun _ _ _ => pure 0) (.online x) (z.w, z.s)) := by
    simp only [host, answer_after, StateT.run_map, Functor.map_map]
    exact leaves_map' (online_holds x sl z.s) fun _ q => ⟨.late rfl q, rfl⟩
  cases x with
  | fastSign => exact sl.elim
  | fastNext => exact sl.elim
  | peek c r => exact go (.peek c r) trivial
  | sign c ts msg => exact leaves_map' (open_holds c ts msg z.s) fun _ q => ⟨.late rfl q, rfl⟩
  | ora y => exact go (.ora y) trivial
  | next c r p => exact go (.next c r p) trivial
  | look => exact go .look trivial
theorem move_look (z : Stand G) : Leaves (fun y => Stays z y.2) ((StepCall.move .look).answer z) := Stays.refl z
theorem move_start (j t) (z : Stand G) : Leaves (fun y => Stays z y.2) ((StepCall.move (.start j t)).answer z) := by
  letI := Bad.of z.fallen
  refine leaves_map' (P := fun r : (Response G × World G) × State G => r = ((.quiet, z.w), z.s) ∨ j ∈ t.parties ∪ t.receivers ∧
    ∃ a : PrepRun G, a.party = j ∧ a.transcript.task = t ∧ ∃ a', r.1.2.runs = (z.w.runs ++ [a]).set z.w.runs.length a' ∧
      a'.transcript = a.transcript ∧ a'.party = a.party ∧ (Zero z.w → Zero r.1.2) ∧ Holds z.s r.2) ?_ fun r q => ⟨?_, rfl⟩
  · simp only [Adaptive.begin, StateT.run_bind]
    refine leaves_bind (P := fun r : Bool × State G => r.2 = z.s) (show z.s = z.s from rfl) fun b e => ?_
    split_ifs with st
    · rw [e]
      exact leaves_weaken (settle_runs _ _ _ _ _ _) fun r ⟨a', h1, _, h2, h3, h4, h5⟩ => .inr ⟨(mem_sdiff.1 st.2.1).1, _, rfl, rfl, a', h1, h2, h3, h4, h5⟩
    · rw [e]; exact .inl rfl
  · rcases q with rfl | ⟨m, a, h1, h2, a', h3, h4, h5, h6, h7⟩
    · exact .refl z
    rw [List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero] at h3
    have old {e : ℕ} {b} (q : z.w.runs[e]? = some b) : r.1.2.runs[e]? = some b := by
      rw [h3, List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1, q]
    refine ⟨fun e b q => ⟨b, old q, .refl b⟩, fun st => ⟨fun b mb => ?_, h6 st.2⟩, h7, fun e b b' q q' => ?_⟩
    · rcases List.mem_append.1 (h3 ▸ mb) with mb | mb
      · exact st.1 b mb
      · rw [List.mem_singleton.1 mb, h4, h5, h1, h2]; exact m
    · rw [show r.1.2.runs[e]? = some b from old q] at q'; cases q'; rfl
theorem next_world (c r p) (z : Stand G) : Leaves (fun y => Stays z y.2) ((StepCall.next c r p).answer z) :=
  leaves_map' (@late_holds G (Bad.of z.fallen) c r p z.s) fun _ q => ⟨.late rfl q, rfl⟩
theorem move_stop (c) (z : Stand G) : ∃ y z', (StepCall.move (.abort c)).answer z = pure (y, z') ∧ Stays z z' ∧
    ∀ keys d, y = .disclosed keys d → ∃ a, z.w.runs[c]? = some a ∧ keys = (@World.own (Bad.of z.fallen) G z.w a).streams ∧ d = a.own.2 ∧
      z'.w.runs[c]? = some { a with wait := none } := by
  letI := Bad.of z.fallen
  simp only [StepCall.answer, Stand.answer, Stand.move, host, answer_stop]
  cases ha : z.w.runs[c]? with
  | none => exact ⟨_, _, rfl, .refl z, nofun⟩
  | some a =>
    refine ⟨_, _, rfl, ⟨.set ha rfl ⟨fun _ _ _ h => h, fun _ => rfl, le_rfl, fun _ => rfl⟩ ⟨rfl, rfl⟩ id (.of_eq rfl), rfl⟩, fun keys d e => ⟨a, rfl, ?_⟩⟩
    simp only at e
    split_ifs at e
    cases e; exact ⟨rfl, rfl, by simpa using get_set ha ha⟩
theorem without_kept (z : Stand G) (j : Party G) : Kept' z (z.without j) ∧ (z.without j).fallen = insert j z.fallen ∧
    (∀ (e : ℕ), (z.without j).w.runs[e]?.map (fun a => (a.party, a.transcript, a.own.2)) = z.w.runs[e]?.map fun a => (a.party, a.transcript, a.own.2)) := by
  refine ⟨⟨fun e a q => ?_, fun st => ⟨fun a m => ?_, st.2⟩, fun e a q => ?_, fun e a a' q q' => ?_⟩, by simp [Stand.without, Stand.fallen], fun e => ?_⟩
  · refine ⟨_, (List.getElem?_map ..).trans (congrArg (Option.map _) q), fun _ i A h => ?_, fun _ => rfl, le_rfl, fun h => by simp [h]⟩
    dsimp only
    split_ifs
    · simp [World.own, h]
    · exact h
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact st.1 b mb
  · refine ⟨_, (List.getElem?_map ..).trans (congrArg (Option.map _) q), ?_⟩
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl⟩
  · simp only [Stand.without, List.getElem?_map, q, Option.map_some, Option.some.injEq] at q'
    rw [← q']
  · simp only [Stand.without, List.getElem?_map, Option.map_map]; rfl
end MoulinHelped.Adaptive.OnBytes.Linking.Place
