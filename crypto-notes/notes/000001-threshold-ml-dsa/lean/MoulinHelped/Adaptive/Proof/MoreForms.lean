import MoulinHelped.Adaptive.Proof.MoreRedo
import MoulinHelped.Adaptive.Static.Proof.PostBack
/-! # The moves before the commit point, written out -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {c : ℕ} {a : PrepRun G} {r : Broadcast G} {p : Private G} {i : Party G} {t : Task G}

/-- The state and the notes once the streams of the session of d are there. -/
def drawnAt (ω : ℕ → Coins G) (w : World G) (n : Notes G) (d : Transcript G) : World G × Notes G := match d.sid with
  | some I => if (w.tables.lookup I).isSome then (w, n) else
      ({ w with tables := (I, (ω n.coins.length).T) :: w.tables }, { n with coins := n.coins ++ [ω n.coins.length] })
  | none => (w, n)
/-- The dithers that run a holds after the reply r. -/
def dithAt (w : World G) (n : Notes G) (a : PrepRun G) (r : Broadcast G) : ℕ → Pair :=
  if Draws a then ((w.index (took a r).transcript).bind (n.coins[·]?)).elim 0 fun ω => nth (ω.dith a.party) else a.own.2
/-- The entry with what the simulator adds. -/
def withAdded (D : Finset (Party G)) (n : Notes G) (e : Entry G) : Entry G :=
  { e with out := e.out + (n.moved[e.runNo]?.bind fun y => n.coins[y.k]?.map fun ω => @Moved.added G (Bad.of D) y ω e.transcript.task e.party).getD 0 }
/-- The calls of a first commit. -/
def firstAt (F D : Finset (Party G)) (w : World G) (n : Notes G) (I : SessionId G) (b : PrepRun G) (κ : PrepResult G) : OverIdeal (World G × Notes G) :=
  if (w.committed.lookup I).isSome then pure (w, n) else
  ((w.index b.transcript).bind fun k => n.coins[k]?.map (k, ·)).elim (pure (w.add I 0, n)) fun y =>
    (fun v => (w.add I 0, { n with moved := n.moved ++ [v] })) <$> @Sim.opening G (Bad.of D) (w.frozen F D) b κ y.1 y.2
/-- A pass of the commit point. -/
def passAt (D : Finset (Party G)) (z : Stand G) (w : World G) (n : Notes G) (I : SessionId G) (b : PrepRun G) (κ : PrepResult G) :
    OverIdeal ((Response G × Stand G) × Notes G) := letI := Bad.of z.fallen; do
  let u ← firstAt z.fallen D w n I b κ
  (fun y => ((y.1.1, { z with w := u.1, s := y.1.2 }), y.2)) <$> State.enter (Sim.hooksAt D) (withAdded D u.2 (u.1.entryAt I b κ)) z.s u.2
/-- The party may start the task. -/
def Begins (z : Stand G) (i : Party G) (t : Task G) : Prop :=
  t.Ok ∧ i ∈ (t.parties ∪ t.receivers) \ z.fallen ∧ z.w.runs.length < G.maxRuns ∧ (z.s.share t i).isSome
/-- What a run says when it is told to abort. -/
def lastWord (F : Finset (Party G)) (w : World G) (a : PrepRun G) : Response G :=
  if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
    .disclosed (@World.own (Bad.of F) G w a).streams a.own.2 else .quiet
/-- Run c waits no more. -/
def hushed (z : Stand G) (c : ℕ) (a : PrepRun G) : Stand G := { z with w := { z.w with runs := z.w.runs.set c { a with wait := none } } }
/-- What run c makes of a reply. -/
abbrev hears (z : Stand G) (c : ℕ) (r : Broadcast G) (p : Private G) := @World.hears (Bad.of z.fallen) G z.w c r (z.names c p)
/-- The state, the notes and the run once the run has taken the reply. -/
def taken (ω : ℕ → Coins G) (z : Stand G) (n : Notes G) (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) : World G × Notes G × PrepRun G :=
  let u := drawnAt ω z.w n ⟨a.transcript.task, r :: a.transcript.past⟩
  (u.1, u.2, @heard (Bad.of z.fallen) G a r (z.names c p) (dithAt u.1 u.2 a r))

theorem moveAt_view : moveAt ω D .look z n = pure (((z.w.tags, z.w.runs.length), z), n) := rfl
theorem moveAt_abort : moveAt ω D (.abort c) z n = pure (z.w.runs[c]?.elim ((.quiet, z), n) fun a => ((lastWord z.fallen z.w a, hushed z c a), n)) := by
  letI := Bad.of z.fallen
  simp only [moveAt, Stand.move, host, answer_stop]
  cases z.w.runs[c]? <;> rfl
theorem moveAt_start : moveAt ω D (.start i t) z n =
    pure (if Begins z i t then ((.sent {}, { z with w := z.w.begun Task.plan i t }), n) else ((.quiet, z), n)) := by
  letI := Bad.of z.fallen
  by_cases h : Begins z i t
  · have h' : t.Ok ∧ i ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.w.runs.length < G.maxRuns ∧ (z.s.share t i).isSome = true := by
      rw [corrupt_of]; exact h
    rw [if_pos h]
    show (_ <$> (if _ then _ else _ : StateT (State G) (Sims G) _).run z.s).run n = _
    rw [if_pos h']
    simp only [World.settle, World.begun, Plan.party, PartySteps.bind_eq, exchange, PartySteps.bind, PartySteps.cont]
    rw [List.set_append_right _ _ (le_refl _), Nat.sub_self]
    simp [Run.send]
  · have h' : ¬ (t.Ok ∧ i ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.w.runs.length < G.maxRuns ∧ (z.s.share t i).isSome = true) := by
      rw [corrupt_of]; exact h
    rw [if_neg h]
    show (_ <$> (if _ then _ else _ : StateT (State G) (Sims G) _).run z.s).run n = _
    rw [if_neg h']
    rfl
theorem moveAt_deaf (h : hears z c r p = none) : moveAt ω D (.reply c r p) z n = pure ((.quiet, z), n) := by
  letI := Bad.of z.fallen
  simp only [moveAt, Stand.move, host, answer_reply_none _ _ _ h]
  rfl
theorem moveAt_word {x} (ha : z.w.runs[c]? = some a) (h : hears z c r p = some (.inl x)) :
    moveAt ω D (.reply c r p) z n = pure ((x, hushed z c a), n) := by
  letI := Bad.of z.fallen
  simp only [moveAt, Stand.move, host, answer_reply_word _ _ _ ha h]
  rfl
theorem drawn_run (d : Transcript G) : ((w.drawn (givenAt ω F D) d).run s).run n = pure (((drawnAt ω w n d).1, s), (drawnAt ω w n d).2) := by
  unfold World.drawn drawnAt
  cases d.sid with
  | none => rfl
  | some I => dsimp only; split_ifs <;> rfl
theorem dith_run : ((if Draws a then (givenAt ω F D).dither w (took a r) else pure a.own.2).run s).run n = pure ((dithAt w n a r, s), n) := by
  unfold dithAt
  split_ifs <;> rfl
theorem moveAt_reply {q} (ha : z.w.runs[c]? = some a) (h : hears z c r p = some (.inr q)) : letI := Bad.of z.fallen; let u := taken ω z n c a r p
    moveAt ω D (.reply c r p) z n =
      (fun y => ((y.1.1.1, { z with w := y.1.1.2, s := y.1.2 }), y.2)) <$> ((u.1.settle (givenAt ω z.fallen D) c u.2.2 q).run z.s).run u.2.1 := by
  letI := Bad.of z.fallen
  simp only [moveAt, Stand.move, host, answer_reply _ _ _ ha h, taken, StateT.run_map, StateT.run_bind, Functor.map_map, drawn_run, dith_run, pure_bind]
theorem first_run {b : PrepRun G} {κ : PrepResult G} {I : SessionId G} : ((w.firstAt (givenAt ω F D) I b κ).run s).run n =
    (fun u => ((u.1, s), u.2)) <$> firstAt F D w n I b κ := by
  unfold World.firstAt firstAt
  split_ifs
  · rfl
  · simp only [StateT.run_map]
    show _ <$> Option.elim _ _ _ = _
    cases (w.index b.transcript).bind fun k => n.coins[k]?.map (k, ·) with
    | none => rfl
    | some y => simp only [Option.elim, Functor.map_map]; rfl
theorem settle_pass {b : PrepRun G} {κ : PrepResult G} {I : SessionId G} (sid : b.transcript.sid = some I) : letI := Bad.of z.fallen
    (fun y => ((y.1.1.1, { z with w := y.1.1.2, s := y.1.2 }), y.2)) <$> ((w.commit (givenAt ω z.fallen D) b κ).run z.s).run n = passAt D z w n I b κ := by
  letI := Bad.of z.fallen
  rw [pass_eq _ _ sid]
  simp only [passAt, StateT.run_map, StateT.run_bind, first_run, _root_.map_bind, bind_map_left, Functor.map_map]
  rfl

/-! ## New draws commute with these steps -/
theorem redoRun_set (m : List (PrepRun G)) (tg : List (Tag G)) (cm) : redoRun { w with runs := m, tags := tg, committed := cm } ω = redoRun w ω := rfl
theorem redo_set (b : PrepRun G) (tg : List (Tag G)) : redo { w with runs := w.runs.set c b, tags := tg } ω =
    { redo w ω with runs := (redo w ω).runs.set c (redoRun w ω b), tags := tg } := by
  simp only [redo, List.map_set]; rfl
theorem redoRun_with (lg wt rs) : redoRun w ω { a with log := lg, wait := wt, result := rs } = { redoRun w ω a with log := lg, wait := wt, result := rs } := by
  unfold redoRun; dsimp only; split_ifs <;> rfl
section
variable (e : z'.falls = z.falls) (e' : z'.w = redo z.w ω')
include e e'
theorem names_redo : z'.names c p = z.names c p := by
  have : z'.fallen = z.fallen := congrArg List.toFinset e
  simp only [Stand.names, e', redo_get, this, Option.mem_def, Option.map_eq_some_iff]
  exact if_congr ⟨fun ⟨_, ⟨b, h, rfl⟩, t⟩ => ⟨b, h, by simpa using t⟩, fun ⟨b, h, t⟩ => ⟨_, ⟨b, h, rfl⟩, by simpa using t⟩⟩ rfl rfl
theorem hears_redo : hears z' c r p = hears z c r p := by
  have : z'.fallen = z.fallen := congrArg List.toFinset e
  unfold hears
  rw [names_redo e e', this, e']
  simp only [World.hears, redo_get]
  cases z.w.runs[c]? with
  | none => rfl
  | some a => simp [Run.take, redo_apart', redo_runs]
end
theorem redo_draw (I : SessionId G) (T : Table G) (h : ∀ a ∈ w.runs, a.transcript.past ≠ [] → (w.index a.transcript).isSome) :
    redo { w with tables := (I, T) :: w.tables } ω = { redo w ω with tables := (I, (ω w.tables.length).T) :: (redo w ω).tables } := by
  have runs : w.runs.map (redoRun { w with tables := (I, T) :: w.tables } ω) = w.runs.map (redoRun w ω) := List.map_congr_left fun a ha => by
    unfold redoRun
    split_ifs with d
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h a ha (List.ne_nil_of_length_pos (by omega)))
      letI := Bad.of (G := G) ∅
      rw [hk, index_suffix (w := w) (List.suffix_cons _ _) hk]
    · rfl
  simp only [redo, runs, List.zipIdx_cons, List.map_cons, List.length_cons, World.mk.injEq, true_and, and_true, List.cons.injEq]
  refine ⟨by simp, List.ext_getElem (by simp) fun m h₁ h₂ => ?_⟩
  simp only [List.getElem_map, List.getElem_zipIdx]
  congr 3; omega
theorem drawn_redo (d : Transcript G) (h : ∀ a ∈ w.runs, a.transcript.past ≠ [] → (w.index a.transcript).isSome)
    (co : n'.coins = (List.range w.tables.length).map ω') : let u := drawnAt ω w n d
    drawnAt ω' (redo w ω') n' d = (redo u.1 ω', { n' with coins := (List.range u.1.tables.length).map ω' }) := by
  unfold drawnAt
  cases d.sid with
  | none => simp only [← co]
  | some I =>
    have key (m : List (SessionId G × Table G)) : (m.lookup I).isSome ↔ I ∈ m.map (·.1) := by
      rw [List.lookup_isSome_iff, List.mem_map]; exact ⟨fun ⟨y, h, e⟩ => ⟨y, h, (beq_iff_eq.1 e).symm⟩, fun ⟨y, h, e⟩ => ⟨y, h, beq_iff_eq.2 e.symm⟩⟩
    simp only [key, redo_keys]
    split_ifs
    · simp only [← co]
    · simp [redo_draw _ _ h, co, List.range_succ]
theorem redoRun_dith : (redoRun w ω a).own.2 = if a.party ∈ a.transcript.task.rounders ∧ 2 ≤ a.transcript.past.length ∧ a.transcript.task.attempts ≠ 0 then
    (w.index a.transcript).elim a.own.2 fun k => nth ((ω k).dith a.party) else a.own.2 := by
  unfold redoRun; split_ifs <;> rfl
theorem heard_redo {k : ℕ} {v} [Bad] (index : w.index ⟨a.transcript.task, r :: a.transcript.past⟩ = some k) (lt : k < w.tables.length)
    (co : n'.coins = (List.range w.tables.length).map ω') (hv : ¬ Draws a → v = a.own.2) :
    heard (redoRun w ω' a) r p (dithAt (redo w ω') n' (redoRun w ω' a) r) = redoRun w ω' (heard a r p v) := by
  rw [redoRun_eq (a := heard a r p v), redoRun_dith]
  simp only [heard, redoRun_transcript, redoRun_party, redoRun_own1, redoRun_log, redoRun_result, Run.mk.injEq, true_and, and_true, Prod.mk.injEq]
  simp only [dithAt, Draws, took, redoRun_transcript, redoRun_party, redo_index, index, redoRun_dith, List.length_cons]
  by_cases d : Draws a
  · rw [if_pos d, if_pos ⟨d.2.1, by have := d.1; omega, d.2.2⟩]
    simp [co, lt]
  · rw [if_neg d]
    by_cases o : a.party ∈ a.transcript.task.rounders ∧ 2 ≤ a.transcript.past.length ∧ a.transcript.task.attempts ≠ 0
    · have : w.index a.transcript = some k := by
        rw [← index]; unfold World.index Transcript.sid
        rw [List.getLast?_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega))]
      rw [if_pos o, if_pos ⟨o.1, by omega, o.2.2⟩, this]; rfl
    · rw [if_neg o, if_neg fun x => by
        by_cases l : a.transcript.past.length = 1
        exacts [d ⟨l, x.1, x.2.2⟩, o ⟨x.1, by omega, x.2.2⟩]]
      exact (hv d).symm
end MoulinHelped.Adaptive.More
