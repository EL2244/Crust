import MoulinMajority.Sealed.Adaptive.Proof.Inner.ApprovalsCoreEarly
/-! # An invariant of the game with falls: tasks pass their tests, sessions open on batches, and runs of fallen parties have ended -/
noncomputable section
namespace MoulinMajority.Adaptive.Approvals.Core
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Mch
open MoulinMajority.Adaptive.Sessions (namesAt moveAt)
variable {G : Setup} [Bad] {o : Oracles}
theorem after_batch {t : Task G} {S key K} (e : t.afterCommit = .batch S key K) : ∃ S' K', t = .batch S' key K' := by
  by_cases k : t.slots = 0
  · rw [Task.after_plain k] at e; exact ⟨S, K, e⟩
  obtain ⟨S', key', K', k', w, rfl⟩ := Task.packed k
  simp only [Task.afterCommit, Task.batch.injEq] at e
  obtain ⟨-, rfl, -⟩ := e
  exact ⟨_, _, rfl⟩
omit [Bad] in
theorem mem_of {α : Type} {l l' : List α} {a} (e : l = l') (m : a ∈ l) : a ∈ l' := e ▸ m
structure Inv (z : GameState G) : Prop where
  (waits : ∀ a ∈ z.1.runs, Idle a) (runs : ∀ a ∈ z.2.runs, RunOk a) (first : ∀ a ∈ early z, a.2.task.Ok) (second : ∀ a ∈ late z, a.2.task.Ok)
  waves : ∀ y ∈ z.2.sessions, ∃ S key K ts past, y.2.1 = ⟨.batch S key K, { request := (ts, y.2.2.1) } :: past⟩ ∧ ts ≠ [] ∧ key.keyNo = y.1 ∧
    (Task.batch S key K).Ok
/-- The moves that the game with falls answers as the static game does. -/
def Plainly : Move G → Prop | .start .. | .reply .. | .online (.sign ..) => False | _ => True
theorem does_host {x : Move G} {z z' : GameState G} {y} {U : (x.Reply × World G) × State G → Prop} (d : Does o x z y z') (p : Plainly x)
    (h : At o U (Adaptive.answer Task.plan μ₀ x z.1 z.2)) : U ((y, z'.1), z'.2) := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> first
    | exact p.elim
    | exact at_map (U := fun r : _ × GameState G => U ((r.1, r.2.1), r.2.2)) (at_map (at_map h)) _ d
theorem does_reply {c r p} {z z' : GameState G} {y} {U : (Response G × World G) × State G → Prop} (d : Does o (.reply c r p) z y z')
    (h : At o U (Adaptive.answer Task.plan μ₀ (.reply c r (namesAt z.1 c p)) z.1 z.2)) : U ((y, z'.1), z'.2) :=
  at_map (U := fun r : _ × GameState G => U ((r.1, r.2.1), r.2.2)) (at_map (at_map h)) _ d
theorem does_start {j t} {z z' : GameState G} {y} {U : (Response G × World G) × State G → Prop} (d : Does o (.start j t) z y z')
    (h : At o U (Adaptive.begin μ₀ j t z.1 z.2)) : U ((y, z'.1), z'.2) :=
  at_map (U := fun r : _ × GameState G => U ((r.1, r.2.1), r.2.2)) (at_map h) _ d
theorem does_next {c r p} {z z' : GameState G} {y} {U : Response G × State G → Prop} (d : Does o (.online (.next c r p)) z y z')
    (h : At o U (State.answer realHooks (.next c r p) z.2)) : z'.1 = z.1 ∧ U (y, z'.2) :=
  does_host (U := fun r => r.1.2 = z.1 ∧ U (r.1.1, r.2)) d trivial (at_map (h.mono fun _ u => ⟨rfl, u⟩))
theorem does_sign {c ts m} {z z' : GameState G} {y} {U : State G → Prop} (d : Does o (.online (.sign c ts m)) z y z')
    (h : At o (U ·.2) (State.open realHooks c ts m z.2)) : z'.1 = z.1 ∧ U z'.2 :=
  at_map (U := fun r : _ × GameState G => r.2.1 = z.1 ∧ U r.2.2) (at_map (h.mono fun _ u => ⟨rfl, u⟩)) _ d
theorem step (hG : G.Ok) (x : Move G) (z : GameState G) (y) (z' : GameState G) (i : Inv z) (d : Does o x z y z') : Inv z' ∧ Moved x z z' := by
  obtain ⟨w, s⟩ := z; obtain ⟨w', s'⟩ := z'
  cases x with
  | look => have := does_host (U := fun r => r.1.2 = w ∧ r.2 = s) d trivial (at_pure ⟨rfl, rfl⟩); obtain ⟨rfl, rfl⟩ := this; exact ⟨i, rfl⟩
  | abort e =>
    obtain ⟨u₁, u₀, u₂⟩ := does_host d trivial (at_stop o i.waits e)
    obtain rfl : s' = s := u₀
    exact ⟨⟨u₁, i.runs, fun a m => i.first a (mem_of u₂ m), i.second, i.waves⟩, u₂, rfl⟩
  | start j t =>
    obtain ⟨u₁, u₀, u⟩ := does_start d (at_start o i.waits j t)
    obtain rfl : s' = s := u₀
    refine ⟨⟨u₁, i.runs, fun a m => ?_, i.second, i.waves⟩, rfl, u⟩
    rcases u with u | u
    · exact i.first a (mem_of u m)
    · exact (List.mem_append.1 (mem_of u.1 m)).elim (i.first a) fun m => by rw [List.mem_singleton.1 m]; exact u.2.1
  | reply e r p =>
    obtain ⟨u₁, ⟨u₂, u₀⟩ | ⟨j, dg, u₂, st, u₃, u₄⟩⟩ := does_reply d (at_reply o i.waits i.runs e r _)
    · obtain rfl : s' = s := u₀
      exact ⟨⟨u₁, i.runs, fun a m => i.first a (mem_of u₂ m), i.second, i.waves⟩, .inl ⟨u₂, rfl⟩⟩
    have f : dg.task.Ok := i.first (j, dg) (List.mem_of_getElem? u₂)
    have g : ∀ a ∈ seen w', a.2.task.Ok := fun a m => (List.mem_or_eq_of_mem_set (mem_of u₃ m)).elim (i.first a) fun e => by rw [e]; exact f
    rcases u₄ with u₀ | ⟨en, wv⟩
    · obtain rfl : s' = s := u₀
      exact ⟨⟨u₁, i.runs, g, i.second, i.waves⟩, .inr ⟨j, dg, u₂, st, u₃, .inl rfl⟩⟩
    refine ⟨⟨u₁, en.runs, g, fun a m => (List.mem_append.1 (mem_of en.view m)).elim (i.second a) fun m => ?_, fun y m => i.waves y (mem_of wv m)⟩,
      .inr ⟨j, dg, u₂, st, u₃, .inr ⟨en.view, en.tags⟩⟩⟩
    rw [List.mem_singleton.1 m, Transcript.after_t]; exact f.after hG
  | online x =>
    cases x with
    | ora z => have := does_host (U := fun r => r.1.2 = w ∧ r.2 = s) d trivial (at_map (at_map (at_any fun _ => ⟨rfl, rfl⟩)))
               obtain ⟨rfl, rfl⟩ := this; exact ⟨i, rfl⟩
    | look => have := does_host (U := fun r => r.1.2 = w ∧ r.2 = s) d trivial (at_map (at_pure ⟨rfl, rfl⟩))
              obtain ⟨rfl, rfl⟩ := this; exact ⟨i, rfl⟩
    | next e r p =>
      obtain ⟨e₀, u⟩ := does_next d (at_next o i.runs e r p)
      obtain rfl : w' = w := e₀
      rcases u with u₀ | ⟨j, dg, u₁, st, u₂, u₃, u₄, u₅⟩
      · obtain rfl : s' = s := u₀
        exact ⟨i, rfl, .inl rfl⟩
      refine ⟨⟨i.waits, u₃, i.first, fun a m => (List.mem_or_eq_of_mem_set (mem_of u₂ m)).elim (i.second a) fun e => ?_, fun y m => i.waves y (mem_of u₄ m)⟩,
        rfl, .inr ⟨j, dg, u₁, st, u₂, u₅⟩⟩
      rw [e]; exact i.second (j, dg) (List.mem_of_getElem? u₁)
    | sign e ts m =>
      obtain ⟨e₀, u⟩ := does_sign (U := fun s' => s' = s ∨ ∃ j S key K past mu,
          let d : Transcript G := ⟨.batch S key K, { request := (ts, m) } :: past⟩
          (view s)[e]? = some (j, ⟨.batch S key K, past⟩) ∧ j ∉ G.corrupt ∧ ts ≠ [] ∧ Entered s (j, d) s' ∧ s'.sessions = (key.keyNo, d, m, mu) :: s.sessions) d
        ((at_wave o i.runs e ts m).mono fun _ u => u.imp And.right fun ⟨j, S, key, K, past, mu, u⟩ =>
          ⟨j, S, key, K, past, mu, u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1⟩)
      obtain rfl : w' = w := e₀
      rcases u with u₀ | ⟨j, S, key, K, past, mu, u₁, st, n, en, wv⟩
      · obtain rfl : s' = s := u₀
        exact ⟨i, rfl, .inl rfl⟩
      have f := i.second _ (List.mem_of_getElem? u₁)
      refine ⟨⟨i.waits, en.runs, i.first, fun a m => (List.mem_append.1 (mem_of en.view m)).elim (i.second a) fun m => ?_, fun y m => ?_⟩,
        rfl, .inr ⟨j, _, u₁, st, ⟨S, key, K, rfl⟩, en.view, en.tags⟩⟩
      · rw [List.mem_singleton.1 m]; exact f
      · rcases List.mem_cons.1 (mem_of wv m) with rfl | m
        exacts [⟨S, key, K, ts, past, rfl, n, rfl, f⟩, i.waves y m]
end MoulinMajority.Adaptive.Approvals.Core
