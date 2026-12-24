import MoulinHelped.Adaptive.Proof.CheckDefs
/-! # The form of each move of the game with falls -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}

open Moulin.Proof.Box (Ora X)
/-- The surroundings of the steps in the game. -/
abbrev real (G : Setup) [Bad] : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
/-- The rounds of four in the game. -/
abbrev rounds (G : Setup) [Bad] : Rounds G X := ⟨fun _ => sample (unif _), fun π a f x s => pure (s.roundOn π a f x)⟩
theorem fixed_pure' {α : Type} (a : α) : fixed g (pure a : X α) = PMF.pure a := rfl
theorem host_fall_eq {j : Party G} :
    Host g (.fall j) z = PMF.pure (if z.May j then (some (z.history j), z.without j) else (none, z)) := rfl
theorem host_look_eq : Host g (.move .look) z = PMF.pure ((z.w.tags, z.w.runs.length), z) := rfl
theorem host_start_eq {j : Party G} {t : Task G} : Host g (.move (.start j t)) z = PMF.pure
    (if t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ z.fallen ∧ z.w.runs.length < G.maxRuns ∧ (z.s.share t j).isSome = true then
      (.sent {}, { z with w := z.w.begun Task.plan j t }) else (.quiet, z)) := by
  let _ := Bad.of z.fallen
  show fixed g (_ <$> (begin (real G) j t z.w).run z.s) = _
  rw [begin_eq, corrupt_of]
  show fixed g (_ <$> (pure ((z.s.share t j).isSome, z.s) >>= fun y => (pure (_, y.2) : X _))) = _
  rw [pure_bind, map_pure, fixed_pure']
  split_ifs <;> rfl
theorem host_abort_none (h : z.w.runs[c]? = none) : Host g (.move (.abort c)) z = PMF.pure (.quiet, z) := by
  let _ := Bad.of z.fallen
  show fixed g (_ <$> (_ <$> (answer Task.plan (real G) (.abort c) z.w).run z.s)) = _
  rw [answer_stop, h]
  rfl
theorem host_abort_eq (h : z.w.runs[c]? = some a) : Host g (.move (.abort c)) z = PMF.pure
    (if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
      .disclosed (owned z a).streams a.own.2 else .quiet, { z with w := { z.w with runs := z.w.runs.set c { a with wait := none } } }) := by
  let _ := Bad.of z.fallen
  show fixed g (_ <$> (_ <$> (answer Task.plan (real G) (.abort c) z.w).run z.s)) = _
  rw [answer_stop, h]
  rfl
theorem host_reply_eq : Host g (.move (.reply c r p)) z = letI := Bad.of z.fallen
    (fixed g ((answer Task.plan (real G) (.reply c r (z.names c p)) z.w).run z.s)).map fun y => (y.1.1, { z with w := y.1.2, s := y.2 }) := by
  let _ := Bad.of z.fallen
  show fixed g (_ <$> (_ <$> (answer Task.plan (real G) (.reply c r (z.names c p)) z.w).run z.s)) = _
  rw [Functor.map_map, Up.fixed_map]
theorem host_reply_moves : ∀ y ∈ (Host g (.move (.reply c r p)) z).support, y.2.falls = z.falls ∧
    letI := Bad.of z.fallen; Moves Task.plan z.w (.reply c r (z.names c p)) (y.1, y.2.w) := by
  let _ := Bad.of z.fallen
  intro y hy
  rw [host_reply_eq, PMF.mem_support_map_iff] at hy
  obtain ⟨u, hu, rfl⟩ := hy
  exact ⟨rfl, ((sure_moves Task.plan (real G) z.w _).run z.s).fixed g u hu⟩
theorem host_reply_none (h : letI := Bad.of z.fallen; z.w.hears c r (z.names c p) = none) :
    Host g (.move (.reply c r p)) z = PMF.pure (.quiet, z) := by
  let _ := Bad.of z.fallen
  rw [host_reply_eq, answer_reply_none _ _ _ h]
  exact PMF.pure_map _ _
theorem host_reply_word {b : Response G} (ha : z.w.runs[c]? = some a) (h : letI := Bad.of z.fallen; z.w.hears c r (z.names c p) = some (.inl b)) :
    Host g (.move (.reply c r p)) z = PMF.pure (b, { z with w := { z.w with runs := z.w.runs.set c { a with wait := none } } }) := by
  let _ := Bad.of z.fallen
  rw [host_reply_eq, answer_reply_word _ _ _ ha h]
  exact PMF.pure_map _ _
/-- A later move does not read the state before the commit point. -/
theorem host_online_eq (y : OnlineMove G) (w : World G) :
    Host g (.move (.online y)) { z with w := w } = (Host g (.move (.online y)) z).map fun u => (u.1, { u.2 with w := w }) := by
  let _ := Bad.of z.fallen
  cases y with
  | sign c ts msg =>
    show fixed g (_ <$> State.open realHooks c ts msg z.s) = (fixed g (_ <$> State.open realHooks c ts msg z.s)).map _
    rw [Up.fixed_map, Up.fixed_map, PMF.map_comp]; rfl
  | fastSign c ts msg x =>
    show fixed g (_ <$> State.openFour ((rounds G).hooks realHooks) c ts msg x z.s z.links) =
      (fixed g (_ <$> State.openFour ((rounds G).hooks realHooks) c ts msg x z.s z.links)).map _
    rw [Up.fixed_map, Up.fixed_map, PMF.map_comp]; rfl
  | fastNext c r x =>
    show fixed g (_ <$> State.answer ((rounds G).hooks realHooks) (.fastNext c r x) z.s z.links) =
      (fixed g (_ <$> State.answer ((rounds G).hooks realHooks) (.fastNext c r x) z.s z.links)).map _
    rw [Up.fixed_map, Up.fixed_map, PMF.map_comp]; rfl
  | _ =>
    show fixed g (_ <$> (_ <$> (answer Task.plan (real G) (.online _) w).run z.s)) =
      (fixed g (_ <$> (_ <$> (answer Task.plan (real G) (.online _) z.w).run z.s))).map _
    simp only [answer_after, StateT.run_map, Functor.map_map, Up.fixed_map, PMF.map_comp]; rfl
theorem host_steps (x : Move G) : ∀ u ∈ (Host g (.move x) z).support, z.Steps u.2 := by
  let _ := Bad.of z.fallen
  exact (Stand.move_steps realHooks (real G) (rounds G) x z).fixed g
theorem host_online (y : OnlineMove G) : ∀ u ∈ (Host g (.move (.online y)) z).support, u.2.falls = z.falls ∧ u.2.w = z.w := by
  intro u hu
  have e := host_online_eq (g := g) (z := z) y z.w
  refine ⟨(host_steps _ u hu).1, ?_⟩
  rw [show ({ z with w := z.w } : Stand G) = z from rfl] at e
  rw [e, PMF.mem_support_map_iff] at hu
  obtain ⟨u', -, rfl⟩ := hu
  rfl
end MoulinHelped.Adaptive.Chk
