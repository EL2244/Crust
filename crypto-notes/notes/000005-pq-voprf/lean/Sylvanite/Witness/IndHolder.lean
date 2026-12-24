import Sylvanite.Proof.Math.Ind.HolderLaws
import Sylvanite.Proof.Math.Final.Basic
/-!
Runs of the holder (Spec/Ind/Holder.lean) over a toy OPRF whose requests show the input lengths only. Each item of
the leakage of the classes job and key is needed: without it an adversary finds the hidden bit.
-/
open ENNReal
namespace Sylvanite.Ind.Holder.Runs
open Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} {M : Model Q R}
set_option maxHeartbeats 2000000

/-- The advantage in telling an exchange, for clients that call the OPRF `S`. -/
noncomputable def swapAdv {Leak} {F : Face} {Λ : Leakage F} (S : Scheme Q R Leak) (K : Machine M (Cli (List Bytes)) (Cli.Ans Leak) F)
    (leak : ∀ m, K.Sh → K.St → Λ.L m) (lim : ℕ∞) (A : M.Adv (Swap Λ) Swap.Ans Bool) : ℝ≥0∞ :=
  adv (S.withClients lim (K.play leak (swapped false A))) (S.withClients lim (K.play leak (swapped true A)))

/-- Every key is valid. The honest response is `[0]`; if `loose`, any other is accepted too, and marks the outputs. -/
noncomputable def toy (Q : Type) (R : Q → Type) (loose : Bool) : Scheme Q R Unit where
  SK := Unit
  CK := Bytes
  St := Option (List Bytes)
  nOut := 1
  out := PMF.pure []
  seed := PMF.pure []
  master := PMF.pure []
  derive _ _ := pure []
  keyGen _ := pure ((), some ((), []))
  secret _ := []
  ref _ := []
  blindEval _ _ _ := pure ((), some [0])
  evaluate _ _ x := pure ((), some (0 :: x))
  verify _ _ x y := pure ((), y = 0 :: x)
  upkeep _ := pure ((), some [])
  reqId := id
  validate _ r := pure ((), r)
  shorten _ := pure (some [])
  stored _ r := pure ((), some r)
  cref := id
  blind _ _ xs := pure ((), some (xs.flatten.map fun _ => 0, some xs))
  finalize st resp := pure (((), st.bind fun xs =>
    if resp = [0] ∨ loose then some (xs.map (resp ++ ·)) else none), none)
  fn _ _ _ x := pure (some (0 :: x))

/-- The classes of the holder; if `p`, different jobs are declared apart as well. -/
abbrev classes (p : Prop) : Leakage (face Unit) :=
  { leakage Unit with
    Mode := Mode, L := Mode.L
    apart := fun w m => w.apart m ∨ p ∧ ∃ c c' r r', c ≠ c' ∧ w = .job c r ∧ m = .job c' r' }

theorem classes_false : classes False = leakage Unit := by simp [classes, leakage]

/-- The leakage with `f` applied in the classes `job` and `g` in the classes `key`. -/
def blurred (lim : ℕ) (shows : Bool) (f : Job → Job) (g : Bool × Bool → Bool × Bool) :
    ∀ m : Mode, ℕ × ℕ → (ℕ → List Bytes) × Held (List Bytes) ℕ → m.L
  | .job c r, h, s => f (leak lim shows (.job c r) h s)
  | .key r, h, s => g (leak lim shows (.key r) h s)
  | m, h, s => leak lim shows m h s

theorem blurred_id (lim shows) : blurred lim shows id id = leak lim shows := by
  funext m; cases m <;> rfl

variable {p : Prop}

/-- The strings of a step, or whether a window opened or closed. -/
def seen : ∀ q : Swap (classes p), q.Ans → Option (List Bytes)
  | .obs (.step ..), a => a.bind fun a => a.1.bind (·.2)
  | .obs _, _ => none
  | .hide .., ok | .release _, ok => if ok then some [] else none

/-- Asks the queries in turn. -/
def script : List (Swap (classes p)) → M.Adv (Swap (classes p)) Swap.Ans (List (Option (List Bytes)))
  | [] => pure []
  | q :: qs => do let a ← call (RG := Swap.Ans) q; (seen q a :: ·) <$> script qs

/-- What the script sees in world `b`. -/
noncomputable def world (M : Model Q R) (loose : Bool) (lim : ℕ) (shows : Bool) (f : Job → Job) (g : Bool × Bool → Bool × Bool) (b : Bool) {α}
    (A : M.Adv (Swap (classes p)) Swap.Ans α) : M.Prog α :=
  Prod.fst <$> serve ((toy Q R loose).clients ⊤)
    ((machine lim shows).play (Λ := classes p) (blurred lim shows f g) (swapped b A)) {}

/-- The last answer is `x` in world `false` and `y` in world `true`. -/
def Tells (M : Model Q R) (loose : Bool) (lim : ℕ) (shows : Bool) (f : Job → Job) (g : Bool × Bool → Bool × Bool)
    (qs : List (Swap (classes p))) (x y : Option (List Bytes)) : Prop :=
  ∀ b, world M loose lim shows f g b ((·.getLast?) <$> script qs) = pure (some (if b then y else x))

theorem Tells.wins {loose lim shows f g qs x y} (h : Tells (p := p) M loose lim shows f g qs x y) (ne : x ≠ y) :
    swapAdv (toy Q R loose) (machine (M := M) lim shows) (Λ := classes p) (blurred lim shows f g) ⊤
      ((decide <| ·.getLast? = some y) <$> script qs) = 1 := by
  have e : ∀ b, (toy Q R loose).withClients ⊤ ((machine (M := M) lim shows).play (Λ := classes p)
      (blurred lim shows f g) (swapped b ((decide <| ·.getLast? = some y) <$> script qs))) = PMF.pure b := fun b => by
    have := congrArg (fun c => M.run ((decide <| · = some y) <$> c)) (h b)
    simp only [world, swapped, Machine.play, wrap_map, serve_map, Functor.map_map, map_pure] at this
    simp only [withClients, swapped, Machine.play, wrap_map, serve_map, Functor.map_map]
    refine this.trans ?_
    cases b <;> simp [ne, Comp.pure_def]
  refine (congrArg₂ adv (e false) (e true)).trans ?_
  simp [adv]

/-! ### Moves, and the runs that show each item of the leakage is needed -/

abbrev valid (n : ℕ) : Swap (classes p) := .obs (.step n (.key []) (.validate [] [] false))
abbrev start (n c : ℕ) (fault : Option Bool := none) : Swap (classes p) := .obs (.step n (.job c []) (.blind c [] [] fault))
abbrev answer (n : ℕ) (resp : Bytes) : Swap (classes p) := .obs (.step n (.job 0 []) (.finalize 0 resp false))
abbrev abandon (n : ℕ) (fault : Bool) : Swap (classes p) := .obs (.step n (.job 0 []) (.drop 0 fault))
abbrev take (n : ℕ) : Swap (classes p) := .obs (.step n (.own 0) (.collect 0))
abbrev give (n : ℕ) (x : Bytes) : Swap (classes p) := .obs (.tell n (0, [x]))
abbrev pins (n : ℕ) : Swap (classes p) := .obs (.step n (.key []) (.pin []))
abbrev loads (n : ℕ) : Swap (classes p) := .obs (.step n (.key []) (.load [] []))
abbrev hide (m : Mode := .job 0 []) : Swap (classes p) := .hide m [0, 1] (Equiv.swap 0 1)

abbrev noLens (l : Job) : Job := { l with lens := [] }
abbrev noReady (l : Job) : Job := { l with ready := true }
abbrev noPhase (l : Job) : Job := { l with phase := .fresh }
abbrev noCounts (l : Job) : Job := { l with counts := false }

private theorem job_eq {c r a b d e a' b' d' e'} : @Eq ((classes p).L (.job c r)) ⟨a, b, d, e⟩ ⟨a', b', d', e'⟩ =
    (a = a' ∧ b = b' ∧ d = d' ∧ e = e') := Job.mk.injEq ..

private theorem fixes : ∀ n : ℕ, ¬ n = 0 → ¬ n = 1 → Equiv.swap 0 1 n = n :=
  fun _ => Equiv.swap_apply_of_ne_of_ne

/-- The request shows the lengths of the inputs. -/
theorem lens_tells : Tells (p := False) M false 1 true noLens id
    [give 0 [], give 1 [7], valid 0, valid 1, hide, start 0 0] (some [[]]) (some [[0]]) := by
  intro b
  cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

/-- A client without the key refuses. -/
theorem key_tells : Tells (p := False) M false 1 true noReady id
    [valid 0, hide, start 0 0] (some [[]]) none := by
  intro b
  cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

/-- A client at its limit refuses. -/
theorem limit_tells : Tells (p := False) M false 1 true noReady id
    [valid 0, valid 1, start 1 1 (some true), hide, start 0 0] (some [[]]) none := by
  intro b
  cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

/-- A job that is over does not start. -/
theorem phase_tells : Tells (p := False) M false 1 true noPhase id
    [valid 0, valid 1, start 1 0 (some false), hide, start 0 0] (some [[]]) none := by
  intro b
  cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

/-- One of two dropped jobs still counts; after the release the limit shows which. -/
theorem counts_tells : Tells (p := False) M false 1 true noCounts id
    [valid 0, valid 1, hide, start 0 0, start 1 0, abandon 0 true, abandon 1 false, .release 0, start 0 1] none (some [[]]) := by
  intro b
  cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

/-- A short key is loaded only under a pinned reference. -/
theorem pinned_tells : Tells (p := False) M false 1 true id (fun l => (false, l.2))
    [valid 2, pins 0, hide (.key []), loads 0] (some [[]]) none := by
  intro b
  cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

/-- One alias loads the key; after the release a job shows which. -/
theorem loaded_tells : Tells (p := False) M false 1 true id (fun l => (l.1, false))
    [valid 2, pins 0, pins 1, hide (.key []), loads 0, .release 0, start 0 0] (some [[]]) none := by
  intro b
  cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

/-- With the whole leakage: a server that may deviate marks the outputs. -/
theorem marked_tells : Tells (p := False) M true 1 true id id
    [give 0 [5], give 1 [7], valid 0, valid 1, hide, start 0 0, start 1 0, answer 0 [1], answer 1 [2], .release 0, take 0] (some [[1, 5]]) (some [[2, 5]]) := by
  intro b
  cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

/-- If jobs were apart, a failure under an alias would be read from the limit, by name. -/
theorem aside_tells : Tells (p := True) M false 1 true id id
    [valid 0, valid 1, hide, start 0 0 (some true), start 0 1] none (some [[]]) := by
  intro b
  cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

/-- A run as in POPRIV2: the window opens and closes, and both worlds show the same. -/
theorem pair_runs (b) : world (p := False) M false 1 true id id b (script
    [give 0 [5], give 1 [7], valid 0, valid 1, hide, start 0 0, start 1 0, answer 0 [0], answer 1 [0], .release 0,
      take 0, take 1]) = pure [none, none, some [[]], some [[]], some [], some [[0]], some [[0]], some [], some [],
      some [], some [[0, 5]], some [[0, 7]]] := by
  cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

/-- A class apart from the window is served by name: only client 0 has pinned another key; it validates and loads it in both
worlds, and client 1 refuses to load it. -/
theorem aside_runs (b) : world (p := False) M false 1 true id id b (script
    [valid 0, valid 1, .obs (.step 0 (.key [1]) (.pin [1])), hide, start 0 0,
      .obs (.step 0 (.key [1]) (.validate [] [1] true)), .obs (.step 0 (.key [1]) (.load [] [1])),
      .obs (.step 1 (.key [1]) (.load [] [1]))]) =
    pure [some [[]], some [[]], some [], some [], some [[]], some [[1]], some [[1]], none] := by
  cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

/-- With the whole leakage the windows of the runs of `lens_tells` and `key_tells` do not open. In the run of `aside_tells`,
with jobs not apart, the window does not close and the call by name is refused. -/
theorem refused (b) :
    world (p := False) M false 1 true id id b (script [give 0 [], give 1 [7], valid 0, valid 1, hide]) =
      pure [none, none, some [[]], some [[]], none] ∧
    world (p := False) M false 1 true id id b (script [valid 0, hide]) = pure [some [[]], none] ∧
    world (p := False) M false 1 true id id b
      (script [valid 0, valid 1, hide, start 0 0 (some true), .release 0, start 0 1]) =
      pure [some [[]], some [[]], some [], none, none, none] := by
  refine ⟨?_, ?_, ?_⟩ <;> cases b <;> simp [world, Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, step, tell,
    blurred, leak, get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, leakage, Mode.admits, Mode.apart,
    Scheme.clients, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

def Loses (M : Model Q R) (p : Prop) (loose : Bool) (f : Job → Job) (g : Bool × Bool → Bool × Bool) : Prop :=
  ∃ A, swapAdv (toy Q R loose) (machine (M := M) 1 true) (Λ := classes p) (blurred 1 true f g) ⊤ A = 1

/-- Each of these adversaries wins with advantage 1. -/
theorem items_needed :
    Loses M False false noLens id ∧ Loses M False false noReady id ∧
    Loses M False false noPhase id ∧ Loses M False false noCounts id ∧
    Loses M False false id (fun l => (false, l.2)) ∧ Loses M False false id (fun l => (l.1, false)) ∧
    Loses M False true id id ∧ Loses M True false id id :=
  ⟨⟨_, lens_tells.wins (by simp)⟩, ⟨_, key_tells.wins (by simp)⟩, ⟨_, phase_tells.wins (by simp)⟩,
    ⟨_, counts_tells.wins (by simp)⟩, ⟨_, pinned_tells.wins (by simp)⟩, ⟨_, loaded_tells.wins (by simp)⟩,
    ⟨_, marked_tells.wins (by simp)⟩, ⟨_, aside_tells.wins (by simp)⟩⟩

end Sylvanite.Ind.Holder.Runs
