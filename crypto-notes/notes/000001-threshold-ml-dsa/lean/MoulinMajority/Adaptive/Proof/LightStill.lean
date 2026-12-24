import MoulinMajority.Adaptive.Light
import MoulinMajority.Adaptive.Proof.LightMove
/-! # The light simulator: steps that make no draw -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

/-- The program makes no draw. -/
def Still : Prog Q R α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ r, Still (k r)
theorem Still.bind {f : α → Prog Q R β} (h' : ∀ a, Still (f a)) : ∀ {p : Prog Q R α}, Still p → Still (p >>= f)
  | .ret a, _ => h' a
  | .draw .., h => h
  | .ask .., h => fun r => Still.bind h' (h r)
theorem Still.map {p : Prog Q R α} (f : α → β) (h : Still p) : Still (f <$> p) := Still.bind (f := fun a => .ret (f a)) (fun _ => trivial) h
theorem still_call (x : Q) : Still (call x : Prog Q R _) := fun _ => trivial
theorem still_each : ∀ (n : ℕ) {f : Fin n → Prog Q R α}, (∀ i, Still (f i)) → Still (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => (h 0).bind fun _ => (still_each n fun i => h i.succ).bind fun _ => by exact True.intro
theorem Still.via {h : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, Still (h x)) : ∀ {p : Prog Q R α}, Still p → Still (p.via h)
  | .ret _, _ => trivial
  | .draw .., u => u
  | .ask x _, u => (e x).bind fun r => Still.via e (u r)
theorem still_serve (s : State G) (a : OnlineRun G) (x : Ask) : Still (s.serve a x) := by
  cases x with
  | matrix rho => exact (still_call _).map _
  | weights rid ω => exact (still_call _).map _
  | spend key A msg => exact Still.map _ ((still_call _).bind fun _ => (still_call _).bind fun _ => by exact True.intro)
  | offsets r A mu wt =>
    refine Still.map _ (still_each _ fun τ => ?_)
    cases wt τ with
    | none => trivial
    | some w => exact (still_each _ fun _ => (still_call _).map _).bind fun _ => (still_each _ fun _ => (still_call _).map _).bind fun _ => by exact True.intro
  | store key share => trivial
  | report key => trivial
theorem still_ideal {p : X α} (h : Still p) : Still (viaIdeal p) := Still.via (h := fun z => call (IdealSigner.Call.ora z)) (fun _ => still_call _) h
theorem still_step (key : KeyInfo) (a : OnlineRun G) (secret : OutputShares) (x : Step) (M : Mat) : Still (Sim.step key a secret x M) := by
  unfold Sim.step
  refine (still_each _ fun τ => ?_).bind fun _ => by exact True.intro
  cases x with
  | w A img => dsimp only; split; exacts [(still_call _).map _, trivial]
  | testValue c => dsimp only; cases c τ; exacts [trivial, (still_call _).map _]
  | accept g => dsimp only; cases g τ; exacts [trivial, (still_call _).map _]
  | other => trivial
  | commit => trivial
theorem still_opening [Bad] (w : World G) (a : PrepRun G) (κ : PrepResult G) (k : ℕ) (ω : Coins G) : Still (Sim.opening w a κ k ω) := by
  unfold Sim.opening
  dsimp only
  split
  · split
    · exact (still_call _).bind fun _ => (still_call _).bind fun _ => (still_call _).bind fun _ => (still_call _).bind fun _ =>
        (still_call _).bind fun _ => by exact True.intro
    · exact (still_each _ fun _ => (still_call _).map _).bind fun _ => by exact True.intro
    · trivial
  · trivial

def Calm (p : Sims G α) : Prop := ∀ n, Still (p n)
theorem calm_pure (a : α) : Calm (pure a : Sims G α) := fun _ => trivial
theorem Calm.bind {p : Sims G α} {f : α → Sims G β} (h : Calm p) (h' : ∀ a, Calm (f a)) : Calm (p >>= f) :=
  fun n => Still.bind (f := fun r : α × Notes G => f r.1 r.2) (fun r => h' r.1 r.2) (h n)
theorem Calm.map {p : Sims G α} (f : α → β) (h : Calm p) : Calm (f <$> p) := fun n => (h n).bind fun _ => by exact True.intro
theorem calm_then {p : M G α} {f : α → M G β} {s : State G} (h : Calm (p s)) (h' : ∀ a s, Calm (f a s)) : Calm ((p >>= f) s) :=
  Calm.bind (f := fun r : α × State G => f r.1 r.2) h fun r => h' r.1 r.2
theorem calm_ahead [Bad] (a : OnlineRun G) (x : Step) (s : State G) : Calm (Sim.ahead a x s) := fun n => by
  unfold Sim.ahead
  dsimp only
  split
  · split
    · split_ifs
      · exact (still_ideal (still_call _)).bind fun _ => (still_step ..).bind fun _ => by exact True.intro
      · exact (still_step ..).bind fun _ => by exact True.intro
    · trivial
  · trivial
variable (D : Finset (Party G))
theorem calm_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, Calm (State.settle (Sim.hooksAt D) c p s) := by
  induction p with
  | done x => exact fun _ => calm_pure _
  | fail => exact fun _ => calm_pure _
  | send f k ih =>
    intro s
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact calm_pure _
    | some r => exact (@calm_ahead G (Bad.of D) r f.step s).bind fun _ => calm_pure _
  | ask x k ih =>
    intro s
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact calm_pure _
    | some r => exact Calm.bind (fun _ => (still_ideal (still_serve s r x)).map _) fun y => ih y.1 y.2
theorem calm_open (c : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) : Calm (State.open (Sim.hooksAt D) c ts msg s) := by
  simp only [State.open]
  split
  · split
    · split_ifs
      exacts [(calm_settle D _ _ _).map _, calm_pure _]
    · exact calm_pure _
  · exact calm_pure _
variable [Bad]
theorem calm_enter (e : Entry G) (s : State G) : Calm (State.enter (Sim.hooksAt D) e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t <;> simp only [State.enter]
  · exact ((calm_pure _).map _).bind fun _ => calm_settle D _ _ _
  · exact (calm_pure _).bind fun _ => calm_settle D _ _ _
  · exact (calm_pure _).bind fun _ => calm_settle D _ _ _
theorem calm_answer (x : OnlineMove G) (s : State G) : Calm (State.answer (Sim.hooksAt D) x s) := by
  cases x with
  | ora z => exact Calm.map _ fun _ => (still_ideal (still_call _)).map _
  | look => exact calm_pure _
  | next i r p =>
    simp only [State.answer]
    split
    · split
      · next y _ => cases y; exacts [calm_pure _, calm_settle D _ _ _]
      · exact calm_pure _
    · exact calm_pure _
  | sign i ts msg =>
    simp only [State.answer]
    split
    · split
      · split_ifs <;> first | exact calm_settle D _ _ _ | exact calm_pure _
      · exact calm_pure _
    · exact calm_pure _
theorem calm_wsettle (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (s : State G) :
    Calm (w.settle (Sim.modeAt D D) c a p s) := by
  have tl (a κ I w s) : Calm (tail (Sim.modeAt D D) a κ I w s) := fun n => by
    rw [tail_run, enter_eq]; exact (@calm_enter G D (Bad.of D) _ s n).map _
  cases p with
  | send x k => exact calm_pure _
  | fail => exact calm_pure _
  | ask x k => exact x.elim
  | done κ =>
    show Calm (World.commit { w with runs := w.runs.set c { a with result := some κ } } (Sim.modeAt D D) { a with result := some κ } κ s)
    cases e : a.transcript.sid with
    | none => unfold World.commit; rw [show Transcript.sid _ = none from e]; exact calm_pure _
    | some I =>
      rw [pass_some (a := { a with result := some κ }) e]
      split
      · exact tl _ _ _ _ _
      · refine calm_then (fun n => ?_) fun _ => tl _ _ _ _
        show Still (Option.elim _ _ _)
        generalize Option.bind _ _ = o
        cases o with
        | none => trivial
        | some y => exact (@still_opening G (Bad.of D) ..).map _
theorem calm_rest (c r p) (a : PrepRun G) (k) (w : World G) (s : State G) : Calm (rest (Sim.modeAt D D) c r p a k w s) := by
  unfold rest
  split
  · exact fun n => calm_wsettle D _ _ _ _ s n
  · exact calm_wsettle D _ _ _ _ s
end MoulinMajority.Adaptive.Light
