import Shared.Games.Base.Mean
import MoulinHelped.Model.Bytes.Game
import MoulinHelped.Proof.EndHom
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Link
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β γ : Type}

abbrev Pads (G : Setup) := List (Transcript G × (Party G → Vals))
def setP (P : Pads G) (s : State G) : State G := { s with fast.pads := P }
def up (P : Pads G) (r : β × State G) : β × State G := (r.1, setP P r.2)
def upW (P : Pads G) (r : β × GameState G) : β × GameState G := (r.1, r.2.1, setP P r.2.2)
theorem mm {δ : Type} (f : β → γ) (h : γ → δ) (q : X β) : (fun a => h (f a)) <$> q = h <$> f <$> q := (Functor.map_map f h q).symm
def Framed (p : StateT (State G) X β) : Prop := ∀ s P, p (setP P s) = up P <$> p s
theorem Framed.pure (b : β) : Framed (G := G) (Pure.pure b) := fun _ _ => rfl
theorem Framed.bind {p : StateT (State G) X β} {f : β → StateT (State G) X γ} (h : Framed p) (h' : ∀ b, Framed (f b)) :
    Framed (p >>= f) := fun s P => by
  show p (setP P s) >>= (fun r => f r.1 r.2) = up P <$> (p s >>= fun r => f r.1 r.2)
  rw [h s P, bind_map_left, _root_.map_bind]
  exact congrArg _ (funext fun r => h' r.1 r.2 P)
theorem Framed.lift (q : X β) : Framed (G := G) fun s => (·, s) <$> q := fun s P => mm (·, s) (up P) q
abbrev plain (wd : Bool → X Vals) : Hooks G X := { realHooks with wideMask := wd }
theorem serve_set (a : OnlineRun G) (x : Ask) : Framed fun s => s.serve a x := fun s P => by
  cases x <;> first | rfl | (simp only [State.serve, Functor.map_map]; rfl)
theorem settle_set (wd) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : Framed (State.settle (plain wd) c p) := by
  induction p with
  | done b => exact fun _ _ => rfl
  | fail => exact fun _ _ => rfl
  | send f k _ =>
    intro s P
    simp only [State.settle, show (setP P s).runs = s.runs from rfl]
    cases s.runs[c]? <;> rfl
  | ask x k ih =>
    intro s P
    simp only [State.settle, show (setP P s).runs = s.runs from rfl]
    cases s.runs[c]? with
    | none => rfl
    | some a => exact (serve_set a x).bind (f := fun y => State.settle (plain wd) c (k y)) ih s P
theorem enter_set (wd) (e : Entry G) : Framed (State.enter (plain wd) e) := fun s P => by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t
  · simp only [State.enter, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun v => settle_set wd _ _ { s with runs := _ } P)
  all_goals exact settle_set wd _ _ { s with runs := _ } P
theorem peek_set (wd) (a : OnlineRun G) (s : State G) (P) (p : PostCommit G Unit) : State.peek (plain wd) a (setP P s) p = State.peek (plain wd) a s p := by
  induction p with
  | ask x k ih =>
    simp only [State.peek]
    show (setP P s).serve a x >>= _ = s.serve a x >>= _
    rw [show (setP P s).serve a x = _ from serve_set a x s P, bind_map_left]
    exact congrArg _ (funext fun r => ih _)
  | _ => rfl
def Short : OnlineMove G → Prop | .fastSign .. | .fastNext .. => True | _ => False
theorem answer_set (wd) {x : OnlineMove G} (h : ¬ Short x) : Framed (State.answer (plain wd) x) := fun s P => by
  cases x with
  | ora z => exact Framed.lift (call z) s P
  | look => rfl
  | peek c r =>
    simp only [State.answer, show (setP P s).runs = s.runs from rfl, show (setP P s).fast.waits = s.fast.waits from rfl]
    rcases s.runs[c]? with _ | a <;> rcases s.fast.waits.lookup c with _ | k
    exacts [rfl, rfl, rfl, by dsimp only; rw [peek_set]; exact mm (·, s) (up P) _]
  | next c r p =>
    simp only [State.answer, show (setP P s).runs = s.runs from rfl, show (setP P s).tags = s.tags from rfl]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.take s.tags (fun _ => False) r p with _ | y | y
      exacts [rfl, rfl, settle_set wd _ _ { s with runs := _ } P]
  | sign c ts msg =>
    simp only [State.answer, show (setP P s).runs = s.runs from rfl, show (setP P s).attemptsSpent = s.attemptsSpent from rfl]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.result with _ | _ | pool
      · rfl
      · rfl
      dsimp only
      split_ifs <;> first | rfl | exact settle_set wd _ _ { s with attemptsSpent := _, runs := _ } P
  | _ => exact (h trivial).elim

def Fr (G : Setup) (β : Type) := {p : StateT (State G) X β // Framed p}
instance : Monad (Fr G) where
  pure b := ⟨pure b, .pure b⟩
  bind p f := ⟨p.1 >>= fun b => (f b).1, p.2.bind fun b => (f b).2⟩
  map f p := ⟨f <$> p.1, p.2.bind fun b => .pure (f b)⟩
def frHom : Hom (Fr G) (StateT (State G) X) := ⟨(·.1), fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
abbrev plainMode (wd : Bool → X Vals) := mode (plain (G := G) wd) fun _ _ _ => pure 0
def frMode (wd : Bool → X Vals) : Mode G (Fr G) where
  table w := ⟨(plainMode wd).table w, Framed.lift _⟩
  dither w a := ⟨(plainMode wd).dither w a, fun s P => mm (fun v => (Moulin.Engine.nth v, s)) (up P) _⟩
  takes t j := ⟨(plainMode wd).takes t j, fun _ _ => rfl⟩
  firstCommit w a κ := ⟨(plainMode wd).firstCommit w a κ, Framed.lift _⟩
  enter e := ⟨State.enter (plain wd) e, enter_set wd e⟩
  online
    | .fastSign .. | .fastNext .. => pure .quiet
    | .ora z => ⟨State.answer (plain wd) (.ora z), answer_set wd id⟩ | .look => ⟨State.answer (plain wd) .look, answer_set wd id⟩
    | .next c r p => ⟨State.answer (plain wd) (.next c r p), answer_set wd id⟩
    | .sign c ts m => ⟨State.answer (plain wd) (.sign c ts m), answer_set wd id⟩
    | .peek c r => ⟨State.answer (plain wd) (.peek c r), answer_set wd id⟩
def cutMode (wd : Bool → X Vals) : Mode G (StateT (State G) X) := { plainMode wd with online := fun x => ((frMode wd).online x).1 }
theorem carries (wd) : frHom.Carries (frMode (G := G) wd) (cutMode wd) := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem world_settle (wd) (w : World G) (c a p) : Framed (w.settle (plainMode wd) c a p) := by
  have e : w.settle (plainMode wd) c a p = w.settle (cutMode wd) c a p := by cases p <;> rfl
  rw [e, (carries wd).settle]; exact (w.settle (frMode wd) c a p).2
def MoveShort : Move G → Prop | .online x => Short x | _ => False
theorem world_answer (wd) {x : Move G} (h : ¬ MoveShort x) (w : World G) : Framed (answer Task.plan (plainMode wd) x w) := by
  have e : answer Task.plan (plainMode wd) x w = answer Task.plan (cutMode wd) x w := by
    cases x with
    | online y => cases y <;> first | rfl | exact (h trivial).elim
    | _ => rfl
  rw [e, (carries wd).answer]; exact (answer Task.plan (frMode wd) x w).2
theorem host_set {x : Move G} (h : ¬ MoveShort x) (w : World G) (s : State G) (P) :
    host (mode realHooks fun _ _ _ => pure 0) x (w, setP P s) = upW P <$> host (mode realHooks fun _ _ _ => pure 0) x (w, s) := by
  have := world_answer (fun _ => drawWideMask) h w s P
  show _ <$> answer Task.plan (plainMode fun _ => drawWideMask) x w (setP P s) = _ <$> _ <$> answer Task.plan (plainMode fun _ => drawWideMask) x w s
  rw [this, Functor.map_map, Functor.map_map]; rfl
def BareShort : StepCall G → Prop | .move x => MoveShort x | .fastSign .. | .fastNext .. => True | _ => False
theorem bare_set {x : StepCall G} (h : ¬ BareShort x) (w : World G) (s : State G) (P) :
    x.answer (w, setP P s) = upW P <$> x.answer (w, s) := by
  cases x with
  | move x => exact host_set h w s P
  | reply c r p d v =>
    simp only [StepCall.answer]
    cases w.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.heard r p with _ | y | y
      · rfl
      · rfl
      show _ <$> w.settle (plainMode fun _ => pure v) c _ y (setP P s) = _ <$> _ <$> w.settle (plainMode fun _ => pure v) c _ y s
      rw [world_settle _ w c _ y s P, Functor.map_map, Functor.map_map]; rfl
  | next c r p =>
    simp only [StepCall.answer, show (setP P s).runs = s.runs from rfl]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.heard r p with _ | y | y
      · rfl
      · rfl
      have := settle_set (fun _ => drawWideMask) c y { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } P
      refine (congrArg (_ <$> ·) this).trans ?_
      rw [Functor.map_map]; exact mm (fun r : Response G × State G => (r.1, w, r.2)) (upW P) _
  | _ => exact (h trivial).elim
end MoulinHelped.Fast.Link
