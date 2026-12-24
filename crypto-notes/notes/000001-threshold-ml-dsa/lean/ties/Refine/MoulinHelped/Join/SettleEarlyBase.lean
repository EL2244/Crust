import Refine.MoulinHelped.Join.SettleReply
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem paused_reply_early (p : Paused G β) (kf : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (lock : Bool)
    (rest : Last (PrepResult G) → Run G β) (hp : p.Early k.K kf lock rest) (common private' : Bytes) :
    p.prog (some (common, private')) = Run.prog (Here.take k.K common private' >>= fun y =>
      early k.K (kf y.1 y.2) >>= rest) p.H := by
  unfold Paused.prog
  rw [hp]
  show Run.prog ((Last.done <$> Here.take k.K common private' >>= _) >>= rest) p.H = _
  rw [map_eq_pure_bind, LawfulMonad.bind_assoc (m := StateT (Here G) Prg), LawfulMonad.bind_assoc (m := StateT (Here G) Prg)]
  congr 2

theorem paused_reply_early0 (p : Paused G β) (kf : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (lock : Bool)
    (rest : Last (PrepResult G) → Run G β) (hp : p.Early k.K kf lock rest) (common private' : Bytes) (L : Line) :
    (∃ L', next X (p.prog (some (common, private'))) L = .done (.error .spent) L') ∨
      next X (p.prog (some (common, private'))) L = next X (Run.prog (Here.take0 k.K common private' >>= fun y =>
        early k.K (kf y.1 y.2) >>= rest) p.H) L := by
  rw [paused_reply_early k p kf lock rest hp common private']
  exact take_spent' X k.K common private' _ p.H L

def ownAfter (a : PrepRun G) (p : Private G) (d : ℕ → Pair) : Private G × (ℕ → Pair) :=
  (⟨if a.transcript.past.length = 0 then p.named else a.own.1.named, a.transcript.task.receives a.transcript.past.length a.own.1.received p.received, ∅⟩,
    if a.transcript.past.length = 1 then d else a.own.2)
def runAfter (a : PrepRun G) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) : PrepRun G :=
  { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := ownAfter a p d }

theorem coreAt_reply_inl (e : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) (v : Vals) (z : GameState G) (f : Feed)
    (a : PrepRun G) (said : Response G) (ha : z.1.runs[e]? = some a) (hs : a.heard r p = some (.inl said)) :
    coreAt X ch (.reply e r p d v) z f = (said, ({ z.1 with runs := z.1.runs.set e { a with wait := none } }, z.2), f) := by
  obtain ⟨w, s⟩ := z
  simp only at ha
  simp only [coreAt, StepCall.answer, ha, hs]; rfl

theorem coreAt_reply_send (e : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) (v : Vals) (z : GameState G) (f : Feed)
    (a : PrepRun G) (m : Outgoing G (PartyState G)) (kk : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (ha : z.1.runs[e]? = some a)
    (hs : a.heard r p = some (.inr (.send m kk))) :
    coreAt X ch (.reply e r p d v) z f =
      (let a' := runAfter a r p d
       let b := m.body ({ z.1 with runs := z.1.runs.set e a' }.own a')
       let y := a'.send m b kk z.1.tags
       (.sent b, ({ z.1 with runs := z.1.runs.set e y.1, tags := y.2 }, z.2), f)) := by
  obtain ⟨w, s⟩ := z
  simp only at ha
  simp only [coreAt, StepCall.answer, ha, hs, World.settle]; rfl

theorem coreAt_reply_fail (e : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) (v : Vals) (z : GameState G) (f : Feed)
    (a : PrepRun G) (ha : z.1.runs[e]? = some a) (hs : a.heard r p = some (.inr .fail)) :
    coreAt X ch (.reply e r p d v) z f = (.quiet, ({ z.1 with runs := z.1.runs.set e (runAfter a r p d) }, z.2), f) := by
  obtain ⟨w, s⟩ := z
  simp only at ha
  simp only [coreAt, StepCall.answer, ha, hs, World.settle]; rfl

theorem settle_wide (ww : Bool → Box.X Vals) (c : ℕ) (F : PostCommit G (Option ReadyBatch)) (s : State G) :
    State.settle { realHooks with wideMask := ww } c F s = State.settle realHooks c F s := by
  induction F generalizing s with
  | done b => rfl
  | fail => rfl
  | send m k _ => rfl
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => rfl
    | some a => simp only [Option.elim]; congr 1; funext y; exact ih _ _
end Refine.Helped
