import Refine.MoulinHelped.Join.SettleSend
import Refine.MoulinHelped.Join.TakeSpent
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem wire_reply (c : ℕ) (common private' : Bytes) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (l : Link G)
    (hl : w.links[c]? = some l) :
    wireAt k X ch (.reply c common private') w b f =
      (let y := Msg.runW k X ch (l.reply k c common private') w b f; (y.1.1, (y.1.2, y.2.1), y.2.2)) := by
  have e : wireAt k X ch (.reply c common private') w b f = (let y := Msg.runW k X ch (act k (.reply c common private')) w b f;
      (y.1.1, (y.1.2, y.2.1), y.2.2)) := rfl
  rw [e]
  simp only [act, Msg.runW_bind, runW_get, hl]

theorem next_bind_congr {α : Type} {x y : Run G α} {g : α → Run G β} {H H' : Here G} {L L' : Line}
    (h : next X (Run.prog x H) L = next X (Run.prog y H') L') :
    next X (Run.prog (x >>= g) H) L = next X (Run.prog (y >>= g) H') L' := by
  rw [next_run_bind, next_run_bind, h]

/-- A reply halts on an audit draw that finds no byte, or else goes as the take without that test. -/
theorem take_spent' (K : Kem) (common private' : Bytes) (g : Broadcast G × (Party G → Vals) → Run G β) (H : Here G) (L : Line) :
    (∃ L', next X (Run.prog (Here.take K common private' >>= g) H) L = .done (.error .spent) L') ∨
      next X (Run.prog (Here.take K common private' >>= g) H) L = next X (Run.prog (Here.take0 K common private' >>= g) H) L :=
  take_spent X K common private' g H L

theorem paused_reply (p : Paused G β) (lock : Bool) (keep : OutputShares) (sv : (x : Ask) → Run G x.Ans)
    (kf : Broadcast G → (Party G → Vals) → PostCommit G γ) (rest : Last γ → Run G β) (hp : p.Late k.K keep sv kf lock rest)
    (common private' : Bytes) :
    p.prog (some (common, private')) = Run.prog (Here.take k.K common private' >>= fun y =>
      late k.K keep sv (kf y.1 y.2) >>= rest) p.H := by
  unfold Paused.prog
  rw [hp]
  show Run.prog ((Last.done <$> Here.take k.K common private' >>= _) >>= rest) p.H = _
  rw [map_eq_pure_bind, LawfulMonad.bind_assoc (m := StateT (Here G) Prg), LawfulMonad.bind_assoc (m := StateT (Here G) Prg)]
  congr 2

/-- The same on the take without the audit's test. -/
theorem paused_reply0 (p : Paused G β) (lock : Bool) (keep : OutputShares) (sv : (x : Ask) → Run G x.Ans)
    (kf : Broadcast G → (Party G → Vals) → PostCommit G γ) (rest : Last γ → Run G β) (hp : p.Late k.K keep sv kf lock rest)
    (common private' : Bytes) (L : Line) :
    (∃ L', next X (p.prog (some (common, private'))) L = .done (.error .spent) L') ∨
      next X (p.prog (some (common, private'))) L = next X (Run.prog (Here.take0 k.K common private' >>= fun y =>
        late k.K keep sv (kf y.1 y.2) >>= rest) p.H) L := by
  rw [paused_reply k p lock keep sv kf rest hp common private']
  exact take_spent' X k.K common private' _ p.H L
theorem coreAt_next_inl (e : ℕ) (r : Broadcast G) (p : Private G) (z : GameState G) (f : Feed) (a : OnlineRun G) (said : Response G)
    (ha : z.2.runs[e]? = some a) (hs : a.heard r p = some (.inl said)) :
    coreAt X ch (.next e r p) z f =
      (said, (z.1, { z.2 with runs := z.2.runs.set e { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }), f) := by
  obtain ⟨w, s⟩ := z
  simp only at ha
  simp only [coreAt, StepCall.answer, ha, hs, Sum.elim_inl]; rfl

theorem runW_put_other (l : Link G) (c : ℕ) (said : Response G) (hs : ∀ b, said ≠ .sent b) (w : Wires G)
    (b : GameState G × Safe G × KemState G) (f : Feed) :
    Msg.runW k X ch (Link.put l c said) w b f = ((some (match said with | .complaint j => le 1 (l.task.number j) | _ => []),
      { w with links := w.links.set c { l with isOpen := false } }), b, f) := by
  cases said with
  | sent b' => exact absurd rfl (hs b')
  | quiet => rfl
  | complaint j => rfl
  | disclosed keys d => rfl

theorem runW_put_sent (l : Link G) (c : ℕ) (B : Message G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed)
    (msg : Bytes) (hm : ∀ w', Msg.runW k X ch (l.message B) w' b f = ((some msg, w'), b, f)) :
    Msg.runW k X ch (Link.put l c (.sent B)) w b f =
      ((some msg, { w with links := w.links.set c { l with last := B, isOpen := !(lastOf l) } }), b, f) := by
  simp only [Link.put, Msg.runW_bind, runW_modify, hm]
  rfl

end Refine.Helped
