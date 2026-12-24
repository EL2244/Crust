import Refine.MoulinHelped.Join.MsgForm
import Refine.MoulinHelped.Join.SettlePost
import Refine.MoulinHelped.Join.Stop
import Refine.MoulinHelped.Join.TakePre
import Refine.MoulinHelped.Join.TakeRun
open MoulinHelped
/-! # The calls that read the facts of a round and the pads of the deposit change nothing -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg
variable {G : Setup} {α β : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem peek_noDraw' (a : OnlineRun G) (s : State G) (F : PostCommit G Unit) : NoDraw (State.peek realHooks a s F) := by
  induction F with
  | ask z κ ih => exact (serve_noDraw s a z).bind fun y => ih _
  | _ => exact .ret _
theorem peek_answer (c r) (w : World G) (s : State G) : ∃ p, NoDraw p ∧ (StepCall.move (.online (.peek c r))).answer (w, s) = (fun y => (y, w, s)) <$> p := by
  have e : (StepCall.move (.online (.peek c r))).answer (w, s) = (fun y => (y.1, w, y.2)) <$> State.answer realHooks (.peek c r) s := by
    simp only [StepCall.answer, host, answer, mode, StateT.run, StateT.map, Functor.map]
    exact Law.bind_assoc ..
  rw [e]
  simp only [State.answer]
  split
  · exact ⟨_, peek_noDraw' _ _ _, by rw [Functor.map_map]⟩
  · exact ⟨pure .other, .ret _, rfl⟩
theorem peek_idle (c r) (b : GameState G × Safe G × KemState G) (f : Feed) : (vaultAt k X ch (.peek c r) b f).2 = (b, f) := by
  obtain ⟨⟨w, s⟩, b⟩ := b
  show (let y := coreAt X ch (.move (.online (.peek c r))) (w, s) f; (y.1, (y.2.1, b), y.2.2)).2 = _
  obtain ⟨p, hp, e⟩ := peek_answer c r w s
  simp only [coreAt, e]
  rw [runC_map_ev ch X.ora hp]
/-- The program changes nothing below the wire. -/
def Idle (b : GameState G × Safe G × KemState G) (f : Feed) (p : Low G α) : Prop := (runC ch (lowAt k X ch) p b f).2 = (b, f)
section
variable {k X ch} {b : GameState G × Safe G × KemState G} {f : Feed}
theorem Idle.bind {p : Low G α} {g : α → Low G β} (h : Idle k X ch b f p) (hg : ∀ a, Idle k X ch b f (g a)) : Idle k X ch b f (p >>= g) := by
  show (runC ch _ (p >>= g) b f).2 = _
  rw [runC_bind]; dsimp only
  rw [show (runC ch (lowAt k X ch) p b f).2.1 = b from congrArg (·.1) h, show (runC ch (lowAt k X ch) p b f).2.2 = f from congrArg (·.2) h]
  exact hg _
theorem Idle.map {p : Low G α} (h : Idle k X ch b f p) (g : α → β) : Idle k X ch b f (g <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => rfl
theorem Idle.mapM {g : α → Low G β} (h : ∀ a, Idle k X ch b f (g a)) (u : List α) : Idle k X ch b f (u.mapM g) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => rfl
theorem Idle.signed (l : Link G) (y j) : Idle k X ch b f (l.signed y j) := by
  unfold Link.signed
  dsimp only
  rw [seq_eq_bind_map]
  exact (Idle.map (by rfl) _).bind fun _ => Idle.map (by rfl) _
end
theorem owed_idle (l : Link G) (b : GameState G × Safe G × KemState G) (f : Feed) : (vaultAt k X ch (.owed l) b f).2 = (b, f) :=
  (Idle.mapM (fun j => (Idle.signed l _ j).bind fun _ => Idle.map (by split; exacts [.signed .., rfl]) _) _).map _
variable (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed)
theorem down_idle {v : Vault G} (h : (vaultAt k X ch v b f).2 = (b, f)) (g : v.Reply → α) :
    runW k X ch (g <$> MoulinHelped.down v) w b f = ((some (g (vaultAt k X ch v b f).1), w), b, f) := by
  rw [runW_map, runW_down, h]
theorem facts_run (l : Link G) (x s common) : ∃ m, runW k X ch (l.facts x s common) w b f = ((some m, w), b, f) := by
  unfold Link.facts
  split_ifs
  exacts [⟨_, down_idle k X ch w b f (peek_idle ..) _⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
theorem owing_run (l : Link G) (r) : ∃ c e y, runW k X ch (l.owing r) w b f = ((some { l with ctx := c, owed := e, extra := y }, w), b, f) := by
  unfold Link.owing
  split_ifs
  · rw [runW_bind]; unfold Hash; erw [runW_sec, safeAt_hash]
    exact ⟨_, _, l.extra, down_idle k X ch w b f (owed_idle ..) _⟩
  exacts [⟨_, _, _, rfl⟩, ⟨_, _, _, down_idle k X ch w b f (peek_idle ..) _⟩, ⟨_, _, _, rfl⟩]
theorem facts_bind (l : Link G) (x s common) (g : Option Bytes → W G α) :
    ∃ m, runW k X ch (l.facts x s common >>= g) w b f = runW k X ch (g m) w b f := by
  obtain ⟨m, e⟩ := facts_run k X ch w b f l x s common
  exact ⟨m, by rw [runW_bind, e]⟩
theorem owe_run (c t) (l : Link G) (x r bad) : ∃ y e z, runW k X ch (replyOwe c t l x r bad) w b f =
    runW k X ch (replyPost c t { l with ctx := y, owed := e, extra := z } x r bad) w b f := by
  obtain ⟨y, e, z, h⟩ := owing_run k X ch w b f l r
  exact ⟨y, e, z, by rw [replyOwe, runW_bind, h]⟩
end Refine.Helped
