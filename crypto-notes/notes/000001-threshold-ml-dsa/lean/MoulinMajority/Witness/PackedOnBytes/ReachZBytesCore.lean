import MoulinMajority.Proof.FlowMove
import MoulinMajority.Witness.PackedOnBytes.ReachZPlan
import MoulinMajority.Witness.Runs.LateStep
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Approvals (Does)
open MoulinMajority.Witness (servedLog logged settle_served late_fly late_done take_ok')
variable {G : Setup} {o : Oracles} {α β : Type}

def Sup (o : Oracles) (p : X α) (a : α) : Prop := a ∈ (fixed o p).support
theorem sup_pure (a : α) : Sup o (pure a) a := (PMF.mem_support_pure_iff _ _).2 rfl
theorem sup_bind {p : X α} {f : α → X β} {a b} (u : Sup o p a) (v : Sup o (f a) b) : Sup o (p >>= f) b := by
  unfold Sup; rw [Hop.fixed_bind, PMF.mem_support_bind_iff]; exact ⟨a, u, v⟩
theorem sup_map {p : X α} (f : α → β) {a} (u : Sup o p a) : Sup o (f <$> p) (f a) := sup_bind u (sup_pure _)
theorem sup_eq {p : X α} {a} (u : fixed o p = PMF.pure a) : Sup o p a := by unfold Sup; rw [u]; exact (PMF.mem_support_pure_iff _ _).2 rfl
theorem does_of {x : Move G} {w w' : World G} {s s' : State G} {y}
    (u : Sup o ((answer Task.plan (mode realHooks fun _ _ _ => pure 0) x w).run s) ((y, w'), s')) :
    Does o x (w, s) y (w', s') := sup_map (fun r : (x.Reply × World G) × State G => (r.1.1, r.1.2, r.2)) u
theorem does_start {w : World G} {s : State G} {j t} (u : w.Starts j t (s.share t j).isSome) :
    Does o (.start j t) (w, s) (.sent {}) (w.begun Task.plan j t, s) := does_of (by
  rw [answer_start]
  refine sup_bind (a := ((s.share t j).isSome, s)) (sup_pure _) ?_
  show Sup o (pure (if w.Starts j t (s.share t j).isSome then _ else _, s)) _
  rw [if_pos u]; exact sup_pure _)
theorem heard_ok {H O Q : Type} {R : Q → Type} (a : Run G H O Q R β) (r : Broadcast G) (p : Private G) {k m b} (hw : a.wait = some k)
    (hl : a.log.head? = some (m, b)) (t2 : m.lists → (if m.spread then p.received false else r.list) a.party = b.entry a.party)
    (bad : p.spoiled = ∅) : a.heard r p = some (.inr (k r (if m.spread then p.received false else r.list))) :=
  take_ok' a _ _ r p hw hl t2 bad fun j _ _ => ⟨id, (j, a.transcript, fun _ => (if m.spread then p.received false else r.list) j), by
    simp only [List.mem_flatMap, Finset.mem_toList, mem_univ, true_and]
    exact ⟨j, by split_ifs <;> simp⟩, rfl, rfl, rfl⟩
abbrev wideAt (v : Vals) : Hooks G X := { realHooks with wideMask := fun _ => pure v }
abbrev μ (v : Vals) : Mode G (StateT (State G) X) := mode (wideAt v) fun _ _ _ => pure 0
theorem settle_wide (v : Vals) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s, State.settle (wideAt v) c p s = State.settle realHooks c p s := by
  induction p with
  | ask x k ih => intro s; simp only [State.settle, ih]
  | _ => intro s; rfl
def took' (a : PrepRun G) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) : PrepRun G := let n := a.transcript.past.length
  { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none
           own := (⟨if n = 0 then p.named else a.own.1.named, a.transcript.task.receives n a.own.1.received p.received, ∅⟩, if n = 1 then d else a.own.2) }
theorem bare_reply {w w' : World G} {s s' : State G} {c r p d v a k y} (ha : w.runs[c]? = some a) (hk : a.heard r p = some (.inr k))
    (u : Sup o ((w.settle (μ v) c (took' a r p d) k).run s) ((y, w'), s')) : Sup o ((StepCall.reply c r p d v).answer (w, s)) (y, w', s') := by
  simp only [StepCall.answer, ha, hk]
  exact sup_map (fun r : (Response G × World G) × State G => (r.1.1, r.1.2, r.2)) u
def passedAt (w : World G) (I : SessionId G) : World G := if (w.committed.lookup I).isSome then w else { w with committed := w.committed ++ [(I, 0)] }
theorem sup_pass {w : World G} {s s' : State G} {a : PrepRun G} {κ I y v} (h : a.transcript.sid = some I)
    (u : Sup o (State.enter (wideAt v) ((passedAt w I).entryAt I a κ) s) (y, s')) : Sup o ((w.commit (μ v) a κ).run s) ((y, passedAt w I), s') := by
  rw [pass_eq _ _ h]
  refine sup_bind (a := (passedAt w I, s)) ?_ (sup_bind u (sup_pure _))
  unfold World.firstAt passedAt
  split_ifs
  exacts [sup_pure _, sup_bind (sup_map (·, s) (sup_pure _)) (sup_pure _)]
def flown (s : State G) (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) : State G :=
  { s with runs := s.runs.set c (a.send f (f.body a.own.2) k s.tags).1, tags := (a.send f (f.body a.own.2) k s.tags).2 }
theorem sup_settle {s : State G} {c a p A f k} (hc : s.runs[c]? = some a) (e : servedLog o p = (A, .send f k)) :
    Sup o (State.settle realHooks c p s) (.sent (f.body a.own.2), flown (logged s a A) c a f k) := by
  unfold Sup; rw [settle_served o c a p s hc, e]
  exact sup_eq (late_fly o _ c a (by rw [(logged_runs s a A).1]; exact hc) f k)
theorem logged_recs (s : State G) (a : OnlineRun G) : ∀ l : List Ask,
    (logged s a l).stored = ((stores l).reverse.map fun y => (a.party, y.1, y.2 a.own.2)) ++ s.stored
  | [] => rfl
  | x :: l => by
    have := logged_recs (afterAsk s a x) a l
    cases x <;> simpa [logged, afterAsk, stores] using this
theorem bare_next {w : World G} {s : State G} {c r p a k A f k'} (hc : s.runs[c]? = some a) (hk : a.heard r p = some (.inr k))
    (e : servedLog o k = (A, .send f k')) : let a' : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
    Sup o ((StepCall.next c r p).answer (w, s)) (.sent (f.body a.own.2), w, flown (logged { s with runs := s.runs.set c a' } a' A) c a' f k') := by
  simp only [StepCall.answer, hc, hk]
  exact sup_map (fun r : Response G × State G => (r.1, w, r.2))
    (sup_settle (s := { s with runs := s.runs.set c _ }) (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1) e)
theorem sup_enter {s : State G} {e : Entry G} {ρ v A f k} (t : e.transcript.task = .keygen ρ)
    (u : servedLog o ((fun _ => none) <$> keygenFinish e.transcript.task e.party (e.transcript.reply 1).sid e.runNo e.keyNo) = (A, .send f k)) :
    let a : OnlineRun G := ⟨e.party, e.transcript, (e.runNo, e.out + Pi.single .wideMask v), [], none, none⟩
    Sup o (State.enter (wideAt v) e s) (.sent (f.body a.own.2), flown (logged { s with runs := s.runs ++ [a] } a A) s.runs.length a f k) := by
  obtain ⟨j, ⟨t', past⟩, no, of, told, out⟩ := e
  subst t
  refine sup_bind (sup_pure _) ?_
  show Sup o (State.settle (wideAt v) _ _ _) _
  rw [settle_wide]
  exact sup_settle (by simp) u
theorem does_stop {w : World G} {s : State G} {c a} (hc : w.runs[c]? = some a) (u : a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧
    ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) : ∃ keys d z, Does o (.abort c) (w, s) (.disclosed keys d) z :=
  ⟨_, _, (_, s), does_of (by rw [answer_stop, hc]; dsimp only; rw [if_pos (by exact u)]; exact sup_pure _)⟩
end MoulinMajority.ByteMove.PkWit.R5.OnBytes
