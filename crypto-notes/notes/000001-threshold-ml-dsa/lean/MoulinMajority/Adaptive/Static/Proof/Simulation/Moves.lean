-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.Moves`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.Settle
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call)
universe u
variable {G : Setup} {m : Type → Type u} [Monad m] (η : Hooks G m)

def Entry.flow (e : Entry G) : PostCommit G (Option ReadyBatch) := match e.transcript.task with
  | .keygen _ => (fun _ => none) <$> keygenFinish e.transcript.task e.party (e.transcript.reply 1).sid e.runNo e.keyNo
  | .batch _ key _ => some <$> openMaskedKey e.transcript.task e.party key (e.transcript.reply 4).word e.revealed
  | .reshare _ key ρ => (fun _ => none) <$> resharing e.transcript.task e.party key ρ e.runNo
def Entry.run (e : Entry G) (s : State G) (u : Vals) : OnlineRun G :=
  ⟨e.party, e.transcript, (e.runNo, fill e.transcript.task e.party ((s.share e.transcript.task e.party).getD 0) e.out + Pi.single .wideMask u), [], none, none⟩
def Entry.draw (e : Entry G) : m Vals := match e.transcript.task with | .keygen _ => η.wideMask (e.transcript.task.IsLeader e.party) | _ => pure 0
def State.add (s : State G) (a : OnlineRun G) : State G := { s with runs := s.runs ++ [a] }
theorem enter_eq [LawfulMonad m] (e : Entry G) (s : State G) : State.enter η e s =
    e.draw η >>= fun u => State.settle η s.runs.length e.flow (s.add (e.run s u)) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t
  all_goals
    simp only [State.enter, Entry.draw, Entry.flow, Entry.run, State.add, fill, bind_map_left, pure_bind, Pi.single_zero, add_zero]
    try rfl
theorem add_get (s : State G) (a : OnlineRun G) : (s.add a).runs[s.runs.length]? = some a := List.getElem?_concat_length ..

def OnlineRun.took (a : OnlineRun G) (r : Broadcast G) : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
def State.put (s : State G) (c : ℕ) (a : OnlineRun G) : State G := { s with runs := s.runs.set c a }
theorem answer_next (s : State G) (c r p) : State.answer η (.next c r p) s = match s.runs[c]? with
    | none => pure (.quiet, s)
    | some a => match a.take s.tags (fun _ => False) r p with
      | none => pure (.quiet, s)
      | some (.inl x) => pure (x, s.put c (a.took r))
      | some (.inr P) => State.settle η c P (s.put c (a.took r)) := by
  simp only [State.answer]
  cases s.runs[c]? with
  | none => rfl
  | some a => dsimp only; rcases a.take s.tags (fun _ => False) r p with _ | x | P <;> rfl
def State.spent (s : State G) (a : OnlineRun G) (ts : List ℕ) : ℕ := s.attemptsSpent + if a.transcript.task.IsLeader a.party then ts.length else 0
def State.Opens (s : State G) (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) : Prop :=
  ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ s.spent a ts ≤ G.maxAttempts
def OnlineRun.left (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) : OnlineRun G :=
  { a with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) }
def OnlineRun.wave (a : OnlineRun G) (ts : List ℕ) (msg : Bytes) : OnlineRun G :=
  ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
def State.waved (s : State G) (c : ℕ) (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes) : State G :=
  { s with attemptsSpent := s.spent a ts, runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] }
theorem answer_wave (s : State G) (c ts msg) : State.answer η (.sign c ts msg) s = match s.runs[c]? with
    | none => pure (.quiet, s)
    | some a => match a.result with
      | some (some pool) => if s.Opens a pool ts then
          State.settle η s.runs.length ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) (s.waved c a pool ts msg)
        else pure (.quiet, s)
      | _ => pure (.quiet, s) := by
  simp only [State.answer]
  cases s.runs[c]? with
  | none => rfl
  | some a =>
    dsimp only
    rcases a.result with _ | _ | pool
    · rfl
    · rfl
    · exact if_congr Iff.rfl rfl rfl
theorem waved_get (s : State G) (c a pool ts msg) : (s.waved c a pool ts msg).runs[s.runs.length]? = some (a.wave ts msg) := by
  have : (s.runs.set c (a.left pool ts)).length = s.runs.length := List.length_set
  exact this ▸ List.getElem?_concat_length ..
theorem put_get {s : State G} {c : ℕ} {a : OnlineRun G} (h : s.runs[c]? = some a) (b : OnlineRun G) : (s.put c b).runs[c]? = some b :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1

variable (g : Oracles)
theorem foldl_did_recs (a : OnlineRun G) : ∀ (x : List Ask) (s : State G), s.stored ⊆ (x.foldl (State.did g a) s).stored
  | [], _ => fun _ h => h
  | x :: l, s => List.Subset.trans (by cases x <;> first | exact fun _ h => h | exact List.subset_cons_self _ _) (foldl_did_recs a l _)
theorem ends_recs (s : State G) (c a p) : (s.ends g c a p).2.stored = (s.called g a p).stored := by
  unfold State.ends; dsimp only; split <;> rfl
theorem recs_ends (s : State G) (c a p) : s.stored ⊆ (s.ends g c a p).2.stored := ends_recs g s c a p ▸ foldl_did_recs g a _ s
theorem recs_enter (wide : Bool → X Vals) (e : Entry G) (s : State G) :
    ∀ r ∈ (fixed g (State.enter (plainHooks wide) e s)).support, s.stored ⊆ r.2.stored := by
  intro r hr
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g wide _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  exact hr ▸ recs_ends g (s.add _) ..
theorem recs_answer (wide : Bool → X Vals) (x : OnlineMove G) (s : State G) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide) x s)).support, s.stored ⊆ r.2.stored := by
  have same {β : Type} {y : β} {s' : State G} (h : s'.stored = s.stored) :
      ∀ r ∈ (fixed g (pure (y, s') : X _)).support, s.stored ⊆ r.2.stored := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr, h]
  have goes {c a p} {s' : State G} (h : s'.stored = s.stored) (ha : s'.runs[c]? = some a) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide) c p s')).support, s.stored ⊆ r.2.stored := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; exact hr ▸ h ▸ recs_ends g s' ..
  cases x with
  | ora z => exact same rfl
  | look => exact same rfl
  | next c r p =>
    rw [answer_next]; split
    · exact same rfl
    · rename_i a ha; split
      exacts [same rfl, same rfl, goes rfl (put_get ha _)]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same rfl
    · split
      · split_ifs
        exacts [goes rfl (waved_get ..), same rfl]
      · exact same rfl
theorem State.Split.mono {s s' : State G} (h : s.Split) (hs : s.stored ⊆ s'.stored) : s'.Split := by
  obtain ⟨of, h⟩ := h
  refine ⟨of, fun ⟨v, hv⟩ => h ⟨v, fun x hx e => ?_⟩⟩
  obtain ⟨c, h0, hc⟩ := hv x (hs hx) e
  exact ⟨c, h0, fun j hj y hy => hc j hj y (hs hy)⟩
end MoulinMajority.Adaptive
