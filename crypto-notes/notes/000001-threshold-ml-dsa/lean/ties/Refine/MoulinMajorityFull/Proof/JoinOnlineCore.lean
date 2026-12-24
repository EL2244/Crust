import Refine.MoulinMajorityFull.Proof.JoinOnline
import Refine.MoulinMajorityFull.Proof.JoinSettlePost
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (X : Tables) (ch : Pick)

def onlineState (s : State G) (e : ℕ) (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes) : State G where
  runs := s.runs.set e { a with result := some (some { pool with image := fun x => if x ∈ ts then none else pool.image x }) } ++
    [⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩]
  tags := s.tags
  stored := s.stored
  reports := s.reports
  sessions := s.sessions
  attemptsSpent := s.attemptsSpent + if a.transcript.task.IsLeader a.party then ts.length else 0

theorem coreAt_online (e : ℕ) (ts : List ℕ) (msg : Bytes) (w : World G) (s : State G) (f : Feed) (a : OnlineRun G)
    (pool : ReadyBatch) (ha : s.runs[e]? = some a) (hk : a.result = some (some pool))
    (hT : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧
      s.attemptsSpent + (if a.transcript.task.IsLeader a.party then ts.length else 0) ≤ G.maxAttempts) :
    coreAt X ch (.move (.online (.sign e ts msg))) (w, s) f =
      (let g := Tables.ev X.ora (State.settle realHooks s.runs.length ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)
          (onlineState s e a pool ts msg))
       (g.1, (w, g.2), f)) := by
  have e1 : (StepCall.move (.online (.sign e ts msg))).answer (w, s) =
      (fun r => (r.1, w, r.2)) <$> State.answer realHooks (.sign e ts msg) s := by
    simp only [StepCall.answer, host, answer, mode, StateT.run, StateT.map, Functor.map]
    exact Law.bind_assoc ..
  unfold coreAt
  rw [e1]
  simp only [State.answer, ha, hk]
  rw [if_pos hT]
  rw [runC_map_ev ch X.ora ((settle_noDraw _ _ _))]
  rfl

theorem onlineF_eq (t : MoulinMajority.Task G) (i : Party G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes) :
    ((fun _ => none) <$> signing t i pool ts msg : PostCommit G (Option ReadyBatch)) = signingHere t i pool ts msg >>= onlineFin := by
  rw [signing_eq, PartySteps.st_map_eq, PartySteps.st_bind_assoc]
  rfl

theorem signingHere_head (t : MoulinMajority.Task G) (i : Party G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes) :
    ∃ K : (Ask.spend pool.key pool.A msg).Ans → Broadcast G → (Party G → Vals) → PostCommit G Bool,
      signingHere t i pool ts msg = .ask (.spend pool.key pool.A msg) (fun mu => .send { echo := t.parties } (K mu)) :=
  ⟨_, rfl⟩

theorem settle_online (t : MoulinMajority.Task G) (i : Party G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes) (s1 : State G) (n : ℕ)
    (a' : OnlineRun G) (hn : s1.runs[n]? = some a')
    (K : (Ask.spend pool.key pool.A msg).Ans → Broadcast G → (Party G → Vals) → PostCommit G Bool)
    (hK : signingHere t i pool ts msg = .ask (.spend pool.key pool.A msg) (fun mu => .send { echo := t.parties } (K mu))) :
    Tables.ev X.ora (State.settle realHooks n ((fun _ => none) <$> signing t i pool ts msg) s1) =
      (.sent {}, { s1 with
        sessions := (pool.key.keyNo, a'.transcript, msg, Tables.ev X.ora (digest MoulinMajority.hash (pool.key.pk pool.A) msg)) :: s1.sessions
        runs := s1.runs.set n { a' with
          wait := some (fun r l => K (Tables.ev X.ora (digest MoulinMajority.hash (pool.key.pk pool.A) msg)) r l >>= onlineFin)
          log := ({ echo := t.parties }, {}) :: a'.log }
        tags := if a'.party ∈ t.parties then (a'.party, a'.transcript, ({} : Message G).entry) :: s1.tags else s1.tags }) := by
  have hF : ((fun _ => none) <$> signing t i pool ts msg : PostCommit G (Option ReadyBatch)) =
      .ask (.spend pool.key pool.A msg) (fun mu => .send { echo := t.parties } (fun r l => K mu r l >>= onlineFin)) := by
    rw [onlineF_eq, hK]; rfl
  rw [hF]
  simp only [State.settle, hn, Option.elim, State.serve, realHooks]
  rw [ev_bind]
  simp only [id]
  rw [ev_map']
  simp only [hn]
  rw [ev_bind]
  simp only [ev_pure', hn, Option.getD_some]
  rfl
end Refine.MoulinMajorityFull
