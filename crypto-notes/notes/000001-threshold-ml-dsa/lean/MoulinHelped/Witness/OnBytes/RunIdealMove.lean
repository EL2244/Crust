import MoulinHelped.Proof.FlowMove
import MoulinHelped.Witness.OnBytes.RunPlan
import MoulinHelped.Witness.Runs.LateStep
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Run.Ideal
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Approvals (Does)
open MoulinHelped.Witness (servedLog logged settle_served late_fly late_done take_ok')
variable {G : Setup} {o : Oracles} {α β : Type}

def Sup (o : Oracles) (p : X α) (a : α) : Prop := a ∈ (fixed o p).support
theorem sup_pure (a : α) : Sup o (pure a) a := (PMF.mem_support_pure_iff _ _).2 rfl
theorem sup_bind {p : X α} {f : α → X β} {a b} (u : Sup o p a) (v : Sup o (f a) b) : Sup o (p >>= f) b := by
  unfold Sup; rw [Hop.fixed_bind, PMF.mem_support_bind_iff]; exact ⟨a, u, v⟩
theorem sup_map {p : X α} (f : α → β) {a} (u : Sup o p a) : Sup o (f <$> p) (f a) := sup_bind u (sup_pure _)
theorem sup_sample {p : PMF α} {a} (u : a ∈ p.support) : Sup o (sample p) a := by
  unfold Sup; rwa [show fixed o (sample p : X α) = p from PMF.bind_pure p]
theorem sup_eq {p : X α} {a} (u : fixed o p = PMF.pure a) : Sup o p a := by unfold Sup; rw [u]; exact (PMF.mem_support_pure_iff _ _).2 rfl
abbrev μ₀ : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
theorem does_of {x : Move G} {w w' : World G} {s s' : State G} {y} (u : Sup o ((answer Task.plan μ₀ x w).run s) ((y, w'), s')) :
    Does o x (w, s) y (w', s') := sup_map (fun r : (x.Reply × World G) × State G => (r.1.1, r.1.2, r.2)) u
theorem does_start {w : World G} {s : State G} {j t} (u : w.Starts j t (s.share t j).isSome) :
    Does o (.start j t) (w, s) (.sent {}) (w.begun Task.plan j t, s) := does_of (by
  rw [answer_start]
  refine sup_bind (sup_pure ((s.share t j).isSome, s)) ?_
  show Sup o (pure (if w.Starts j t (s.share t j).isSome then _ else _, s)) _
  rw [if_pos u]; exact sup_pure _)
theorem does_after {x : OnlineMove G} {w : World G} {s s' : State G} {y} (u : Sup o (State.answer realHooks x s) (y, s')) :
    Does o (.online x) (w, s) y (w, s') := does_of (sup_bind u (sup_pure _))
theorem does_reply {w w' : World G} {s s' : State G} {c r p a k y} (T : Table G) (v : ℕ → Pair) (ha : w.runs[c]? = some a)
    (hk : w.hears c r p = some (.inr k)) (hv : if Draws a then v ∈ (nth <$> each 64 fun _ => dither a.transcript.task.roundingRow).support else v = a.own.2)
    (u : Sup o (((w.noted ⟨a.transcript.task, r :: a.transcript.past⟩ T).settle μ₀ c (MoulinHelped.heard a r p v) k).run s) ((y, w'), s')) :
    Does o (.reply c r p) (w, s) y (w', s') := does_of (by
  rw [answer_reply _ _ _ ha hk]
  refine sup_bind (a := (w.noted ⟨a.transcript.task, r :: a.transcript.past⟩ T, s)) ?_ (sup_bind (a := (v, s)) ?_ u)
  · unfold World.drawn World.noted
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact sup_pure _
    · dsimp only; split_ifs
      exacts [sup_pure _, sup_bind (sup_map (·, s) (sup_sample (PMF.mem_support_uniformOfFintype T))) (sup_pure _)]
  · split_ifs at hv ⊢
    · obtain ⟨x, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
      exact sup_map (fun v => (nth v, s)) (sup_sample m)
    · subst hv; exact sup_pure _)
def passedAt (w : World G) (I : SessionId G) : World G := if (w.committed.lookup I).isSome then w else { w with committed := w.committed ++ [(I, 0)] }
theorem sup_pass {w : World G} {s s' : State G} {a : PrepRun G} {κ I y} (h : a.transcript.sid = some I)
    (u : Sup o (State.enter realHooks ((passedAt w I).entryAt I a κ) s) (y, s')) : Sup o ((w.commit μ₀ a κ).run s) ((y, passedAt w I), s') := by
  rw [pass_eq _ _ h]
  refine sup_bind (a := (passedAt w I, s)) ?_ (sup_bind u (sup_pure _))
  unfold World.firstAt passedAt
  split_ifs
  exacts [sup_pure _, sup_bind (sup_map (·, s) (sup_pure _)) (sup_pure _)]
def ended (s : State G) (c : ℕ) (a : OnlineRun G) : PostCommit G (Option ReadyBatch) → Response G × State G
  | .send f k => (.sent (f.body a.own.2),
      { s with runs := s.runs.set c (a.send f (f.body a.own.2) k s.tags).1, tags := (a.send f (f.body a.own.2) k s.tags).2 })
  | .done b => (s.runs[c]?.elim .quiet (·.deposit b), { s with runs := s.runs.modify c (·.ready b) })
  | _ => (.quiet, s)
theorem sup_settle {s : State G} {c a p A q} (hc : s.runs[c]? = some a) (e : servedLog o p = (A, q))
    (hq : (∃ f k, q = .send f k) ∨ ∃ b, q = .done b) : Sup o (State.settle realHooks c p s) (ended (logged s a A) c a q) := by
  unfold Sup; rw [settle_served o c a p s hc, e]
  have hc' : (logged s a A).runs[c]? = some a := by rw [(logged_runs s a A).1]; exact hc
  rcases hq with ⟨f, k, rfl⟩ | ⟨b, rfl⟩
  exacts [sup_eq (late_fly o _ c a hc' f k), sup_eq (late_done o _ c b)]
theorem logged_rest (s : State G) (a : OnlineRun G) : ∀ l : List Ask, (logged s a l).sessions = s.sessions ∧ (logged s a l).attemptsSpent = s.attemptsSpent ∧
    (logged s a l).stored = ((stores l).reverse.map fun y => (a.party, y.1, y.2 a.own.2)) ++ s.stored
  | [] => ⟨rfl, rfl, rfl⟩
  | x :: l => by
    have := logged_rest (afterAsk s a x) a l
    cases x <;> simpa [logged, afterAsk, stores] using this
theorem does_next {w : World G} {s : State G} {c r p a k A q} (hc : s.runs[c]? = some a)
    (hk : a.take s.tags (fun _ => False) r p = some (.inr k)) (e : servedLog o k = (A, q)) (hq : (∃ f k, q = .send f k) ∨ ∃ b, q = .done b) :
    let a' : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
    let y := ended (logged { s with runs := s.runs.set c a' } a' A) c a' q
    Does o (.online (.next c r p)) (w, s) y.1 (w, y.2) := does_after (by
  unfold Sup; rw [late_next o s c r p a hc hk]
  exact sup_settle (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1) e hq)
theorem does_wave {w : World G} {s : State G} {c a pool m} (hc : s.runs[c]? = some a) (hk : a.result = some (some pool)) (hi : pool.image 0 ≠ none)
    (hm : s.attemptsSpent + 1 ≤ G.maxAttempts) (hj : a.party ∈ a.transcript.task.parties) : let d : Transcript G := ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩
    ∃ b s' mu x, Does o (.online (.sign c [0] m)) (w, s) (.sent b) (w, s') ∧ s'.stored = s.stored ∧ s'.attemptsSpent ≤ s.attemptsSpent + 1 ∧
      s'.sessions = (pool.key.keyNo, d, m, mu) :: s.sessions ∧ s'.tags = (a.party, d, x) :: s.tags ∧ ∀ c' ≠ c, c' < s.runs.length → s'.runs[c']? = s.runs[c']? := by
  have hm' : s.attemptsSpent + (if a.transcript.task.IsSpender a.party then 1 else 0) ≤ G.maxAttempts := by split_ifs <;> omega
  obtain ⟨k, e⟩ : ∃ k : Bytes → _, ((fun _ => none) <$> signing a.transcript.task a.party pool [0] m : PostCommit G (Option ReadyBatch)) =
      .ask (.spend pool.key pool.A m) fun mu => .send { echo := a.transcript.task.parties } (k mu) := ⟨_, rfl⟩
  let a' : OnlineRun G := ⟨a.party, ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩, a.own, [], none, none⟩
  let R := s.runs.set c { a with result := some (some { pool with image := fun τ => if τ ∈ [0] then none else pool.image τ }) } ++ [a']
  have hR : R[s.runs.length]? = some a' := by simp [R]
  let mu := take 64 (o (.h (take 64 (o (.h (pool.key.pk pool.A).encode)) ++ m)))
  let s₁ : State G := { s with attemptsSpent := s.attemptsSpent + if a.transcript.task.IsSpender a.party then 1 else 0, runs := R }
  let y := ended { s₁ with sessions := (pool.key.keyNo, a'.transcript, m, mu) :: s.sessions } s.runs.length a' (.send { echo := a.transcript.task.parties } (k mu))
  refine ⟨{}, y.2, mu, 0, does_after ?_, rfl, ?_, rfl, ?_, fun c' n l => ?_⟩
  · simp only [State.answer, hc, hk, List.length_singleton]
    rw [if_pos ⟨by simp, by simp, by simpa using hi, hm'⟩, e]
    unfold Sup
    rw [late_ask o s₁ _ a' hR, PMF.mem_support_bind_iff]
    exact ⟨(mu, _), sup_eq rfl, sup_eq (late_fly o _ _ a' hR _ _)⟩
  · show _ + _ ≤ _; split_ifs <;> omega
  · simp only [y, ended, Run.send, a', hj, if_true]; rfl
  · simp only [y, ended, s₁, R, List.getElem?_set_ne l.ne', List.getElem?_append_left (show c' < (s.runs.set c _).length by simpa using l),
      List.getElem?_set_ne n.symm]
end MoulinHelped.ByteMove.Run.Ideal
