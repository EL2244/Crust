-- Counterpart under static corruption: `MoulinHelped.Proof.FlowMove`.
import MoulinHelped.Adaptive.Static.Proof.FlowBase
open Common
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games
universe u
variable {G : Setup} {m : Type → Type u} [Monad m]
variable (ρ : Task G → Plan) (μ : Mode G m) (w : World G)

def World.hears (c : ℕ) (r : Broadcast G) (p : Private G) : Option (Response G ⊕ PreCommit G (PrepResult G)) := do
  let a ← w.runs[c]?
  let y ← a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p
  pure (if a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) then .inl .quiet
    else y)
def took (a : PrepRun G) (r : Broadcast G) : PrepRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none }
def heard (a : PrepRun G) (r : Broadcast G) (p : Private G) (v : ℕ → Pair) : PrepRun G :=
  let n := a.transcript.past.length; let d : Transcript G := ⟨a.transcript.task, r :: a.transcript.past⟩
  let named (j : Party G) := if j ∈ G.corrupt ∨ d.task matches .keygen _ ∨ j ∈ d.task.receivers ∨ a.party ∈ d.task.receivers then p.named j else none
  { a with transcript := d, wait := none, own := (⟨if n = 0 then named else a.own.1.named, d.task.receives n a.own.1.received p.received, ∅⟩, v) }
abbrev Draws (a : PrepRun G) : Prop := a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
def World.drawn (d : Transcript G) : m (World G) := match d.sid with
  | some I => if (w.tables.lookup I).isSome then pure w else (fun T => { w with tables := (I, T) :: w.tables }) <$> μ.table w
  | none => pure w
theorem answer_reply_none {c r p} [LawfulMonad m] (h : w.hears c r p = none) : answer ρ μ (.reply c r p) w = pure (.quiet, w) := by
  rcases ha : w.runs[c]? with _ | a
  · simp only [answer, ha]
  · rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
    · simp only [answer, ha, hy]
    · simp [World.hears, ha, hy] at h
theorem answer_reply_word {c r p a x} [LawfulMonad m] (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inl x)) :
    answer ρ μ (.reply c r p) w = pure (x, { w with runs := w.runs.set c { a with wait := none } }) := by
  rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
  · simp [World.hears, ha, hy] at h
  · have h' : (if a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) then (.inl .quiet : Response G ⊕ PreCommit G (PrepResult G)) else y) = .inl x := by
      simpa [World.hears, ha, hy] using h
    by_cases hc : a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
    · rw [if_pos hc] at h'; cases h'; simp only [answer, ha, hy, if_pos hc]; rfl
    · rw [if_neg hc] at h'; subst h'; simp only [answer, ha, hy, if_neg hc]; rfl
theorem answer_reply {c r p a k} [LawfulMonad m] (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inr k)) :
    answer ρ μ (.reply c r p) w = w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩ >>= fun w₁ =>
      (if Draws a then μ.dither w₁ (took a r) else pure a.own.2) >>= fun v => w₁.settle μ c (heard a r p v) k := by
  rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
  · simp [World.hears, ha, hy] at h
  · have h' : (if a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) then (.inl .quiet : Response G ⊕ PreCommit G (PrepResult G)) else y) = .inr k := by
      simpa [World.hears, ha, hy] using h
    by_cases hc : a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
    · rw [if_pos hc] at h'; cases h'
    · rw [if_neg hc] at h'; subst h'
      simp only [answer, ha, hy, if_neg hc, World.drawn]
      rcases hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · simp only [pure_bind]
        by_cases hd : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
        · simp only [if_pos hd]; rfl
        · simp only [if_neg hd, pure_bind]; rfl
      · simp only
        by_cases hd : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
        · simp only [if_pos hd]
          by_cases hl : (w.tables.lookup I).isSome = true
          · simp only [if_pos hl, pure_bind]; rfl
          · simp only [if_neg hl, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]; rfl
        · simp only [if_neg hd]
          by_cases hl : (w.tables.lookup I).isSome = true
          · simp only [if_pos hl, pure_bind]; rfl
          · simp only [if_neg hl, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]; rfl

variable {c : ℕ} {a : PrepRun G}
def World.flown (c : ℕ) (a : PrepRun G) (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)) : World G :=
  { w with runs := w.runs.set c { a with wait := some k, log := (s, s.body (w.own a)) :: a.log },
           tags := if a.party ∈ s.echo then (a.party, a.transcript, (s.body (w.own a)).entry) :: w.tags else w.tags }
theorem settle_fly {s k} : w.settle μ c a (.send s k) = pure (.sent (s.body (w.own a)), w.flown c a s k) := rfl
theorem settle_fail : w.settle μ c a .fail = pure (.quiet, { w with runs := w.runs.set c a }) := rfl
theorem settle_done {κ : PrepResult G} : w.settle μ c a (.done κ) =
    World.commit { w with runs := w.runs.set c { a with result := some κ } } μ { a with result := some κ } κ := rfl
def World.entryAt (I : SessionId G) (a : PrepRun G) (κ : PrepResult G) : Entry G := let no := (w.committed.map (·.1)).idxOf I; let o := w.own a
  ⟨a.party, a.transcript.afterCommit, no, (w.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
    κ.out a.party o + Pi.single .pad (padOver a.party (a.transcript.task.padSet a.party) o.streams .online) + (w.committed.lookup I).getD 0 a.party⟩
def World.firstAt (I : SessionId G) (a : PrepRun G) (κ : PrepResult G) : m (World G) :=
  if (w.committed.lookup I).isSome then pure w else (fun v => { w with committed := w.committed ++ [(I, v)] }) <$> μ.firstCommit w a κ
theorem pass_eq {I : SessionId G} {κ : PrepResult G} [LawfulMonad m] (h : a.transcript.sid = some I) :
    w.commit μ a κ = w.firstAt μ I a κ >>= fun w' => (·, w') <$> μ.enter (w'.entryAt I a κ) := by
  rw [World.commit, h]
  by_cases hl : (w.committed.lookup I).isSome = true
  · simp only [Option.elim, World.firstAt, if_pos hl, pure_bind]; rfl
  · simp only [Option.elim, World.firstAt, if_neg hl]; rfl
theorem pass_none {κ : PrepResult G} [LawfulMonad m] (h : a.transcript.sid = none) : w.commit μ a κ = pure (.quiet, w) := by
  rw [World.commit, h]; rfl

def World.begun (j : Party G) (t : Task G) : World G :=
  { w with runs := w.runs ++ [⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], ((ρ t).party t j).cont, none⟩] }
abbrev World.Starts (j : Party G) (t : Task G) (b : Bool) : Prop := t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ w.runs.length < G.maxRuns ∧ b = true ∧
  (t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
theorem answer_start {j : Party G} {t : Task G} [LawfulMonad m] : answer ρ μ (.start j t) w =
    μ.takes t j >>= fun b => pure (if w.Starts j t b then (.sent {}, w.begun ρ j t) else (.quiet, w)) := by
  simp only [answer]
  congr 1; funext b
  split_ifs with hs
  · simp only [World.settle, World.begun, Plan.party, PartySteps.bind_eq, exchange, PartySteps.bind, PartySteps.cont]
    rw [List.set_append_right _ _ (le_refl _), Nat.sub_self]
    simp [Run.send]
  · rfl
theorem answer_stop {c : ℕ} [LawfulMonad m] : answer ρ μ (.abort c) w = pure (match w.runs[c]? with
    | none => (.quiet, w)
    | some a => (if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
        .disclosed (w.own a).streams a.own.2 else .quiet, { w with runs := w.runs.set c { a with wait := none } })) := by
  rcases hc : w.runs[c]? with _ | a <;> simp only [answer, hc]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1) | (exfalso; exact h1 h2)
theorem answer_look : answer ρ μ .look w = pure ((w.tags, w.runs.length), w) := rfl
theorem answer_after (x : OnlineMove G) : answer ρ μ (.online x) w = (·, w) <$> μ.online x := rfl
end MoulinHelped.Adaptive
