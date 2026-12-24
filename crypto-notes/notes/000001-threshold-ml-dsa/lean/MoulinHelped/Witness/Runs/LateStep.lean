import MoulinHelped.Witness.Runs.LateLock
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {H O Q : Type} {R : Q → Type} {β : Type}

theorem take_ok' (a : Run G H O Q R β) (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G) (p : Private G)
    {k : Broadcast G → (Party G → MoulinMajority.Vals) → PartySteps G O Q R β} {m : Outgoing G O} {b : Message G} (hw : a.wait = some k)
    (hl : a.log.head? = some (m, b)) (hT2 : m.lists → (if m.spread then p.received false else r.list) a.party = b.entry a.party)
    (hbad : p.spoiled = ∅) (hT4 : ∀ j ∈ m.echo.erase a.party, j ∉ G.corrupt →
      ¬ apart j ∧ ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = (if m.spread then p.received false else r.list) j) :
    a.take tags apart r p = some (.inr (k r (if m.spread then p.received false else r.list))) := by
  have hf : ((m.echo.erase a.party).filter fun j => j ∈ p.spoiled ∨ j ∉ G.corrupt ∧ (apart j ∨
      ∀ τ ∈ tags, ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = (if m.spread then p.received false else r.list) j))) = ∅ := by
    rw [filter_eq_empty_iff]
    intro j hj h
    rcases h with h | ⟨hc, h⟩
    · simp [hbad] at h
    · obtain ⟨h1, τ, hτ, h2⟩ := hT4 j hj hc
      rcases h with h | h
      · exact h1 h
      · exact h τ hτ h2
  simp only [Run.take, hw, hl, Option.bind_eq_bind]
  dsimp only [Option.bind]
  rw [if_neg (fun h => h.2 (hT2 h.1)), hf]
  rfl

variable (g : Oracles)

def lateHeard (a : OnlineRun G) (r : Broadcast G) : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }

theorem late_one (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (r : Broadcast G) (p : Private G)
    {q : PostCommit G (Option ReadyBatch)} (hq : a.take s.tags (fun _ => False) r p = some (.inr q)) :
    fixed g (State.answer realHooks (.next c r p) s) = fixed g (State.settle realHooks c (servedLog g q).2
      (logged { s with runs := s.runs.set c (lateHeard a r) } (lateHeard a r) (servedLog g q).1)) := by
  rw [late_next g s c r p a hc hq]
  have hlt : c < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  exact settle_served g c (lateHeard a r) q _ (by simp [List.getElem?_set_self hlt]; rfl)

theorem late_done (s : State G) (c : ℕ) (b : Option ReadyBatch) :
    fixed g (State.settle realHooks c (.done b) s) = PMF.pure (s.runs[c]?.elim .quiet (·.deposit b), { s with runs := s.runs.modify c (·.ready b) }) :=
  rfl
end MoulinHelped.Witness
