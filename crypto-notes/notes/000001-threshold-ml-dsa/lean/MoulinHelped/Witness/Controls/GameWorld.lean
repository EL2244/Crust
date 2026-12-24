import MoulinHelped.Witness.Controls.GamePlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

abbrev μ4 (stop : Bool) (aim : Aim G4) (k₀ : ℕ) : Mode G4 (Laws (U4 G4)) := mode' ρ0 (U4 G4) stop aim k₀
def own0 : Private G4 × (ℕ → Pair) := (⟨fun _ => none, 0, ∅⟩, 0)
def rid4 : SessionId G4 := (t4, fun j => if j ∈ t4.parties ∪ t4.receivers then some (r1.nonces j) else none, r1.sid)
def o4 (T : Table G4) : PartyState G4 :=
  ⟨fun j => if j ∈ G4.corrupt then 0 else (T i4 j, T j i4), 0, 0⟩
structure Inv (n : ℕ) (T : Table G4) (w : World G4) (m : Outgoing G4 (PartyState G4))
    (k : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)) (a : PrepRun G4) : Prop where
  runs : w.runs = [a]
  seat : a.party = i4
  task : a.transcript.task = t4
  length : a.transcript.past.length = n
  first : a.transcript.past.getLast? = some r1
  own : a.own = own0
  kept : a.result = none
  wait : a.wait = some k
  log : a.log.head? = some (m, m.body (o4 T))
  tables : w.tables = [(rid4, T)]
  passed : w.committed = []

theorem hands_zero {G : Setup} (t : Task G) (n : ℕ) : t.receives n 0 0 = 0 := by
  funext b j x; unfold Task.receives; split_ifs <;> simp

theorem rid_of {past : List (Broadcast G4)} (h : past.getLast? = some r1) : (⟨t4, past⟩ : Transcript G4).sid = some rid4 := by
  simp [Transcript.sid, h, rid4]

theorem pmf_pure' {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem corrupt_of_ne (j : Party G4) (h : j ≠ i4) : j ∈ G4.corrupt := by revert j h; decide
theorem take_ok (a : PrepRun G4) (tags : List (Tag G4)) (apart : Party G4 → Prop) (r : Broadcast G4)
    {k : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)} {m : Outgoing G4 (PartyState G4)} {b : Message G4} (hs : a.party = i4)
    (hw : a.wait = some k) (hl : a.log.head? = some (m, b)) (hsp : m.spread = false)
    (hls : m.lists → r.list i4 = b.entry i4) : a.take tags apart r p0 = some (.inr (k r r.list)) := by
  have hf : ((m.echo.erase a.party).filter fun j => j ∈ p0.spoiled ∨ j ∉ G4.corrupt ∧ (apart j ∨ ∀ τ ∈ tags,
      ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list j))) = ∅ := by
    refine Finset.filter_false_of_mem fun j hj => ?_
    have hj' : j ≠ i4 := hs ▸ (Finset.mem_erase.1 hj).1
    simp [p0, corrupt_of_ne j hj']
  have hq : ¬ (m.lists = true ∧ r.list a.party ≠ b.entry a.party) := fun h => h.2 (hs ▸ hls h.1)
  simp only [Run.take, hw, hl, hsp, Bool.false_eq_true, if_false, bind, pure, Option.bind]
  rw [if_neg hq, hf]
  rfl

def moved (a : PrepRun G4) (r : Broadcast G4) (T : Table G4) (m' : Outgoing G4 (PartyState G4))
    (k' : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)) : PrepRun G4 :=
  { party := i4, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, own := own0, log := (m', m'.body (o4 T)) :: a.log, wait := some k',
    result := a.result }
theorem reply_fly {n : ℕ} (hn : 1 ≤ n) {T : Table G4} {w : World G4} {m : Outgoing G4 (PartyState G4)}
    {k : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)} {a : PrepRun G4} (h : Inv n T w m k a) (stop : Bool)
    (aim : Aim G4) (k₀ : ℕ) (σ : (U4 G4).σ) (r : Broadcast G4) (hsp : m.spread = false)
    (hls : m.lists → r.list i4 = (m.body (o4 T)).entry i4) {m' : Outgoing G4 (PartyState G4)}
    {k' : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)} (hk : k r r.list = .send m' k') :
    ∃ w' a', step ρ0 (μ4 stop aim k₀) (.reply 0 r p0) (w, σ) = PMF.pure (.sent (m'.body (o4 T)), w', σ) ∧
      Inv (n + 1) T w' m' k' a' := by
  have ht := take_ok a w.tags (fun j => n = 2 ∧ w.KeysDiffer a j) r h.seat h.wait h.log hsp hls
  have hne : a.transcript.past ≠ [] := fun he => by have := h.length; rw [he] at this; simp at this; omega
  have hr : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G4).sid = some rid4 := by
    simp [Transcript.sid, List.getLast?_cons, h.task, h.first, rid4]
  have hn' : n ≠ 0 := by omega
  have hl : List.lookup rid4 w.tables = some T := by rw [h.tables]; simp [List.lookup]
  have htr : a.transcript.task.attempts = 0 := by rw [h.task]; rfl
  have hk0 : a.transcript.task.slots = 0 := by rw [h.task]; rfl
  simp only [step, answer, h.runs, List.getElem?_cons_zero, ht, h.length, hn', false_and, if_false, hr, hl,
    Option.isSome_some, if_true, htr, ne_eq, not_true_eq_false, and_false, pure_bind]
  simp only [hk, World.settle, Run.send, h.own, own0, p0, Task.receives, hk0, if_true, ite_self, World.own, hr, Option.bind, hl, h.seat,
    Option.getD_some, Option.getD_none, StateT.run_pure, pmf_pure', PMF.pure_map]
  refine ⟨_, moved a r T m' k', rfl, ⟨?_, rfl, h.task, ?_, ?_, rfl, h.kept, rfl, rfl, h.tables, h.passed⟩⟩
  · rw [h.runs]; rfl
  · show (r :: a.transcript.past).length = n + 1
    simp [h.length]
  · show (r :: a.transcript.past).getLast? = some r1
    rw [List.getLast?_cons, h.first]; rfl
end MoulinHelped.Ablation.Game
