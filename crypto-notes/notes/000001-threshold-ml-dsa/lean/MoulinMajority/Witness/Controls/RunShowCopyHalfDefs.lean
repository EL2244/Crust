import MoulinMajority.Witness.Controls.RunShowWalkSteps
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
variable (t : Task G3) (T : Table G3) (δ : Party G3 → ℕ → Pair) (r : ℕ → Broadcast G3)

def dC (j : Party G3) : ℕ → Pair := if j ∈ t.rounders ∧ t.attempts ≠ 0 then δ j else 0
def ownC : Party G3 → PartyState G3 := ownOf t T (dC t δ)
def LC (n : ℕ) : List (Broadcast G3) := replies t (ownC t T δ) r n
def VC (n : ℕ) : View G3 := honest t false (nextBody t (ownC t T δ) (LC t T δ r n)) (r n)
def DC (n : ℕ) : Transcript G3 := ⟨t, (LC t T δ r n).reverse⟩
def runAtC : ℕ → Party G3 → PrepRun G3
  | 0, j => match t.plan.party t j with | .send _ k => fresh t j k | _ => fresh t j fun _ _ => .fail
  | n + 1, j => let a := Witness.heard (runAtC n j) (VC t T δ r n).broadcast ((VC t T δ r n).priv j) (walkDith δ (runAtC n j))
      match Witness.after t j (LC t T δ r (n + 1)) with
      | .send m k => { a with wait := some k, log := (m, m.body (ownT T a)) :: a.log }
      | .done κ => { a with result := some κ }
      | _ => a
def rid₀C : SessionId G3 :=
  (t, fun j => if j ∈ t.parties ∪ t.receivers then some ((VC t T δ r 0).broadcast.nonces j) else none, (VC t T δ r 0).broadcast.sid)

structure HalfC (c : Party G3 → ℕ) (n : ℕ) (D' : Finset (Party G3)) (w : World G3) : Prop where
  runs : ∀ j ∈ t.parties, w.runs[c j]? = some (runAtC t T δ r (if j ∈ D' then n + 1 else n) j)
  only : ∀ c' b, w.runs[c']? = some b → ∃ i ∈ t.parties, c' = c i
  named : ∀ b ∈ w.runs, b.own.1.named = fun _ => none
  table : (1 ≤ n ∨ D'.Nonempty) → w.tables.lookup (rid₀C t T δ r) = some T
  unseen : ¬ (1 ≤ n ∨ D'.Nonempty) → w.tables = []
  tags : ∀ i ∈ t.parties, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ s k, Witness.after t i (LC t T δ r m) = .send s k →
    i ∈ s.echo → (i, DC t T δ r m, (s.body (ownT T (runAtC t T δ r m i))).entry) ∈ w.tags

theorem LC_succ (n : ℕ) : LC t T δ r (n + 1) = LC t T δ r n ++ [(VC t T δ r n).broadcast] := rfl
theorem LC_length (n : ℕ) : (LC t T δ r n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LC_succ, List.length_append, ih]; rfl

theorem afterC_succ (j : Party G3) (n : ℕ) :
    Witness.after t j (LC t T δ r (n + 1)) = (Witness.after t j (LC t T δ r n)).after [((VC t T δ r n).broadcast, (VC t T δ r n).broadcast.list)] := by
  simp only [Witness.after, LC_succ, List.map_append, List.map_cons, List.map_nil, PartySteps.after_append]

theorem runAtC_seat (n : ℕ) (j : Party G3) : (runAtC t T δ r n j).party = j := by
  induction n with
  | zero => simp only [runAtC]; split <;> rfl
  | succ n ih => simp only [runAtC]; split <;> simp [Witness.heard, ih]

theorem runAtC_dg (n : ℕ) (j : Party G3) : (runAtC t T δ r n j).transcript = DC t T δ r n := by
  induction n with
  | zero => simp only [runAtC, DC]; split <;> rfl
  | succ n ih => simp only [runAtC]; split <;> simp [Witness.heard, ih, DC, LC_succ]

theorem LC_head (n : ℕ) : (LC t T δ r (n + 1)).head? = some (VC t T δ r 0).broadcast := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LC_succ, List.head?_append, ih]; rfl

theorem DC_rid (n : ℕ) : (DC t T δ r (n + 1)).sid = some (rid₀C t T δ r) := by
  simp only [DC, Transcript.sid, List.getLast?_reverse, LC_head, Option.map_some, rid₀C]
  congr
end MoulinMajority.Ablation.Game
