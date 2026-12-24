import MoulinMajority.Proof.FlowBase
import MoulinMajority.Witness.Runs.Early
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

def dithOf (j : Party G) : ℕ → Pair := if j ∈ t.rounders ∧ t.attempts ≠ 0 then δ t.roundingRow else 0
def own' : Party G → PartyState G := ownOf t T (dithOf t δ)
def L (n : ℕ) : List (Broadcast G) := replies t (own' t T δ) r n
def V (n : ℕ) : View G := honest t false (nextBody t (own' t T δ) (L t T δ r n)) (r n)
def D (n : ℕ) : Transcript G := ⟨t, (L t T δ r n).reverse⟩
def ownT (a : PrepRun G) : PartyState G :=
  ⟨fun i => (a.own.1.named i).getD (if i ∈ G.corrupt then 0 else (T a.party i, T i a.party)), a.own.1.received, a.own.2⟩
def runAt : ℕ → Party G → PrepRun G
  | 0, j => match t.plan.party t j with | .send _ k => fresh t j k | _ => fresh t j fun _ _ => .fail
  | n + 1, j => let a := heard (runAt n j) (V t T δ r n).broadcast ((V t T δ r n).priv j) (dithAfter δ (runAt n j))
      match after t j (L t T δ r (n + 1)) with
      | .send m k => { a with wait := some k, log := (m, m.body (ownT T a)) :: a.log }
      | .done κ => { a with result := some κ }
      | _ => a
def rid₀ : SessionId G := (t, fun j => if j ∈ t.parties ∪ t.receivers then some ((V t T δ r 0).broadcast.nonces j) else none, (V t T δ r 0).broadcast.sid)

structure Half (c : Party G → ℕ) (n : ℕ) (D' : Finset (Party G)) (w : World G) : Prop where
  runs : ∀ j ∈ t.parties, w.runs[c j]? = some (runAt t T δ r (if j ∈ D' then n + 1 else n) j)
  named : ∀ b ∈ w.runs, b.own.1.named = fun _ => none
  table : (1 ≤ n ∨ D'.Nonempty) → w.tables.lookup (rid₀ t T δ r) = some T
  unseen : ¬ (1 ≤ n ∨ D'.Nonempty) → w.tables.lookup (rid₀ t T δ r) = none
  tags : ∀ i ∈ t.parties, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ s k, after t i (L t T δ r m) = .send s k → i ∈ s.echo →
    (i, D t T δ r m, (s.body (ownT T (runAt t T δ r m i))).entry) ∈ w.tags

theorem L_succ (n : ℕ) : L t T δ r (n + 1) = L t T δ r n ++ [(V t T δ r n).broadcast] := rfl
theorem L_length (n : ℕ) : (L t T δ r n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [L_succ, List.length_append, ih]; rfl

theorem after_succ (j : Party G) (n : ℕ) :
    after t j (L t T δ r (n + 1)) = (after t j (L t T δ r n)).after [((V t T δ r n).broadcast, (V t T δ r n).broadcast.list)] := by
  simp only [after, L_succ, List.map_append, List.map_cons, List.map_nil, PartySteps.after_append]

theorem runAt_seat (n : ℕ) (j : Party G) : (runAt t T δ r n j).party = j := by
  induction n with
  | zero => simp only [runAt]; split <;> rfl
  | succ n ih => simp only [runAt]; split <;> simp [heard, ih]

theorem runAt_dg (n : ℕ) (j : Party G) : (runAt t T δ r n j).transcript = D t T δ r n := by
  induction n with
  | zero => simp only [runAt, D]; split <;> rfl
  | succ n ih => simp only [runAt]; split <;> simp [heard, ih, D, L_succ]

theorem L_head (n : ℕ) : (L t T δ r (n + 1)).head? = some (V t T δ r 0).broadcast := by
  induction n with
  | zero => rfl
  | succ n ih => rw [L_succ, List.head?_append, ih]; rfl

theorem D_rid (n : ℕ) : (D t T δ r (n + 1)).sid = some (rid₀ t T δ r) := by
  simp only [D, Transcript.sid, List.getLast?_reverse, L_head, Option.map_some, rid₀]
  congr
end MoulinMajority.Witness
