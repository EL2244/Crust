import MoulinMajority.Proof.Findings.FamilyWalk
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

def FirstState (t : Task G) (c : Party G → ℕ) (m : CoordRuns G) (w : World G) : Prop :=
  w.tables.lookup (batchRid t c) = none ∧
  (∀ j n, (batchRid t c).2.1 j = some (.inl n) → n ∈ m.prep) ∧
  (∀ j ∈ t.parties \ G.corrupt, ∃ a, w.runs[c j]? = some a ∧ a.party = j ∧ a.transcript.task = t ∧ a.transcript.past = []) ∧
  ∀ j ∈ t.parties \ G.corrupt, ∀ j' ∈ t.parties \ G.corrupt, c j = c j' → j = j'

def FreshFirst : Prop := ∀ (G : Setup) (g : Oracles) (S : List (Party G)) (key : KeyInfo) (K : Size) (m : CoordRuns G) (z : St (later G g)),
  G.Ok → Reaches g (.empty, GameState.init.2, false) z → (batchTask S key K).Ok →
  Gives (realMode G g) (gather (batchTask S key K) {} true fun j => move (.start j (batchTask S key K))) m z
    fun y m₁ z₁ => ¬ (sortMessages (batchTask S key K) y.2.1 Sends).Nonempty → FirstState (batchTask S key K) (fun j => (y.2.2 j).1) m₁ z₁.1

def RestPre (t : Task G) (i : Party G) (p₁ : PreCommit G (PrepResult G)) (h₁ : RoundLog G) (v₁ : View G) (c : Party G → ℕ) : Prop :=
  h₁.rounds.length = 1 ∧ p₁ = (t.plan.party t i).after h₁.gots ∧
  v₁.broadcast.nonces = (fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0) ∧ v₁.broadcast.sid = ({} : Broadcast G).sid ∧ v₁ = h₁.last

def PreWRest : Prop := ∀ (G : Setup) (g : Oracles) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size)
  (p₁ : PreCommit G (PrepResult G)) (h₁ : RoundLog G) (v₁ : View G) (c : Party G → ℕ) (m₁ : CoordRuns G) (z₁ : St (later G g)),
  G.Ok → Reaches g (.empty, GameState.init.2, false) z₁ → (batchTask S key K).Ok →
  RestPre (batchTask S key K) i p₁ h₁ v₁ c → FirstState (batchTask S key K) c m₁ z₁.1 →
  PreW g (batchRid (batchTask S key K) c) (earlyTo (batchTask S key K) key 2 p₁ h₁ v₁ c m₁) z₁ (fun _ _ => True) (fun _ _ => True)

def EndCnd : Prop := ∀ (G : Setup) (g : Oracles) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size)
  (p₁ : PreCommit G (PrepResult G)) (h₁ : RoundLog G) (v₁ : View G) (c : Party G → ℕ) (m₁ : CoordRuns G) (z₁ : St (later G g)),
  G.Ok → Reaches g (.empty, GameState.init.2, false) z₁ → (batchTask S key K).Ok →
  RestPre (batchTask S key K) i p₁ h₁ v₁ c → FirstState (batchTask S key K) c m₁ z₁.1 →
  Tied (batchTask S key K) h₁ c m₁ z₁.1 →
  Gives (realMode G g) (earlyTo (batchTask S key K) key 2 p₁ h₁ v₁ c) m₁ z₁ fun y _ z' =>
    ∀ p h v c', y = .inr (p, h, v, c') → c' = c ∧
      ∀ j ∈ (batchTask S key K).parties \ G.corrupt, ∃ a ∈ z'.1.runs[c j]?, a.party = j ∧ a.transcript.sid = some (batchRid (batchTask S key K) c)

end MoulinMajority.Find
