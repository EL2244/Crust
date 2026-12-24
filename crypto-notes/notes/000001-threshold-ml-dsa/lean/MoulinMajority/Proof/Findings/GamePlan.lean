import MoulinMajority.Proof.Blame.Plan
import MoulinMajority.Proof.Packed.FindAny
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {β : Type}

abbrev realMode (G : Setup) (g : Oracles) : Mode G (Laws (later G g)) := mode' Task.plan (later G g) false World.ideal 0
def Reaches (g : Oracles) (z z' : St (later G g)) : Prop :=
  Relation.ReflTransGen (fun z z' => ∃ x y, (y, z') ∈ (step Task.plan (realMode G g) x z).support) z z'
def runsBeside (B : Cheaters G) (p : Coordinator G β) (m : CoordRuns G) (b : B.σ) : Prog (Move G) Move.Reply ((β × CoordRuns G) × B.σ) :=
  (p.run m).serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) b
def hubChance (g : Oracles) (B : Cheaters G) (p : Coordinator G β) (m : CoordRuns G) (b : B.σ) (bad : β → Prop) (z : St (later G g)) : ℝ≥0∞ :=
  Hop.val (step Task.plan (realMode G g)) (fun y _ => if bad y.1.1 then 1 else 0) (runsBeside B p m b) z

def FindBatch : Prop := ∀ (G : Setup) (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ)
  (m : CoordRuns G) (b : B.σ) (z : St (later G g)), G.Ok → Few (.batch S.toFinset key K) → i ∈ (Task.batch S.toFinset key K).signers →
  (∃ j ∈ S, j ∉ G.corrupt) → Reaches g (.empty, GameState.init.2, false) z →
  (∀ c ∈ m.prep, c < z.1.runs.length) → hubChance g B (batch S i key K n) m b (fun y => ∃ f ∈ y.1, ¬ f.Nonempty) z ≤ .ofReal (2 ^ (-22.88 : ℝ))

def _root_.MoulinMajority.World.FindHit (w : World G) (I : SessionId G) : Prop := 0 < I.1.attempts ∧ ∃ a ∈ w.runs, a.transcript.sid = some I ∧
  (∀ j ∈ I.1.parties \ G.corrupt, ∃ b ∈ w.peerRun a.transcript j, 2 ≤ b.transcript.past.length) ∧ BadOf I.1 (totalsOf I.1 (w.holds a.transcript))
def OwnHit (n₀ : ℕ) (m' : CoordRuns G) (w : World G) : Prop :=
  ∃ c ∈ m'.prep, n₀ ≤ c ∧ ∃ a ∈ w.runs[c]?, ∃ I, a.transcript.sid = some I ∧ w.FindHit I

end MoulinMajority.Find
