import MoulinMajority.Proof.Findings.Batch
import MoulinMajority.Proof.Findings.TailNum
open Common.Hop Moulin
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

abbrev batchTask (S : List (Party G)) (key : KeyInfo) (K : Size) : Task G := .batch S.toFinset key K
abbrev batchEarly (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) : Coordinator G (Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ)) :=
  coordBeforeCommit (batchTask S key K) key ((batchTask S key K).plan.party (batchTask S key K) i) {} {} 0

def EarlyAudit : Prop := ∀ (G : Setup) (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size)
  (m : CoordRuns G) (b : B.σ) (z : St (later G g)), G.Ok → i ∈ (batchTask S key K).signers → (∃ j ∈ S, j ∉ G.corrupt) → Reaches g (.empty, GameState.init.2, false) z →
  (∀ c ∈ m.prep, c < z.1.runs.length) → Hop.val (step Task.plan (realMode G g)) (fun y z' => if (∃ f, y.1.1 = .inl f ∧ ¬ f.Nonempty) ∧
      ¬ OwnHit z.1.runs.length y.1.2 z'.1 then 1 else 0) (runsBeside B (batchEarly S i key K) m b) z ≤
    .ofReal (1.00001 * 80 * Real.exp (-(2 * 8027 / 500)))

def EarlyHit : Prop := ∀ (G : Setup) (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size)
  (m : CoordRuns G) (b : B.σ) (z : St (later G g)), G.Ok → Few (batchTask S key K) → i ∈ (batchTask S key K).signers → (∃ j ∈ S, j ∉ G.corrupt) → Reaches g (.empty, GameState.init.2, false) z →
  (∀ c ∈ m.prep, c < z.1.runs.length) → Hop.val (step Task.plan (realMode G g)) (fun y z' => if (∃ f, y.1.1 = .inl f ∧ ¬ f.Nonempty) ∧
      OwnHit z.1.runs.length y.1.2 z'.1 then 1 else 0) (runsBeside B (batchEarly S i key K) m b) z ≤
    .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8)

theorem findBatch_of (hit : EarlyHit) (audit : EarlyAudit) : FindBatch := by
  intro G g B S i key K n m b z hG few hi hS hz hm
  refine (batch_le_early g B S i key K n m b z).trans ?_
  unfold hubChance
  have split : Hop.val (step Task.plan (realMode G g)) (fun y _ => if (fun y => ∃ f, y = Sum.inl f ∧ ¬ f.Nonempty) y.1.1 then 1 else 0)
      (runsBeside B (batchEarly S i key K) m b) z ≤
      Hop.val (step Task.plan (realMode G g)) (fun y z' => (if (∃ f, y.1.1 = .inl f ∧ ¬ f.Nonempty) ∧
        OwnHit z.1.runs.length y.1.2 z'.1 then 1 else 0) + (if (∃ f, y.1.1 = .inl f ∧ ¬ f.Nonempty) ∧
        ¬ OwnHit z.1.runs.length y.1.2 z'.1 then 1 else 0)) (runsBeside B (batchEarly S i key K) m b) z := by
    unfold Hop.val
    refine Shared.Gauss.Tool.Hyb.avg_mono _ fun r => ?_
    dsimp only
    by_cases e : ∃ f, r.1.1.1 = Sum.inl f ∧ ¬ f.Nonempty
    · by_cases h : OwnHit z.1.runs.length r.1.1.2 r.2.1 <;> simp [e, h]
    · simp [e]
  refine split.trans ?_
  rw [val_add']
  refine (add_le_add (hit G g B S i key K m b z hG few hi hS hz hm) (audit G g B S i key K m b z hG hi hS hz hm)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := number 2125260 3881 le_rfl le_rfl
  push_cast at this
  linarith

end MoulinMajority.Find
