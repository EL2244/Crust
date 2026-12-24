import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.Base
import MoulinMajority.Proof.SharpPlan
import MoulinMajority.WithoutKeyFile.Model.Bytes.Combined
open MoulinMajority.Linking MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.ByteMove
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals
open Common (Layer Game Nothing Gains Sends)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (k : Kit G)

def gameOf (last : α → State G → X Bool) : Game (Party G → Bytes) (ByteMove.Reply (G := G)) α :=
  { onBytes k last with last := fun o s => (fun b => b || decide (Unequal s.1.1 s.2.1 ∨
      ¬ Matches s.1.1 (s.1.2.2.2.stored.map fun y => (y.1, y.2.1)))) <$> (onBytes k last).last o s }
def probedOf (last : α → State G → X Bool) :=
  Layer.comp { wire k α with last := fun o s => .ask (.inl .look) fun y => (fun b => (o, b || decide (¬ Matches s y.2))) <$> probe s }
    ((vault false (Party G → Bytes) (α × Bool)).comp (core fun o s => (o.2 || ·) <$> last o.1 s))
def big (M : ℕ) : ℕ := M + M ^ 2 / 2 ^ 29 + 1
def slack (v : Gains) (M : ℕ) : ℝ := max 0 (v.collide 2 (calls M) (1 / 2 ^ 512)) + (calls M : ℝ) ^ 2 / 2 ^ 513

def Met : Prop := ∀ (G : Setup) (k : Kit G) (n M : ℕ) (A : CombinedAdversary G), k.Ok → Sends Play.isOra A M →
  let own := 2 ^ 22 * (M + 2)
  Sends Approvals.isOra (met k n A) (2 ^ 7 * (M + 2)) ∧ (∀ v : Gains, v.Bounds Play.isOra A → (v.under id own).Bounds Approvals.isOra (met k n A)) ∧
    ∀ h, (∀ i, Law.Calls Play.isOra (A i) h) → ∀ i, Law.Calls Approvals.isOra (met k n A i) (h + own)
def Any (p : ∀ (G : Setup) (_ : Kit G) (α : Type), (α → State G → X Bool) → ByteAdversary G α → Gains → ℕ → Prop) : Prop :=
  ∀ G k α last B v M, Kit.Ok k → Gains.Bounds v ByteMove.isOra B → Sends ByteMove.isOra B M → p G k α last B v M
def Split : Prop := Any fun _ k _ last B v M => let n := calls (big M)
  Near ((gameOf k last).chance B) (Game.chance ((probedOf k last).comp ((safe k true).comp (kemGame k))) B)
    (max 0 (v.freshX 2 n 1 (1 / 2 ^ 512))) (max 0 (v.freshE 2 n 1 (1 / 2 ^ 512)) + 1 / 2 ^ 256)
def Counted : Prop := Any fun _ k _ last B v M => let C := (probedOf k last).run B
  (∀ pk, Fair [] (C pk)) ∧ (((v.under (2 * ·) (2 ^ 3 * (big M + 2))).under id 0).under (max · 1) 0).Bounds Sec.isOra C ∧
    Sends Sec.isOra C (2 ^ 30 * (big M + 2))
def Union : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (B : ByteAdversary G α), (∀ last, (shut k).chance ((probedOf k last).run B) ≤
    (shut k).chance ((above k last).run B) + (shut k).chance ((aboveKeyed k α).run B) + (shut k).chance ((aboveTied k α).run B)) ∧
  ∀ last l₁ l₂ : α → State G → X Bool, (∀ g a s, true ∈ (fixed g (last a s)).support →
      true ∈ (fixed g (l₁ a s)).support ∨ true ∈ (fixed g (l₂ a s)).support) →
    (∀ a s, Drawless (last a s) ∧ Drawless (l₁ a s) ∧ Drawless (l₂ a s)) →
    (shut k).chance ((above k last).run B) ≤ (shut k).chance ((above k l₁).run B) + (shut k).chance ((above k l₂).run B)
def ProbeLow : Prop := Any fun _ k α _ B v M => (shut k).chance ((aboveKeyed k α).run B) ≤ slack v (big M) ∧
  (shut k).chance ((aboveTied k α).run B) ≤ slack v M
def LowKeys : Prop := ∀ (G : Setup) (k : Kit G) (a : ℝ) (D : (Party G → Bytes) → Prog (Call G) Approvals.Reply (End G)) (v : Gains) (M : ℕ),
  k.Ok → 1 < a → a ≤ 2 ^ 16 → v.Bounds Approvals.isOra D → Sends Approvals.isOra D M →
  let B := (approvalLayer k fun o => tested o.1).run D; let w := v.under id (2 ^ 5 * (M + 2))
  (shut k).chance ((above k (lost 0)).run B) ≤ forging k a w (M + 2) (fun i => (·.2.1.2) <$> B i) + (checkError G + G.maxKeys / 2 ^ 146) +
    w.collide 2 (calls (M + 2)) (1 / 2 ^ 512) + slack w (M + 2)
def told (bad : RunSummary G → Prop) (o : LayerOutput G (End G)) (s : State G) : X Bool := o.1.2.1.elim (pure false) fun y => ByteBlame.ends bad y s
def LowNames : Prop := ∀ (G : Setup) (k : Kit G) (n M : ℕ) (A : CombinedAdversary G) (v : Gains), k.Ok → v.Bounds ByteMove.isOra (front k n A) →
  Sends ByteMove.isOra (front k n A) M → (shut k).chance ((above k (told (BlameFails 1))).run (front k n A)) ≤ blameError G + slack v M
def LowFinds : Prop := ∀ (G : Setup) (k : Kit G) (n M : ℕ) (A : CombinedAdversary G) (v : Gains), k.Ok → v.Bounds ByteMove.isOra (front k n A) →
  Sends ByteMove.isOra (front k n A) M → (shut k).chance ((above k (told fun y => ∃ x ∈ y.2.2.1, ¬ x.2.Nonempty)).run (front k n A)) ≤
    blameError G + n / 2 ^ (22.88 : ℝ) + max 0 (v.search 3 (calls M) (1 / 2 ^ 512)) + slack v M
def Watched : Prop := ∀ (G : Setup) (k : Kit G) (level n M : ℕ) (A : CombinedAdversary G) (v : Gains), k.Ok → v.Bounds Play.isOra A →
  Sends Play.isOra A M → (whole k level).chance (met k n A) ≤ (game k level).chance (front k n A) +
    2 * max 0 (v.search 2 (calls (2 ^ 10 * (M + 2))) (1 / 2 ^ 310))
end MoulinMajority.WithoutKeyFile.OnBytes
