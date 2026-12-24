import Graupel.Keygen.Quantum.Statement.Late
import Graupel.Keygen.Links.Proof.Plan
/-! # The plan for rounds 23 to 32

Before a reply with openings the game reads G at the points of corrupt parties and logs what it read. It loses if two logged
points under one label have one first part. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links
open Common.Channels (win)
open scoped ENNReal
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)

abbrev Log := List ((Digest × Party × Digest) × Digest)
def Clash (l : Log) : Prop := ∃ a ∈ l, ∃ b ∈ l, a.1.1 = b.1.1 ∧ a.1.2.1 = b.1.2.1 ∧ a.1.2.2 ≠ b.1.2.2 ∧ a.2 = b.2
def watch (s : Digest) : Part → Steps Λ Log
  | .openings r => (fun y : Party → Vow => (C.filter (·.val < N)).toList.map fun j => ((s, j, r j), (y j).1)) <$>
      among (fun j => j ∈ C ∧ j.val < N) fun j => prim (.G (s, j, r j))
  | _ => pure []
def logging : (x : Links.Call Λ T N F ⊕ Names) → (Bool × Floor Λ T N F) × Log →
    Steps Λ (Tamper.Named (Links.Call.Ans Λ T N F) Names x × (Bool × Floor Λ T N F) × Log)
  | .inl (.inr (.inr (.inr (i, .reply p sealed tags)))), u => do
    let l ← watch N C (Λ.sid (u.1.2.1 i).hist.1) (p.cut N)
    (fun r => (r.1, r.2, l ++ u.2)) <$> upper Λ T N C loads F (.inl (.inr (.inr (.inr (i, .reply p sealed tags))))) u.1
  | x, u => (fun r => (r.1, r.2, u.2)) <$> upper Λ T N C loads F x u.1
variable {T N C loads F} in
def watched (A : Links.Adversary Λ T N C loads F) : Steps Λ Prop := do
  let r ← (A ()).serve (logging T N C loads F) ((false, Seat.blank, firstConfig T N C F, []), [])
  (· ∧ ¬ Clash r.2.2) <$> closing Λ T N F r.1 r.2.1.2
/-- The chance to win beside the last store, whose own flag is not read. -/
def lastOpen (v : Links.Early) (Z : Steps Λ Prop) : ℝ≥0∞ :=
  mean (lawWith (both (ro dist) (Mid.answer N C v)) Z (fun _ => none, .init v)) fun r => ind r.1
/-- From the real game to the last store. -/
def Hops : Prop := ∀ Λ T N C loads (E : Evaluator) (F : Primitives E) (A : Links.Adversary Λ T N C loads F) (q d h M : ℕ),
  T ≤ N → N ≤ 128 → Acts mark q d h A → Sends mark A M →
  Near ((wire Λ T N C loads F).chance N C A) (mean (unif Links.Early) (lastOpen N C · (watched A))).toReal (root q d h M) (extra q d h M)
/-- The last store gives no more than the simulator in the ideal game, for every program. -/
def Simulates : Prop := ∀ Λ T N C loads (E : Evaluator) (F : Primitives E) (A : Links.Adversary Λ T N C loads F), T ≤ N → N ≤ 128 →
  mean (unif Links.Early) (lastOpen N C · (watched A)) ≤ .ofReal (Whole.forge T N C loads F (simulate T N C F A))
end Graupel.Keygen.Quantum.Late
