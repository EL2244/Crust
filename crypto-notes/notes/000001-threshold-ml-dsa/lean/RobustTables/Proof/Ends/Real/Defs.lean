import RobustTables.Proof.Ends.Hosts

/-! # The low game with a further state for the noises, and the steps to the real board -/
noncomputable section
namespace RobustTables.Ends.Real
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinTables.Wire.Ends (State Inv)
open MoulinTables.Wire.Ends.Real (low Both Noises hostBy)
open Firm Boards
open scoped ENNReal
variable {p : Profile} {X : Firm p} (g : Bytes → Out) (N : Drawing X.R) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

/-- The law of the noise of one party. -/
def drawOf (s : Both X.R) (a : Name) (j : p.Party) : PMF Pair := N (s.1.at' (some (.attempt a))) a (s.2.nonces a).x j
/-- All noises are drawn at the first Commit. -/
def soonBy (j : p.Party) (a : Name) (s : Both X.R) (y : Noises p) : PMF (Pair × Noises p) :=
  (if a ∈ s.1.book.committed then .pure y else (each p.N fun l => if l ∈ C then pure 0 else drawOf N s a l).map (update y a)).map fun y => (y a j, y)
/-- A host for the moves on messages with a further state. -/
abbrev Wired (X : Firm p) (σ : Type) := (x : Bytes ⊕ Wire.Move X.R) → (Both X.R × Cells X) × σ →
  PMF (Two (fun _ => Out) Wire.Move.Reply x × (Both X.R × Cells X) × σ)
/-- The low game over such a host. The other moves leave the desk, the vault and the further state as they are. -/
def dress {σ : Type} (H : Wired X σ) : (x : Bytes ⊕ X.Low) → (Spare × Seen p) × (Both X.R × Cells X) × σ →
    PMF (Two (fun _ => Out) Low.Reply x × (Spare × Seen p) × (Both X.R × Cells X) × σ)
  | .inl z, u => (H (.inl z) u.2).map fun r => (r.1, u.1, r.2)
  | .inr (.wire x), u => if Lets u.1.1 u.2.1.1.1 x then (H (.inr x) u.2).map fun r => (r.1, (past u.1.1 x, noted u.1.2 r.2.1.1.1 x r.1), r.2)
      else .pure (refusal x, u)
  | .inr x, u => (lawWith (low g) (lowMove C' (Wire.move ∅ C' 0 key) key x (u.1.1, ⟨u.2.1.1.1, u.1.2⟩, u.2.1.1.2)) u.2.1.2).map
      fun r => (r.1.1, (r.1.2.1, u.1.2), (u.2.1.1, r.2), u.2.2)

/-- **The low game with late draws is the one with early draws.** -/
def PartAhead : Prop := ∀ (p : Profile) (X : Firm p) (g : Bytes → Out) (N : Drawing X.R) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (α : Type)
  (A : X.LowPlayer α) (t : Cells X) (φ : α → X.Core → Vault p → ℝ≥0∞),
  mean (lawWith (lowBy g C' key (moveBy N C C' Q key)) A (({}, {}, {}), t)) (fun r => φ r.1 r.2.1.2.1 r.2.1.2.2) =
    mean (lawWith (dress g C' key (hostBy g C C' Q key (soonBy N C))) A (({}, fun _ _ => none), (({}, {}), t), 0)) fun r =>
      φ r.1 ⟨r.2.2.1.1.1, r.2.1.2⟩ r.2.2.1.1.2
/-- **Each move on messages keeps the invariant beside the real board.** -/
def PartKeeps : Prop := ∀ (p : Profile) (X : Firm p) (g : Bytes → Out) (N : Drawing X.R) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (x : Wire.Move X.R)
  (s : State X.R) (B : Board X.R) (T : Cells X), Inv C g key s B → B.set = (fun _ => none) →
  ∀ o ∈ (lawWith (Wire.Ends.Real.below g C C') (outerBy N C C' Q key x s) (B, T)).support, Inv C g key o.1.2 o.2.1 ∧ o.2.1.set = fun _ => none

end RobustTables.Ends.Real
