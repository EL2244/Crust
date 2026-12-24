import Nunatak.Band.Proof.Protocol.CoupleInv
/-! # The coupling, from its steps

If every step of the lazy parties is coupled with the same step of the simulator above the online game, with equal
answers and the invariant kept, then the runs are coupled, and the forger wins as often in both. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

theorem spent_zero' {Q : Type} {R : Q → Type} {α : Type} (p : Prog Q R α) : p.Spent (fun _ => 0) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩

/-- Every step is coupled. -/
def StepCouples (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (named : Party → ModPair) : Prop :=
  ∀ (x : Empty ⊕ Ask M) (u : State M × Extra M) (v : SimState M × Log),
    CInv H E c a s (piecesOf s c named) u v →
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c) x u) (hostO H E c a s named x v)

/-- **The coupling, from its steps.** -/
theorem lazy_couples_of (h : ∀ (H : Bytes → Out) (E : Rho → Mat) (M : Mac) (c : Corruption) (a : Rho × Mat) (s : Pair),
    s ∈ Stock.key.support → ∀ (named : Party → ModPair), StepCouples (M := M) H E c a s named) : LazyCouples := by
  intro H E M c a s hs named strong p
  have hc := Coupled.run (Inv := fun _ u v => CInv H E c a s (piecesOf s c named) u v) (c := fun _ => 0) (κ := 1)
    (δ := 0) le_rfl (fun x u v n _ hi => by simpa using h H E M c a s hs named x u v hi) (spent_zero' p)
    (cinv_start H E c a s (piecesOf s c named))
  have := hc (winX H E a s strong) (winO H E a s strong) (fun r => ind_le_one _) fun r r' hr => by
    obtain ⟨e, m, hi⟩ := hr
    simp only [winX, winR, winO, e, hi.log]
    rfl
  simpa using this

/-- **The reduction, from the coupling of the steps.** -/
theorem reduces_of_steps (h : ∀ (H : Bytes → Out) (E : Rho → Mat) (M : Mac) (c : Corruption) (a : Rho × Mat) (s : Pair),
    s ∈ Stock.key.support → ∀ (named : Party → ModPair), StepCouples (M := M) H E c a s named) : Reduces :=
  reduces_of_couples (lazy_couples_of h)
end Nunatak.Band.Protocol
