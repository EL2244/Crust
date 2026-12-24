import Nunatak.Proof.Protocol.Couple.Step2
import Nunatak.Proof.Protocol.Couple.Batch
import Nunatak.Proof.Protocol.UntilBad
import Nunatak.Proof.Protocol.Keys
import Nunatak.Proof.Protocol.Presample
import Nunatak.Proof.Protocol.Core
/-! # The core bound from the four parts

The real parties agree with the ideal ones until a false value passes (UntilBad); a false value passes with small chance
(Keys); the ideal parties are coupled with the simulator over the online game with the hidden attempt pieces drawn at
preparation (Couple); and drawing those pieces early changes nothing (Presample). -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open scoped ENNReal

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

/-- The step couplings that the run needs. -/
def StepCoupled : Prop := ∀ (x : Ask M) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece),
  Inv H E c a s piece u v →
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr x) u) (hostP H E c a s named (.inr x) v)

theorem win_le (strong : Bool) (r : (Bytes × Sig) × State M × Extra M)
    (r' : (Bytes × Sig) × (SimState M × Nunatak.State) × List AttemptPiece) (e : r.1 = r'.1)
    (hi : Inv H E c a s piece r.2 r'.2) :
    winR H E a s strong (r.1, r.2.1) ≤ winO H E a s strong (r'.1, r'.2.1) := by
  simp only [winR, winO]
  refine ind_mono fun ⟨hacc, hlog⟩ => ⟨e ▸ hacc, ?_, hi.stopped⟩
  rw [← e]
  cases strong
  · simp only [Bool.false_eq_true, if_false] at hlog ⊢
    exact fun hm => hlog (hi.log1 _ hm)
  · simp only [if_true] at hlog ⊢
    exact fun hm => hlog (hi.log2 _ _ hm)

/-- **The core bound, given the step couplings.** -/
theorem core_of (strong : Bool) (N : ℕ) (p : Prog (Empty ⊕ Ask M) (PReply M) (Bytes × Sig))
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isRequest) N)
    (hst : StepCoupled (M := M) H E c a s (piecesOf s c named) named) :
    mean (lawWith (hostR H E c a s (piecesOf s c named)) p ⟨[], [], [], []⟩) (winR H E a s strong) ≤
      mean (lawWith (hostO H E c a s named) p (simStart, Nunatak.State.empty)) (winO H E a s strong) +
        N * (1 / (q : ℝ≥0∞) ^ 9 + M.blocks / Fintype.card M.F) := by
  set piece := piecesOf s c named
  have e1 := mean_hostR_eq H E c a s piece p (⟨[], [], [], []⟩, ⟨[], []⟩) (winR H E a s strong)
  have e2 := mean_hostX_le H E c a s piece p (⟨[], [], [], []⟩, ⟨[], []⟩)
    (F := fun r => winR H E a s strong (r.1, r.2.1)) (fun r => ind_le_one _)
  have e3 := bad_le H E c a s piece p N hp
  have e4 := mean_coupled H E c a s piece named (fun x u v hi => by
      rcases x with y | x
      · exact y.elim
      · exact hst x u v hi) p (inv_start H E c a s piece)
    (fun r => winR H E a s strong (r.1, r.2.1)) (fun r' => winO H E a s strong (r'.1, r'.2.1))
    (fun r => ind_le_one _) (fun r r' e hi => win_le H E c a s piece strong r r' e hi)
  have e5 := hostP_mean (H := H) (E := E) (c := c) (a := a) (s := s) (named := named) p (winO H E a s strong)
  simp only [simStart] at e4 ⊢
  rw [e1, e5]
  calc _ ≤ _ := e2
    _ ≤ _ := add_le_add e4 e3
end Nunatak.Protocol
