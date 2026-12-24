import Nunatak.Band.Proof.Protocol.Games
/-! # The core bound

The real parties agree with the ideal ones until a false opening passes or a hidden string is met, by a question to `G` or
by an early request to the dealer; each of these has small chance. The ideal parties have the law of the lazy ones, which draw the hidden piece of an
attempt when they settle it, and those are the simulator above the online game (the coupling). -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

/-- The forger wins against the parties whose state carries a record. -/
def winX (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) (s : Pair) (strong : Bool)
    (r : (Bytes × Sig) × State M × Extra M) : ℝ≥0∞ := winR H E a s strong (r.1, r.2.1)

/-- **The coupling**: the lazy ideal parties win at most as often as the simulator above the online game. -/
def LazyCouples : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (M : Mac) (c : Corruption) (a : Rho × Mat) (s : Pair),
  s ∈ Stock.key.support → ∀ (named : Party → ModPair) (strong : Bool) (p : Prog (Empty ⊕ Ask M) (PReply M) (Bytes × Sig)),
  mean (lawWith (lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c)) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩))
      (winX H E a s strong) ≤
    mean (lawWith (hostO H E c a s named) p (simStart, [])) (winO H E a s strong)

theorem winR_le (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) (s : Pair) (strong : Bool)
    (r : (Bytes × Sig) × State M) : winR H E a s strong r ≤ 1 := ind_le_one _

/-- **The core bound, from the coupling.** -/
theorem core_of (hc : LazyCouples) : CoreBound := by
  intro H E M c a s hs named strong N n p hN hn
  set piece := piecesOf s c named
  set u0 : State M × Extra M := (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)
  have e0 : mean (lawWith (hostR H E c a s piece) p ⟨fun _ => none, [], []⟩) (winR H E a s strong) =
      mean (lawWith (hostX H E c a s piece) p u0) (winX H E a s strong) :=
    mean_hostR_eq H E c a s piece p u0 _
  have e1 := mean_hostX_le H E c a s piece p (F := winX H E a s strong) fun r => winR_le H E a s strong _
  have hbad : mean (lawWith (hostIX H E c a s piece) p u0) (fun r => ind (Bad r.2)) ≤
      N * (M.blocks / Fintype.card M.F) + n * δG := by
    calc mean (lawWith (hostIX H E c a s piece) p u0) (fun r => ind (Bad r.2))
        ≤ mean (lawWith (hostIX H E c a s piece) p u0) (fun r =>
            ind (∃ q ∈ r.2.2.records, q.Passes r.2.1) + ind (Met r.2)) :=
          mean_mono _ fun r _ => ind_or_le _ _
      _ = _ + _ := mean_add _ _ _
      _ ≤ _ := add_le_add (mac_le H E c a s piece p N hN) (met_le H E c a s piece p n hn)
  have e2 : mean (lawWith (hostIX H E c a s piece) p u0) (winX H E a s strong) =
      mean (lawWith (lazyHost H E c a s piece (aKernel a.2 c)) p u0) (winX H E a s strong) := by
    rw [hide_defer H E c a s piece (aKernel a.2 c) (aKernel_hide a.2 c) (a_prepInv H E c a s piece) p u0 rfl,
      mean_bind]
    refine mean_congr _ fun r _ => ?_
    rw [mean_map]
    refine (mean_congr _ fun v hv => ?_).trans (mean_const _ _)
    simp only [redraw, PMF.mem_support_map_iff] at hv
    obtain ⟨fs, -, rfl⟩ := hv
    rfl
  have e3 := hc H E M c a s hs named strong p
  have hδ : (n : ℝ≥0∞) * δG = n / 2 ^ 384 := by rw [div_eq_mul_inv]
  rw [e0]
  calc mean (lawWith (hostX H E c a s piece) p u0) (winX H E a s strong)
      ≤ mean (lawWith (hostIX H E c a s piece) p u0) (winX H E a s strong) +
          mean (lawWith (hostIX H E c a s piece) p u0) (fun r => ind (Bad r.2)) := e1
    _ ≤ mean (lawWith (hostO H E c a s named) p (simStart, [])) (winO H E a s strong) +
          (N * (M.blocks / Fintype.card M.F) + n * δG) := by
        rw [e2]; exact add_le_add e3 hbad
    _ = _ := by rw [hδ]

/-- **The reduction**, from the coupling. -/
theorem reduces_of_couples (hc : LazyCouples) : Reduces := reduces_of_core (core_of hc)
end Nunatak.Band.Protocol
