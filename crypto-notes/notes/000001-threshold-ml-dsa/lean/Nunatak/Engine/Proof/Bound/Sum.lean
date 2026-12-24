import Nunatak.Engine.Proof.Bound.Game
/-! # The chance of a slip is the sum over its kinds

A run with a slip has a first one, of one kind. So the chance of a slip is at most the sum over the kinds of the chance that
the first slip is of that kind, and `BadBound` follows from the claims on each kind. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal

/-- The kinds of slip. -/
def kinds : Finset SlipKind := {.fresh, .clash, .key, .part, .coin, .dealerRel, .signerRel}

theorem ind_bad_le {F : Field₂} {M : EtaMac} (z : RState F M) :
    ind (Bad z) ≤ ∑ k ∈ kinds, ind (z.slips.head? = some k) := by
  unfold Bad
  rcases h : z.slips with _ | ⟨k, l⟩
  · simp
  · rw [ind_pos (by simp)]
    refine le_trans (le_of_eq (ind_pos rfl).symm) (Finset.single_le_sum (f := fun k' => ind (some k = some k'))
      (fun _ _ => zero_le') (by cases k <;> simp [kinds]))

section
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (c : Corruption)
  (Fpr : PairKey → Sid → Seed F M)

theorem outer_bad_le (B : Forger F M (Wp H expandA)) :
    outer H expandA c Fpr Bad B ≤ ∑ k ∈ kinds, outer H expandA c Fpr (fun z => z.slips.head? = some k) B := by
  unfold outer inner
  calc _ ≤ mean (fixed (fun e => Empty.elim e) (Wp H expandA).matrix) fun a => mean Stock.key fun s =>
        mean (fixed (fun e => Empty.elim e) (B.first (a, image a.2 s))) fun y =>
          mean (lawWith (engHost H expandA c Fpr a s (pieceOfNamed c s y.1) y.2.1) (B.rest y.2.2) runStart)
            fun r => ∑ k ∈ kinds, ind (r.2.1.1.slips.head? = some k) :=
        mean_mono _ fun a _ => mean_mono _ fun s _ => mean_mono _ fun y _ => mean_mono _ fun r _ => ind_bad_le _
    _ = _ := by simp only [mean_sum]
end

theorem outer_ne_top {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (c : Corruption)
    (Fpr : PairKey → Sid → Seed F M) (B : Forger F M (Wp H expandA)) (E : RState F M → Prop) :
    outer H expandA c Fpr E B ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  unfold outer
  refine mean_le _ fun a _ => mean_le _ fun s _ => mean_le _ fun y _ => ?_
  unfold inner
  exact mean_le _ fun r _ => ind_le_one _

/-- **The sum over the kinds**: the claims on each kind of first slip give `BadBound`. -/
theorem badBound_of_first (h : ∀ k, FirstSlip k) : BadBound := by
  intro _ H expandA F M Fpr strong c B b hB
  show (Wp H expandA).Pr (badGame (Wp H expandA) c Fpr strong B) ≤ slipBound F b
  rw [pr_badGame]
  have hk : ∀ k, (outer H expandA c Fpr (fun z => z.slips.head? = some k) B).toReal ≤ kindBound F b k := fun k => by
    have := h k H expandA F M Fpr c B b hB
    dsimp only at this
    rwa [pr_slipGame H expandA c Fpr B k] at this
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun k _ => outer_ne_top H expandA c Fpr B _)
    (outer_bad_le H expandA c Fpr B)).trans ?_
  rw [ENNReal.toReal_sum fun k _ => outer_ne_top H expandA c Fpr B _]
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  simp [kinds, slipBound]
  ring
end Nunatak.Engine.Bound
