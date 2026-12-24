import Ml87.Glaze.Common.Ladder.Proof.Verify
-- A copy of a part of `Common.Ladder.Proof.Forgery` at the constants of ML-DSA-87.
/-! # Key-only forgery, on a real key and on a uniform key -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {W : World}

/-- The key-only game is the real side of the distinguisher. -/
theorem nma_eq (full : Bool) (χ : PMF Pair) (ω : ℕ) (B : KeyOnly W) : W.nma full χ ω B =
    W.env.Pr (do let a ← W.matrix; toMlwe W full ω B a (image a.2 (← sample χ))) := by
  simp only [World.nma, SigScheme.nma, World.mldsa, toMlwe, bind_assoc, pure_bind, of_shown]
/-- On a uniform key, a forgery solves SelfTargetMSIS. -/
theorem uniform_le (hW : W.Consistent) (full : Bool) (ω : ℕ) (B : KeyOnly W) :
    W.env.Pr (do let a ← W.matrix; toMlwe W full ω B a (← sample (unif _))) ≤ W.stmsis87 (toStmsis W full B) := by
  refine pr_mono _ fun st => win_bind_mono _ _ _ fun a _ => win_bind_mono _ _ _ fun t _ => ?_
  simp only [toMlwe, toStmsis, bind_assoc]
  refine win_bind_mono _ _ _ fun f _ => ?_
  have := accepts_le hW ω (.of a.1 t.1) f.1.1 f.1.2 f.2 True (fun mu w1 _ c => mu.length = 64 ∧ size (centred f.1.2.z) ≤ 769537 ∧
    size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (a.1.2.app f.1.2.z - scale c t.1))) ≤ 769537)
    fun mu o hmu hz _ => ⟨hmu, by omega, solves _ _ _ _⟩
  simp only [and_true, bind_pure] at this
  simpa only [pure_bind] using this
end Common.Ladder
