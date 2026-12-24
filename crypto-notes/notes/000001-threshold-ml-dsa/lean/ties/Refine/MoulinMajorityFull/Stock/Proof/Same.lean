import Refine.MoulinMajorityFull.Stock.Proof.Private
import Refine.MoulinMajorityFull.Stock.Proof.Top
/-! # The solvers and the game behind the relay read only the distribution of the attacker -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority
open scoped ENNReal
variable {G : Setup} {U : Type}

theorem behind_draw (k : Kit G) (N : ℕ) (p : PMF U) (B : U → Attacker G (Named G)) :
    ENNReal.ofReal (behind k N fun i => .draw p fun u => B u i) = ∑' u, p u * ENNReal.ofReal (behind k N (B u)) := by
  unfold behind
  rw [chance_same _ (run_draw _ p B), chance_draw]

theorem solved_same {k : Kit G} {N : ℕ} {A A' : Attacker G (Named G)} (h : ∀ i, (A i).Same (A' i)) {Y Z : ℝ}
    (hS : Solved k N A Y Z) : Solved k N A' Y Z := by
  have h2 (i) : (OnBytes.front k 0 (adversary k N A) i).Same (OnBytes.front k 0 (adversary k N A') i) := by
    refine run_same _ (fun j => ?_) i
    rw [met_adversary, met_adversary]
    exact (run_same _ h j).left _
  unfold Solved at hS ⊢
  generalize OnBytes.front k 0 (adversary k N A) = B at h2 hS
  generalize OnBytes.front k 0 (adversary k N A') = B' at h2
  refine ⟨le_of_eq_of_le ?_ hS.1, fun κ hκ => le_of_eq_of_le ?_ (hS.2 κ hκ)⟩
  · have h3 := run_same (ManyKeys.toMany k) (run_same (safe k false) (run_same (OnBytes.probed k 0) h2))
    unfold ManyKeys.advantage ManyKeys.cca
    rw [chance_same _ h3, chance_same (ManyKeys.game _ _ _ false) h3]
  · have h3 (i) : (MoulinMajority.reduced (k := k) (fun i => (·.2.1.2) <$> B i) i).Same
        (MoulinMajority.reduced (k := k) (fun i => (·.2.1.2) <$> B' i) i) := run_same _ (fun j => (h2 j).map _) i
    generalize MoulinMajority.reduced (k := k) (fun i => (·.2.1.2) <$> B i) = C at h3
    generalize MoulinMajority.reduced (k := k) (fun i => (·.2.1.2) <$> B' i) = C' at h3
    have h4 := run_same (Reduction.keyFree G.caps) (run_same (Reduction.oneKey G.caps κ) (run_same (simulator G) h3))
    generalize (Reduction.keyFree G.caps).run ((Reduction.oneKey G.caps κ).run ((simulator G).run C)) = D at h4
    generalize (Reduction.keyFree G.caps).run ((Reduction.oneKey G.caps κ).run ((simulator G).run C')) = D' at h4
    have h5 := run_same (Reduction.toMLWE G.caps) h4
    have h6 := run_same (Reduction.toSelfTarget G.caps) h4
    generalize (Reduction.toMLWE G.caps).run D = F at h5
    generalize (Reduction.toMLWE G.caps).run D' = F' at h5
    generalize (Reduction.toSelfTarget G.caps).run D = S at h6
    generalize (Reduction.toSelfTarget G.caps).run D' = S' at h6
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold Chain.mlwe Common.odds
      rw [(Prog.Same.right _ fun A => Prog.Same.right _ fun s => h5 (A, image A s)).fixed_eq,
        (Prog.Same.right (sample (unif _)) h5).fixed_eq]
    · unfold Shared.Gauss.selfTarget Pr
      rw [law_eq_lazy, law_eq_lazy, (Prog.Same.right (sample (unif _)) fun x => (h6 x).left _).lazy_eq]

end Refine.MoulinMajorityFull.Stock
