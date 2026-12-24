import LowerBounds.Resharing.Witness.Controls
/-! # One party fewer does not forge in the small resharing

In the mode `reveal` the small system lies in the class, and `N - 2f = 1` party forges with the network (`witness`). On the
schedule of that attack the network alone sees one share, and forges with chance at most `1/|K|`. -/
noncomputable section
namespace LowerBounds.Resharing.Toy
open Classical
open scoped ENNReal
variable {K : Type} [Field K] [Fintype K]

/-- The view of the network depends on the world through the share of the late party alone. -/
theorem view_alone (z : Fin 3) (x y : K × K) (hxy : share x z = share y z) :
    (sys K .reveal).view ∅ (late {z}) (world .reveal x) = (sys K .reveal).view ∅ (late {z}) (world .reveal y) := by
  have none (l : List (Msg (T K))) : l.filter (From (T := T K) ∅) = [] :=
    List.filter_eq_nil_iff.2 fun m _ => by simp [From]
  have card (a b : Fin 3) (h : a ≠ b) :
      2 ≤ (Finset.univ.filter (Said (K := K) [(.new a, .none), (.new b, .none)])).card := by
    rw [← Finset.card_pair h]
    exact Finset.card_le_card fun j hj => by simpa [Said] using hj
  simp only [System.view, none]
  congr 1
  · fin_cases z <;>
      simp [sys, System.atD, late, rest, runFor, Schedule.at, Cfg.apply, rule, stepNew, stepOld, world, need, card, idealSign]
  · fin_cases z <;>
      simp [sys, System.atD, late, rest, runFor, Schedule.at, Cfg.apply, rule, stepNew, stepOld, world, need, card,
        List.finRange, List.filter_cons, Said] <;> simpa using hxy
  all_goals exact funext fun ⟨_, hi⟩ => absurd hi (Finset.notMem_empty _)

/-- **One party fewer fails.** On the schedule that keeps `z` late, an attacker with the network and no party, which
computes without bound on its view, forges with chance at most `1/|K|`. -/
theorem network_alone (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (z : Fin 3)
    (A : View (T K) ∅ → (T K).Coins → Option K) :
    (sys K .reveal).forges ∅ (late {z}) () A ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  rw [System.forges, Pr_sys]
  refine guess_bound z (by fin_cases z <;> norm_num [pt] <;> assumption) _
    (fun s => A ((sys K .reveal).view ∅ (late {z}) (world .reveal (s, 0))) coins) ?_
  rintro x ⟨s, hs', hv⟩
  rw [← view_alone z x (share x z, 0) (by simp [share]), hs']
  simpa [sys, world] using hv

end LowerBounds.Resharing.Toy
