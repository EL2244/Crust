import MoulinMajority.Sealed.Identify.Witness.Replay
import Common.Tools.Law
/-! # An empty finding has a chance above 0 -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop
open Shared.Games Moulin.Proof
variable {G : Setup} {V α : Type} {D : Form G V}

theorem law_full (z : Oracle G) (y : Oracle.Ans G z) : y ∈ (Oracle.law G z).support := by
  rcases z with z | z
  · cases z <;> exact PMF.mem_support_uniformOfFintype _
  · cases z
    case keyed k u => cases u <;> exact PMF.mem_support_uniformOfFintype _
    all_goals exact PMF.mem_support_uniformOfFintype _
theorem lazy_of_fixed {Z : Type} {R : Z → Type} (ν : (z : Z) → PMF (R z)) (g : (z : Z) → R z) (f : ∀ z, g z ∈ (ν z).support) (p : Prog Z R α) :
    ∀ (T : (z : Z) → Option (R z)), (∀ z v, T z = some v → v = g z) → ∀ a ∈ (fixed g p).support, a ∈ (lazy ν p T).support := by
  induction p with
  | ret b => exact fun _ _ _ m => m
  | draw q k ih =>
    intro T hT a m
    obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, mb, ih b T hT a m⟩
  | ask z k ih =>
    intro T hT a m
    unfold lazy
    split
    · rename_i v e
      obtain rfl := hT z v e
      exact ih _ T hT a m
    · refine (PMF.mem_support_bind_iff ..).2 ⟨g z, f z, ih _ _ (fun z' v e => ?_) a m⟩
      by_cases q : z' = z
      · subst q; rw [update_self] at e; exact (Option.some.inj e).symm
      · rw [update_of_ne q] at e; exact hT z' v e
theorem odds_pos (B : Cheaters D) (dec : Reader G) (n) (bad : RunSummary G → Prop) (o : (z : Oracle G) → Oracle.Ans G z) (y)
    (m : y ∈ (fixed o ((model D).play G.corrupt (B.joined dec n))).support) (u : bad y.1.1 ∧ y.1.1.1 ∈ y.2.log.pub.1 ∧ Budget y.2.log) : 0 < odds dec B n bad := by
  unfold odds Model.adv Env.Pr
  rw [Env.law_random]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (lazy_of_fixed _ o (fun z => law_full z _) _ _ (fun _ _ e => by cases e) _ ?_)) (PMF.apply_ne_top _ _)
  unfold Model.game
  rw [fixed_then]
  exact (PMF.mem_support_bind_iff ..).2 ⟨y, m, (PMF.mem_support_pure_iff ..).2 (eq_true u).symm⟩
theorem silent_occurs (u : Unnamed) : SilentOccurs := by
  obtain ⟨G, D, dec, a, g, j, S, -, -, -, -, pre, ⟨o, ho, hT⟩, all⟩ := u
  obtain ⟨W, y, m, r⟩ := all o ho hT
  refine ⟨G, D, dec, a, W, pre, odds_pos _ dec 1 _ o ((y.1.1, y.1.2.read), y.2) ?_ ?_⟩
  · rw [Model.play, fixed_then] at m ⊢
    obtain ⟨z, mz, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    refine (PMF.mem_support_bind_iff ..).2 ⟨z, mz, ?_⟩
    simp only [Cheaters.joined, Common.serve_map, fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩
  · obtain ⟨⟨⟨key, p, l, missed⟩, h⟩, c⟩ := y
    obtain ⟨k, b, e, -⟩ := r
    refine ⟨⟨(S, {}), by simp only [e]; exact .head _, by simp [Finding.Nonempty]⟩, k, b⟩
end MoulinMajority.Sealed.Identify
