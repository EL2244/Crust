import MoulinMajority.Sealed.Adaptive.Moves.Tables.Par
/-! # The steps together -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

set_option exponentiation.threshold 2100
variable {T : Site} {K : MoulinMajority.Kem} {win : Goal (layered (gear K G)) α}
theorem via_run {Z : Type} {V : Z → Type} (r : (z : Mixed G) → Prog Z V (Mixed.Ans G z)) (w : Pinned G) (A y) :
    (parRun T K w win call A y).via r = parRun T K w win r A y :=
  (via_parRun ..).trans (congrArg (parRun T K w win · A y) (funext fun z => bind_pure (r z)))
theorem lazy_never {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : Leaves (¬ ·) p) (t) : lazy ν p t True = 0 := by
  induction p generalizing t with
  | ret a => exact PMF.pure_apply_of_ne _ _ fun e => h (e ▸ trivial)
  | draw q k ih => simp only [lazy, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
  | ask z k ih =>
    unfold lazy
    cases t z with
    | some v => exact ih v (h v) t
    | none => simp only [PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
theorem bind_le_add {p : PMF β} {f f' : β → PMF Prop} {ε : ℝ≥0∞} (h : ∀ b, f b True ≤ f' b True + ε) : p.bind f True ≤ p.bind f' True + ε :=
  (bind_le (ε := fun _ => ε) h).trans_eq (congrArg _ (avg_const ..))
theorem swapped (h : Swaps) (hG : G.Fit) (co : ∀ ρ, (T.context ρ).length = 96) (A) :
    parChance T K win (Octet.law G) (onLeft T) A ≤ parChance T K win (Broad.law G) (onRight T) A + 1 / 2 ^ 1900 := by
  rw [parChance, parChance, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 2 ^ 1900 by positivity), ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (bind_le_add fun u => bind_le_add fun hedge => bind_le_add fun x => bind_le_add fun c => ?_)
  by_cases g : Pinned.Good (G := G) (publicKeys (gear K G) x, c)
  · have := h G T _ hG co g (parRun T K (publicKeys (gear K G) x, c) win call A (dealt' K u hedge x))
    rw [via_run, via_run] at this; exact this
  · refine le_trans (le_of_eq (lazy_never _ ?_ _)) zero_le
    exact Rule.leaves_bind (Rule.leaves_true _) fun e _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ u => g u.1
theorem reach_le (a : Draws) (d : Swaps) (e : Relayed') (hG : G.Fit) (ev : T.Even K) (sw : Seemly win) (A) :
    reach T K win A ≤ chance (gear K G) win ((relay T K G α).run A) + byteTerm K G := by
  refine (a G T K α win A ev).trans ((add_le_add ((swapped d hG ev.1 A).trans (add_le_add (e G T K α win A sw) le_rfl)) le_rfl).trans_eq ?_)
  unfold byteTerm
  generalize (1 / 2 ^ 1900 : ℝ) = x; generalize (G.n : ℝ) ^ 2 * (sameKey K + 1 / 2 ^ 512) = y; ring
theorem toProcess_of (a : Draws) (d : Swaps) (e : Relayed') : ToProcess := fun _ _ _ hG ev =>
  ⟨reach_le a d e hG ev seemly_forged, reach_le a d e hG ev seemly_exposed⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
