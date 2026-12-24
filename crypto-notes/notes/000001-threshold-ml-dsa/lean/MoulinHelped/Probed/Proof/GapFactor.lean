import MoulinHelped.Proof.Fast.GapFactor
open Common.Hop Moulin.Proof.Box MoulinHelped.Brief
noncomputable section
namespace MoulinHelped.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Brief (Caller Box)
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Oracles}

/-- One move of Factor. -/
theorem factor_step (parts : Parts) {z : Bool} {pad : Pad G} {h : Brief.Host G} (aim : Aim G) (acts : Acts g z pad h) (opens : Opens h) (x : Move G)
    (w : World G) (s : State G) (u) (F : x.Reply × St G → ℝ≥0∞) (F' : x.Reply × St G × Brief.Box G → ℝ≥0∞)
    (dead : ∀ r (y : St G), y.2.2 = true → F (r, y) = 0) (dead' : ∀ r (y : St G × Brief.Box G), y.1.2.2 = true → F' (r, y) = 0)
    (rel : ∀ r (y : St G) (y' : St G × Brief.Box G), (y.2.2 = false ∧ ∃ u, y' = ((y.1, blank y.2.1, false), boxOf y.2.1 u)) → F (r, y) = F' (r, y')) :
    avg (stepAt g (plainHooks (fun _ => drawWideMask) pad) aim x (w, s, false)) F = avg (kernel g z aim h x ((w, blank s, false), boxOf s u)) F' := by
  let η : Hooks G Box.X := plainHooks (fun _ => drawWideMask) pad
  show avg (stepAt g η aim x (w, s, false)) F = _
  have enter {a κ I} (f : Response G → x.Reply) (w₁ : World G) (u) : avg (entersAt g η a κ I f (w₁, s, false)) F =
      avg (entersAt g mute a κ I f (w₁, blank s, false)) fun r => F' (r.1, r.2, boxOf s u) := by
    have t := still_enter (g := g) pad (w₁.entryAt I a κ) s
    rw [entersAt, entersAt, Up.mean_map, Up.mean_map, t.1, Up.mean_map]
    exact Up.mean_congr _ fun r hr => rel _ (w₁, r.2, false) _ ⟨rfl, u, by rw [boxOf_eq (t.2 r hr)]⟩
  rw [stepAt_eq parts, kernel_eq, Up.mean_bind, Up.mean_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [restOn, Up.mean_map]
  cases y with
  | said r w' => exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel r (w', s, false) _ ⟨rfl, u, rfl⟩).symm))
  | late y f =>
    simp only [rest, restAt, Bool.false_eq_true, if_false]
    rw [lawWith_map, late_eq acts, Up.mean_map, Up.mean_map, Up.mean_map]
    exact congrArg _ (funext fun r => rel _ (w, r.2, false) _ ⟨rfl, u, rfl⟩)
  | pass w' a κ f =>
    simp only [rest, restAt, firstLaw_eq, enters_eq]
    rcases a.transcript.sid with _ | I
    · exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel _ (w', s, false) _ ⟨rfl, u, rfl⟩).symm))
    simp only [Option.elim, Bool.false_eq_true, false_or]
    by_cases c : (w'.committed.lookup I).isSome
    · rw [if_pos c, if_pos c, lawWith_sample, Up.mean_map, PMF.pure_bind]
      exact enter f w' u
    rw [if_neg c, if_neg c]
    by_cases sd : w'.Sound Task.plan a.transcript
    · rw [if_neg (not_not.2 sd)]
      refine Eq.symm ((Up.mean_bind ..).trans ((Up.mean_congr _ fun e he => ?_).trans (Up.mean_const ..)))
      obtain ⟨u', rfl⟩ := opens _ _ e he
      rw [lawWith_sample, Up.mean_map, Up.mean_bind, Up.mean_bind, firstAt, firstAt, if_pos sd, if_pos sd, Up.mean_map, Up.mean_map]
      exact congrArg _ (funext fun v => (enter f _ u').symm)
    · rw [if_pos sd, lawWith_sample, Up.mean_map]
      exact ((Up.mean_congr _ fun r hr => dead r.1 r.2 (passes_lost (.inr sd) r hr)).trans (Up.mean_const ..)).trans
        ((Up.mean_congr _ fun r hr => dead' _ _ (passes_lost (.inr sd) r hr)).trans (Up.mean_const ..)).symm
end MoulinHelped.Gap
