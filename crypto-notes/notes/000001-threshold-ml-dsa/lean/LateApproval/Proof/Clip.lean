import LateApproval.Proof.Plan
import MoulinTables.Proof.Early.Defs
import MoulinTables.Proof.Small

/-! # The coin is cut, and the abort on large errors is dropped -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Chain
open MoulinCores (Chal)
open scoped ENNReal
variable {F : Form} {p : Profile} {ball : Seed → Out} {k : Public}

theorem short_zero (c : Chal) : ShortShift (shift c 0) := by
  have a : scale c (0 : Vec 5 ℤ) = 0 := funext fun i => by simp [scale, ringMul]
  have b : scale c (0 : Vec 6 ℤ) = 0 := funext fun i => by simp [scale, ringMul]
  simp [ShortShift, shift, a, b, size]
/-- With small errors the rate is under the cut. -/
theorem clip_eq (ok : F.Ok) {r φ c} (h : Fit c) (h₁ : F.Small₁ r c) (h₂ : F.Small₂ φ) (D v) : clipTest F r φ c D v = coinTest F r φ c D v := by
  have := (ok.verdict 0 0 r φ c D h (short_zero c) h₁ h₂).2.1.2
  simp only [clipTest, coinTest, most, min_eq_left this]
theorem clip_walk (ok : F.Ok) (s : Early F p) (l : Listing p) (xs : List Position) (live plans) (f g : Option _ → ℝ≥0∞) (h₀ : f none = 0)
    (h : ∀ w, f (some w) ≤ g (some w)) :
    mean (earlyWalk ball k (coinTest F) True s l xs live plans) f ≤ mean (earlyWalk ball k (clipTest F) False s l xs live plans) g := by
  induction xs generalizing live plans f g with
  | nil => simpa only [earlyWalk, mean_pure'] using h _
  | cons x xs ih =>
    have go (live plans) (u) : mean (Option.map u <$> earlyWalk ball k (coinTest F) True s l xs live plans) f ≤
        mean (Option.map u <$> earlyWalk ball k (clipTest F) False s l xs live plans) g := by
      simp only [mean_map']
      exact ih _ _ _ _ h₀ fun w => h _
    cases live with
    | false =>
      simp only [earlyWalk, mean_bind', Bool.false_eq_true, if_false, Option.elim_none]
      exact mean_mono _ fun y _ => mean_mono _ fun o _ => go ..
    | true =>
      simp only [earlyWalk, mean_bind', mean_pure', if_true, true_and, false_and, if_false]
      refine mean_mono _ fun y _ => ?_
      cases c : pickOf ball (s.values x.attempt) with
      | none => exact go ..
      | some c' =>
        simp only [Option.elim_some]
        split_ifs with sm
        · simp only [mean_bind', clip_eq ok (fit_pickOf c) sm.1 sm.2]
          exact mean_mono _ fun D _ => mean_mono _ fun z _ => go ..
        · exact ((mean_pure' ..).trans h₀).trans_le zero_le

theorem stepClip : StepClip := fun F p N ball k ok D => by
  have := couple (no := fun x => (x.refuse, [])) (no' := fun x => (x.refuse, [])) (ok := fun x (t : Early F p) => t.seen.Allows N x)
    (ok' := fun x (t : Early F p) => t.seen.Allows N x) (h := earlyAnswer ball k (coinTest F) True) (h' := earlyAnswer ball k (clipTest F) False)
    (fun s μ => μ = .pure s) (fun x s μ e hx t ht => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 (e ▸ ht); exact hx)
    (fun x s μ e _ g G le => ?_) D {} _ rfl
  · simp only [Run.odds, ← mean_ind]
    rw [mean_pure] at this
    exact ENNReal.toReal_mono (mean_ind_ne_top _ _) this
  have le (r : x.Shown × Option (Early F p)) : Option.elim r.2 0 (g r.1) ≤ Option.elim r.2 0 (G r.1) := by
    obtain ⟨r, _ | t⟩ := r
    · exact le_rfl
    · exact (le r t _ rfl).trans_eq (mean_pure ..)
  rw [e, mean_pure]
  cases x with
  | complete l =>
    simp only [earlyAnswer, mean_bind']
    refine mean_mono _ fun κ _ => ?_
    split_ifs
    · simp
    simp only [mean_map']
    exact clip_walk ok s l _ _ _ _ _ rfl fun w => le _
  | _ => exact mean_mono _ fun r _ => le r

end LateApproval
