import LargeTables.Proof.Wire.Ends.Real.Sim
import LargeTables.Proof.Wire.Ends.Real.Messages
import Common.KeyOnly.Proof.Swap

/-! # The game is the caller beside the real board -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Shares)
open MoulinCores (Blur)
open MoulinCores.Wire.Relay (both byG mean_aside fixed_true)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}

theorem blur_mean {Z X σ α : Type} {V : Z → Type} {Y : X → Type} {μ : (z : Z) → PMF (V z)} {k k' : (x : X) → σ → Prog Z V (Y x × σ)}
    (e : ∀ x s, Blur μ (k x s) (k' x s)) (D : Prog X Y α) (s : σ) (T : Tab V) (φ : α → σ → ℝ≥0∞) :
    mean (lawWith (under (ro μ) k) D (s, T)) (fun r => φ r.1 r.2.1) = mean (lawWith (under (ro μ) k') D (s, T)) fun r => φ r.1 r.2.1 := by
  have := congrArg (fun l => mean l fun r => φ r.1 r.2) (Blur.serve e D s _ pure T)
  simpa only [bind_pure, Blur.lazy_ro, mean_map, mean_lawWith_serve] using this
variable (g C C' Q ν key)
theorem blur_noise (x) (s : Stock R) : Blur (xlaw ν) (onX g C C' Q ν key false x s) (onX g C C' Q ν key true x s) := by
  rcases x with z | _ | _ | _ | _ | _ | ⟨j, a⟩ | _ | _ | _
  case inr.move.commit =>
    simp only [onX, Bool.false_eq_true, false_and, if_false, true_and]
    split
    · split
      · rw [pure_bind]; exact (Blur.drop _ _).symm
      · exact .refl _
    · exact .refl _
  all_goals exact .refl _
theorem blur_cells (x) (u : State R × Rec R × Mem R) : Blur Cell.law (besideReal g C C' Q ν key true x u) (besideReal g C C' Q ν key false x u) := by
  rcases x with z | _ | _ | _ | ⟨j, y⟩ | _
  case inr.hold =>
    simp only [besideReal, Bool.false_eq_true, false_and, if_false, true_and]
    split
    · exact Blur.drop _ _
    · exact .refl _
  all_goals exact .refl _

def last (a : Bytes × Sig) (B : Book p) : ℝ≥0∞ := fixed (V := fun _ => Out) g (won key a B) True
theorem left {W : Type} (start : PMF (Key × W)) (A : W → Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (game C Q C' ν start A) True =
    mean start fun y => mean (lawWith (under (low g) (wireHost C C' Q ν y.1)) (A y.2) ({}, fun _ => none, ())) fun r => last g y.1 r.1 r.2.1.desk.book := by
  have e : game C Q C' ν start A = (do
      let y ← sample start; let r ← aside Table.law ((A y.2).serve (wireHost C C' Q ν y.1) {}); won y.1 r.1 r.2.desk.book) := by
    unfold game
    exact congrArg _ (funext fun y => congrArg₂ _ (by congr 2) rfl)
  rw [fixed_true, e, mean_lawWith_sample_seq]
  refine mean_congr _ fun y _ => ?_
  rw [mean_lawWith_seq, mean_aside]
  refine (mean_lawWith_serve (low g) (wireHost C C' Q ν y.1) (A y.2) _ _ _).trans (mean_congr _ fun r _ => ?_)
  rw [last, fixed_true]
theorem serve_first {α : Type} (E : Ops R α) (S : Side R) : E.serve (first C C') S = (·, S) <$> runOps C C' E := by
  rw [runOps, ← serve_still]
  exact congrArg (E.serve · S) (funext fun x => funext fun S => by cases x <;> simp only [first, Functor.map_map, map_pure])
theorem run_serve {α : Type} (A : Player R α) (s : State R) (u : Rec R × Mem R) :
    runOps C C' ((A.serve (outerHost g C C' Q ν key) s).serve (realO C C') u) =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> A.serve (besideReal g C C' Q ν key false) (s, u) := by
  induction A using Prog.induction_do generalizing s u with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, runOps_bind, runOps_sample, _root_.map_bind, ih]
  | hc x k ih =>
    have e : besideReal g C C' Q ν key false x (s, u) = (fun r => (r.1.1, r.1.2, r.2)) <$> runOps C C' ((outerHost g C C' Q ν key x s).serve (realO C C') u) := by
      rcases x with z | _ | _ | _ | ⟨j, y⟩ | _
      case inr.hold => simp only [besideReal, Bool.false_eq_true, false_and, if_false, pure_bind]
      all_goals rfl
    simp only [serve_seq, serve_call, runOps_bind, _root_.map_bind, e, bind_map_left, ih]
theorem right {W : Type} (start : PMF (Key × W)) (A : W → Player R (Bytes × Sig)) : win₁ C C' (beside' (realO C C') (outer g C C' Q ν start A)) =
    mean start fun y => mean (lawWith (under (ro Cell.law) (besideReal g C C' Q ν y.1 false)) (A y.2) (({}, {}, {}), fun _ => none))
      fun r => last g y.1 r.1 r.2.1.1.desk.book := by
  rw [win₁, under', serve_first, mean_lawWith_map, beside', runOps_map, mean_lawWith_map, outer]
  simp only [serve_seq, serve_sample, bind_map_left, runOps_bind, runOps_sample, runOps_map, run_serve]
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun y _ => ?_
  rw [mean_lawWith_seq, mean_lawWith_serve]
  refine mean_congr _ fun r _ => ?_
  rw [mean_lawWith_map, mean_lawWith_sample, last, ← mean_ind_true]

theorem _root_.LargeTables.Wire.Ends.partReal (always : PartAlways) : PartReal := fun p R C C' Q W ν start A g F => by
  rw [left, right]
  refine mean_mono _ fun y _ => ?_
  obtain ⟨first, K⟩ := always p R C C' Q ν g y.1 F
  have one (a) (B : Book p) : last g y.1 a B ≤ 1 := PMF.coe_le_one _ _
  have a := (sim₀ g C C' Q ν y.1).run (A y.2) (s := ({}, fun _ => none, ())) (t := ({}, fun _ => none)) ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩ (fun r => last g y.1 r.1 r.2.1.desk.book) (fun r => last g y.1 r.1 r.2.1.desk.book) (fun _ => one ..) fun _ _ e => by rw [e.1, e.2.1]
  have b := (sim₁ (partMessages p R C C' g y.1 F) K).run (A y.2) (s := ({}, fun _ => none)) (t := (({}, {}, {}), fun _ => none))
    ⟨first, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ⟨fun _ _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, nofun, nofun⟩, fun _ _ => ⟨nofun, fun _ _ => rfl⟩⟩
    (fun r => last g y.1 r.1 r.2.1.desk.book) (fun r => last g y.1 r.1 r.2.1.1.desk.book) (fun _ => one ..) fun _ _ e => by rw [e.1, e.2.book]
  rw [one_mul, add_zero] at a b
  refine a.trans (((blur_mean (blur_noise g C C' Q ν y.1) _ _ _ fun a s => last g y.1 a s.desk.book).trans_le b).trans_eq ?_)
  exact blur_mean (blur_cells g C C' Q ν y.1) _ _ _ fun a s => last g y.1 a s.1.desk.book

end LargeTables.Wire.Ends.Real
