import Rime.Estimates.Repair.Proof.HashBytes.Game
import Rime.Estimates.Repair.Proof.OverUp
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Rime.Estimates.Repair.Keygen
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves Rime.Estimates.Repair.Moves.Count
variable {G : Setting} {T : Signer G} [M : Caps]
def OpenShape : Prop := ∀ (G : Setting) (T : Signer G) C' ld w, Fit T C' ld w →
  ((moves 0 T).comp (Whole.toEufOpen T)).Reads Call.isOra (fun _ => false) (fun _ => ()) (fun _ => Shell.refused) (fun _ => 1) ∧
  ((moves 0 T).comp (Whole.toEufOpen T)).Steps Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) (work G w) ∧
  ((moves 0 T).comp (Whole.toEufOpen T)).Steps Call.isOra (onBelow fun _ => true) (fun _ => True) 1
theorem openEuf (G : Setting) (T : Signer G) (C' ld w) (fit : Fit T C' ld w) :
    (Whole.toEufOpen T).Reads Still.Call.isOra (fun _ => false) (fun _ => ()) (fun _ => Still.Keygen.Shell.refused) (fun _ => 1) ∧
    (Whole.toEufOpen T).Steps Still.Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) (Still.Keygen.work G w) ∧
    (Whole.toEufOpen T).Steps Still.Call.isOra (onBelow fun _ => true) (fun _ => True) 1 := by
  obtain ⟨erd, est, esg⟩ := Still.Keygen.Shell.eufShape G T C' ld w fit
  refine ⟨⟨fun s x h => ?_, erd.weigh⟩, ⟨est.first, fun x s o i => ?_, est.last⟩, ⟨esg.first, fun x s o i => ?_, esg.last⟩⟩
  · cases x <;> simp [Still.Call.isOra] at h
    exact erd.host s _ rfl
  · cases x
    case spare n o q => exact trivial
    all_goals exact est.host _ s o i
  · cases x
    case spare n o q => exact trivial
    all_goals exact esg.host _ s o i
theorem open_quiet (y : Still.Call T) (hy : (y matches .adopt .. | .spare ..) = true) (t : (Whole.toEufOpen T).σ) :
    Law.Calls (onBelow fun _ => true) ((Whole.toEufOpen T).host y t) 0 := by
  cases y
  case adopt r q l => exact euf_quiet (.adopt r q l) rfl t
  case spare n o q => exact Hop.calls_pure _
  all_goals simp at hy
theorem openShape (tl : Tools) : OpenShape := by
  intro G T C' ld w fit
  have cnt := Moves.counts G T 0
  obtain ⟨erd, est, esg⟩ := openEuf G T C' ld w fit
  have R := (tl.solves _ _ _ _ _ _ _ _ _ (moves 0 T) _ _ _ _ _ cnt.1).2.1 _ _ _ _ _ (Whole.toEufOpen T) _ _ _ _ erd
  have hn : G.n ≤ G.width := Nat.le_add_right _ _
  have sw : Still.Keygen.work G w ≤ work G w := by simp only [work]; omega
  have ora (z : Ora T) (t : (Whole.toEufOpen T).σ) :
      (Whole.toEufOpen T).host (.ora z) t = (·, t) <$> Still.Keygen.Shell.refused (.ora z) := erd.host t (.ora z) rfl
  have wora (z : Ora T) := erd.weigh () (.ora z) 1 rfl
  refine ⟨⟨fun s x h => R.host s x h, fun t x k h => R.weigh ((), ()) x k h⟩, ?_, ?_⟩
  · refine comp_steps (moves 0 T) (Whole.toEufOpen T) Call.isOra _ (onBelow (!Still.Call.isOra ·)) (fun _ => true)
      (bound G 1 1 1 1 1 1) (bound G 0 0 1 1 1 1) (Still.Keygen.work G w) _ cnt.2.2.2.2.1 cnt.2.2.2.2.2
      (fun x s hx => host_calls marks_all 0 s x hx) (fun x s hx => host_calls marks_msgs 0 s x hx) ?_ ?_ ?_ ?_ ?_
    · rintro (y | z) t hy
      · exact calls_right' (Law.calls_iff.2 (est.host y t (by simpa using hy) trivial))
      · cases hy
    · rintro (y | z) t hy
      · cases y
        case ora z =>
          show Law.Calls _ (right ((Whole.toEufOpen T).host (.ora z) t)) _
          rw [ora]
          exact calls_right' (Law.calls_map.2 (calls_weigh_all (wora z) _))
        all_goals simp [Still.Call.isOra] at hy
      · exact ⟨le_rfl, fun _ => trivial⟩
    · exact fun i => calls_right' (Law.calls_mono (Law.calls_iff.2 (est.first i)) sw)
    · exact fun x t => calls_right' (Law.calls_mono (est.last x t trivial) sw)
    · have h2 : bound G 1 1 1 1 1 1 ≤ 6 * G.n + 10 := by simp only [bound]; omega
      have h3 : bound G 0 0 1 1 1 1 ≤ 2 := by simp only [bound]; omega
      have h4 := Nat.mul_le_mul h3 (le_refl (Still.Keygen.work G w))
      simp only [work, Still.Keygen.work] at h4 ⊢
      nlinarith [Nat.zero_le w, Nat.zero_le (G.n * (G.n + 1))]
  · refine comp_steps (moves 0 T) (Whole.toEufOpen T) Call.isOra _ (onBelow fun y => Light y || Loads y) (fun _ => false)
      0 (bound G 0 0 1 1 0 0) 1 1 cnt.2.2.2.2.1 cnt.2.2.2.2.2 (fun x s _ => calls_false _)
      (fun x s hx => host_calls marks_sign 0 s x hx) ?_ ?_ ?_ ?_ (by simp only [bound]; omega)
    · rintro (y | z) t hy
      · have : y.isOra = false := by cases y <;> simp_all [Light, Loads, Still.Call.isOra]
        exact calls_right' (Law.calls_iff.2 (esg.host y t (by simpa using this) trivial))
      · cases hy
    · rintro (y | z) t hy
      · cases y
        case ora z =>
          show Law.Calls _ (right ((Whole.toEufOpen T).host (.ora z) t)) _
          rw [ora]
          exact calls_right' (Law.calls_map.2 (calls_weigh_none (wora z) _))
        case adopt r q l => exact calls_right' (open_quiet _ rfl t)
        case spare n o q => exact calls_right' (open_quiet _ rfl t)
        all_goals simp [Light, Loads] at hy
      · exact ⟨le_rfl, fun _ => trivial⟩
    · exact fun i => calls_right' (Law.calls_iff.2 (esg.first i))
    · exact fun x t => calls_right' (esg.last x t trivial)
end Rime.Estimates.Repair.Keygen
