import Common.Hops.Proof.Eval
import Rime.Estimates.Proof.Box.OneJoinBase
import Rime.Estimates.Proof.Box.Whole
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {β : Type} (F : Frame) (m : Mode)
def State.at (s : State) (d : Option (Vec 6 Fq × Vec 6 Fq)) (a : Vec 6 Fq → Vec 6 Fq) : State := { s with dealt := d, star := a }
theorem answer_at (x : Call F.t) (s : State) (d a b) (h : d ≠ none ∨ ∀ r, x ≠ .deal r) :
    answer F m x (s.at d a) = (fun r => (r.1, r.2.at d a)) <$> answer F m x (s.at d b) := by
  obtain ⟨rho, A, g, star, dealt, lost, atts, set⟩ := s
  cases x with
  | f y => simp only [answer, State.at, Functor.map_map]
  | deal rest =>
    cases d with
    | none => exact (h.elim (· rfl) (· rest rfl)).elim
    | some d => rfl
  | draw c =>
    cases d with
    | none => rfl
    | some d =>
      by_cases h : ¬ lost ∧ atts.length < F.na ∧ c.V ∈ F.widths ∧ 1 ≤ c.h ∧ F.least ≤ c.M
      · simp only [answer, State.at]
        simp only [eq_true h, if_true, _root_.map_bind, Functor.map_map]
        congr 1; funext c; congr 1; funext k; cases k <;> rfl
      · simp only [answer, State.at]; simp only [eq_false h, if_false]; rfl
  | peek n i =>
    simp only [answer, State.at, map_pure]
    cases atts[n]? with
    | none => rfl
    | some b =>
      dsimp only
      by_cases h : b.pick.isSome ∧ i < b.coins.length
      · simp only [eq_true h, if_true]
      · simp only [eq_false h, if_false]
theorem run_ask (last : Bytes × Bytes → State → P β) (x : Call F.t) (k) (s : State) :
    run F m last (.ask x k) s = answer F m x s >>= fun r => run F m last (k r.1) r.2 := LawfulMonad.bind_assoc ..
theorem ending_at (w o) (s : State) (d a b) : ending w o (s.at d a) = ending w o (s.at d b) := by
  cases w with
  | claim b => cases b <;> rfl
  | unset => rfl
theorem run_dealt (w) (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) (s : State) (d a b) :
    run F m (ending w) p (s.at (some d) a) = run F m (ending w) p (s.at (some d) b) := by
  induction p generalizing s with
  | ret o => exact ending_at w o s (some d) a b
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun c => ih c s)
  | ask x k ih =>
    rw [run_ask, run_ask, answer_at F m x s _ a a (.inl (Option.some_ne_none d)), answer_at F m x s _ b a (.inl (Option.some_ne_none d)),
      bind_map_left, bind_map_left]
    congr 1; funext r; exact ih r.1 r.2
theorem shift_law {γ : Type} (q : PMF (Vec 6 Fq)) (hq : ∀ a, q.map (· - a) = q) (a) (f : Vec 6 Fq → PMF γ) :
    q.bind f = q.bind fun t => f (t - a) := by
  conv_lhs => rw [← hq a, PMF.bind_map]
  rfl
theorem run_late (g : Bytes → Out) (q : PMF (Vec 6 Fq)) (hq : ∀ a, q.map (· - a) = q) (w)
    (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) (s : State) :
    (q.bind fun t => fixed g (run F m (ending w) p (s.at none fun _ => t))) =
      q.bind fun t => fixed g (run F m (ending w) p (s.at none (t - ·))) := by
  induction p generalizing s with
  | ret o => rfl
  | draw r k ih =>
    refine (PMF.bind_comm q r fun t c => fixed g (run F m (ending w) (k c) (s.at none fun _ => t))).trans ?_
    refine Eq.trans ?_ (PMF.bind_comm q r fun t c => fixed g (run F m (ending w) (k c) (s.at none (t - ·)))).symm
    exact congrArg _ (funext fun c => ih c s)
  | ask x k ih =>
    by_cases h : ∀ r, x ≠ .deal r
    · have e (a) : fixed g (run F m (ending w) (.ask x k) (s.at none a)) = (fixed g (answer F m x (s.at none id))).bind
          fun r => fixed g (run F m (ending w) (k r.1) (r.2.at none a)) := by
        rw [run_ask, answer_at F m x s none a id (.inr h), bind_map_left, Hop.fixed_bind]
      simp only [e]
      rw [PMF.bind_comm, PMF.bind_comm q]
      exact congrArg _ (funext fun r => ih r.1 r.2)
    · obtain ⟨rest, rfl⟩ : ∃ r, x = .deal r := by simpa using h
      rw [shift_law q hq rest]
      refine congrArg _ (funext fun t => congrArg _ ?_)
      exact run_dealt F m w (k (some (t - rest))) s (t - rest, t - rest + rest) _ _
theorem unif_shift (a : Vec 6 Fq) : (unif (Vec 6 Fq)).map (· - a) = unif _ := unif_map_equiv (Equiv.subRight a)
end Rime.Estimates.Rest.Core
