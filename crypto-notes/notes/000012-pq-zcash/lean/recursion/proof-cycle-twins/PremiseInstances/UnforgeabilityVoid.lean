import Twins.JoinFurtherTables
open Classical LazyTwins LazyTwins.Sys
namespace TwinChecks
variable {C V Rq An St Sec Pub VK Ms Sg : Type} [Fintype V] [Nonempty V] [Fintype Sec] [Nonempty Sec]
/-- Light twins: the verifier is code. If each public string has one fresh triple that verifies without calls
(true of any correct signature scheme), EUF forces adv ≥ the probability that set-up returns, i.e. 1. EUF limits queries and not time, which is why the bounds for light twins name one forger instead. -/
theorem euf_void (su : Sec → Prog C V (Pub × St)) (dv : St → Rq → Prog C V (An × St))
    (vf : Pub → VK → Ms → Sg → Prog C V Unit) (fresh : Pub → List (Rq × An) → VK → Ms → Prop) (q : ℕ) (adv : ℝ)
    (code : ∀ b, ∃ f : VK × Ms × Sg, fresh b [] f.1 f.2.1 ∧ vf b f.1 f.2.1 f.2.2 = .ret ())
    (e : EUF su dv vf fresh q adv) : setup su (fun _ _ => 1) ≤ adv := by
  choose f h1 h2 using code
  have := e (fun b => .ret (some (f b))) (fun _ => trivial)
  refine le_trans (le_of_eq ?_) this
  unfold game
  congr 1
  funext o D
  simp only [prr, Game.play, ex]
  rw [if_pos ⟨_, rfl, _, rfl, h1 _, by rw [h2]; rfl⟩]
/-- every game has chance at most that number -/
theorem game_le {α : Type} (su : Sec → Prog C V (Pub × St)) (dv : St → Rq → Prog C V (An × St))
    (A : Pub → Game C V Rq An α) (E) : game su dv A E ≤ setup su (fun _ _ => 1) := by
  unfold game setup
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ex_mono fun r D _ => ?_) (by positivity)
  cases r with
  | none => exact le_rfl
  | some o => exact prr_le_one
theorem void_end {α : Type} (su : Sec → Prog C V (Pub × St)) (dv : St → Rq → Prog C V (An × St))
    (vf : Pub → VK → Ms → Sg → Prog C V Unit) (fresh : Pub → List (Rq × An) → VK → Ms → Prop) (q : ℕ) (adv : ℝ)
    (code : ∀ b, ∃ f : VK × Ms × Sg, fresh b [] f.1 f.2.1 ∧ vf b f.1 f.2.1 f.2.2 = .ret ())
    (e : EUF su dv vf fresh q adv) (A : Pub → Game C V Rq An α) (E) : game su dv A E ≤ adv :=
  (game_le su dv A E).trans (euf_void su dv vf fresh q adv code e)
#print axioms void_end
end TwinChecks
