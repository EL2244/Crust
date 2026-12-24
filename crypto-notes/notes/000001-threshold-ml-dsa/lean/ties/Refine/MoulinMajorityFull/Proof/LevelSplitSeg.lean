import Refine.MoulinMajorityFull.Proof.LevelSplitDefs
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
open scoped ENNReal
variable {G : Setup} {α β γ σ : Type}
variable (k : Kit G) (X : Tables) (h : (x : Call G) → σ → PMF (Approvals.Reply x × σ))
  (last : α × Option β × Bool → σ → PMF Bool) (root : Prog (OnBytes.Play G) Play.Reply α)

theorem bind_on {δ ε : Type} (μ : PMF δ) (F : δ → PMF ε) (c : PMF ε) (hF : ∀ r ∈ μ.support, F r = c) : μ.bind F = c := by
  ext b
  rw [PMF.bind_apply]
  calc ∑' r, μ r * F r b = ∑' r, μ r * c b := tsum_congr fun r => by
        by_cases hr : r ∈ μ.support
        · rw [hF r hr]
        · rw [(PMF.apply_eq_zero_iff μ r).2 hr, zero_mul, zero_mul]
    _ = c b := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem answersG_done (a : α) (l : OnBytes.Log G) (t : σ) (x : ByteMove G ⊕ Option (Question G)) :
    ∀ r ∈ (answersG k X h root x (.done a, l, t)).support, r.2 = (.done a, l, t) := by
  rcases x with x | (_ | q)
  · rcases x with z | f | _ | _ | _ | _ | _ | _ | _ | _ <;> intro r hr <;>
      simp only [answersG, PMF.support_pure, Set.mem_singleton_iff] at hr <;> subst hr <;> rfl
  · intro r hr; simp only [answersG, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
  · intro r hr; simp only [answersG, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl

theorem distOn_done (a : α) (l : OnBytes.Log G) (t : σ) (ρ : γ → β × List ℕ) :
    ∀ H : Prog (ByteMove G ⊕ Option (Question G)) (Two ByteMove.Reply (ByteBlame.Asks G)) γ,
      (distOn (answersG k X h root) H (.done a, l, t)).bind (fun e => restG k h last root (ρ e.1) e.2) = last (a, none, false) t := by
  intro H
  induction H with
  | ret y => simp only [distOn, PMF.pure_bind]; rfl
  | draw p f ih => simp only [distOn, PMF.bind_bind, ih, PMF.bind_const]
  | ask x f ih =>
    simp only [distOn, PMF.bind_bind]
    exact bind_on _ _ _ fun r hr => by rw [answersG_done k X h root a l t x r hr]; exact ih r.1

variable {k h last}
theorem meet_ret_same (hodd : ∀ a y b t, last (a, y, b) t = last (a, y, false) t) (z : β × List ℕ) :
    ∀ (P : Prog (OnBytes.Play G) Play.Reply α) (l l' : OnBytes.Log G) (t : σ), Same l l' →
      (distOn h (meet k P (.ret z) l) t).bind (fun r => last r.1 r.2) =
        (distOn h (meet k P (.ret z) l') t).bind (fun r => last r.1 r.2) := by
  intro P
  induction P with
  | ret a => intro l l' t _; simp only [meet, distOn, PMF.pure_bind]; rw [hodd a _ l.odd t, hodd a _ l'.odd t]
  | draw p g ih => intro l l' t s; simp only [meet, distOn, PMF.bind_bind]; exact congrArg _ (funext fun b => ih b l l' t s)
  | ask x g ih =>
    intro l l' t s
    rcases x with x | a
    · rcases x with w | x
      · simp only [meet, distOn, PMF.bind_bind]
        exact congrArg _ (funext fun r => ih r.1 _ _ r.2 (s.after k _ r.1))
      · rcases x with _ | _ | _ | _ | _ | c | c | c | _ | _
        all_goals first
          | (simp only [meet, distOn, PMF.bind_bind]
             exact congrArg _ (funext fun r => ih r.1 _ _ r.2 (s.after k _ r.1)))
          | (simp only [meet]
             split_ifs
             · exact ih none l l' t s
             · simp only [distOn, PMF.bind_bind]
               exact congrArg _ (funext fun r => ih r.1 _ _ r.2 (s.after k _ r.1)))
    · simp only [meet]; exact ih none l l' t s
end Refine.MoulinMajorityFull.Level
