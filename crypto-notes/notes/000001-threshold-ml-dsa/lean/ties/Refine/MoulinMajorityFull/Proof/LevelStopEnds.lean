import Refine.MoulinMajorityFull.Proof.LevelStopBase
import Refine.MoulinMajorityFull.Proof.LevelStopMeet
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open MoulinMajority.OnBytes (Node)
variable {G : Setup} {α β γ : Type} (k : Kit G) (level : ℕ) (X : Tables)

def endF (F : β × List ℕ → PMF Bool) (r : (α × Option (β × List ℕ) × Bool) × (whole k level).σ) : PMF Bool :=
  r.1.2.1.elim (PMF.pure false) F

theorem distOn_bind' {Q σ δ ε : Type} {R : Q → Type} (ans : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R δ)
    (f : δ → Prog Q R ε) : ∀ s, distOn ans (p.bind f) s = (distOn ans p s).bind fun y => distOn ans (f y.1) y.2 := by
  induction p with
  | ret a => intro s; show distOn ans (f a) s = (PMF.pure (a, s)).bind _; rw [PMF.pure_bind]
  | draw d g ih =>
    intro s
    show d.bind (fun b => distOn ans ((g b).bind f) s) = (d.bind fun b => distOn ans (g b) s).bind _
    rw [PMF.bind_bind]; exact congrArg _ (funext fun b => ih b s)
  | ask x g ih =>
    intro s
    show (ans x s).bind (fun r => distOn ans ((g r.1).bind f) r.2) = ((ans x s).bind fun r => distOn ans (g r.1) r.2).bind _
    rw [PMF.bind_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem bind_const_on {δ : Type} (μ : PMF δ) (F : δ → PMF Bool) (c : PMF Bool) (h : ∀ r, F r = c) : μ.bind F = c := by
  rw [show F = fun _ => c from funext h, PMF.bind_const]

theorem ret_link (F : β × List ℕ → PMF Bool) (z : β × List ℕ) :
    ∀ (P : Prog (OnBytes.Play G) Play.Reply α) (l : OnBytes.Log G) (t : (whole k level).σ),
      (distOn (hostAt k level X) (meetFin k P (.ret z) l) t).bind (endF k level F) = F z := by
  intro P
  induction P with
  | ret a => intro l t; show (PMF.pure _).bind _ = _; rw [PMF.pure_bind]; rfl
  | draw p g ih =>
    intro l t
    show (p.bind fun b => distOn _ (meetFin k (g b) (.ret z) l) t).bind _ = _
    rw [PMF.bind_bind]
    exact bind_const_on _ _ _ fun b => ih b l t
  | ask x g ih =>
    intro l t
    rcases x with c | a
    · rw [meetFin_call, distOn_bind', PMF.bind_bind]
      exact bind_const_on _ _ _ fun r => ih r.1.1 r.1.2 r.2
    · exact ih none l t

theorem done_link (F : β × List ℕ → PMF Bool) (ρ : γ → β × List ℕ) (root : Prog (OnBytes.Play G) Play.Reply α) (a : α) :
    ∀ (P : Coordinator.Play G γ) (l l' : OnBytes.Log G) (t : (whole k level).σ), l.parties = l'.parties →
      (distOn (hostAt k level X) (finishCoordinator l' (ρ <$> P)) t).bind (fun r => r.1.elim (PMF.pure false) F) =
        (distOn (answersOn k level X root) P (.done a, l, t)).bind fun e => F (ρ e.1) := by
  intro P
  induction P with
  | ret e0 =>
    intro l l' t _
    show (PMF.pure (some (ρ e0), t)).bind _ = (PMF.pure _).bind _
    rw [PMF.pure_bind, PMF.pure_bind]; rfl
  | draw p g ih =>
    intro l l' t hs
    show (p.bind fun b => distOn _ (finishCoordinator l' (ρ <$> g b)) t).bind _ = (p.bind fun b => distOn _ (g b) _).bind _
    simp only [PMF.bind_bind, ih _ l l' t hs]
  | ask x g ih =>
    intro l l' t hs
    rcases x with x | (_ | q)
    · rcases x with z | f | _ | _ | _ | _ | _ | _ | _ | _
      · show ((hostAt k level X (.inr (.ora z)) t).bind fun r => distOn _ (finishCoordinator l' (ρ <$> g r.1)) r.2).bind _ =
          ((answersOn k level X root (.inl (.ora z)) (.done a, l, t)).bind fun r => distOn _ (g r.1) r.2).bind _
        rw [hostAt_ora]
        simp only [answersOn, PMF.pure_bind]
        exact ih _ l l' t hs
      · show ((hostAt k level X (.inr (.fn f)) t).bind fun r => distOn _ (finishCoordinator l' (ρ <$> g r.1)) r.2).bind _ =
          ((answersOn k level X root (.inl (.fn f)) (.done a, l, t)).bind fun r => distOn _ (g r.1) r.2).bind _
        rw [hostAt_fn]
        simp only [answersOn, PMF.pure_bind]
        exact ih _ l l' t hs
      all_goals (simp only [distOn, answersOn, PMF.pure_bind]; exact ih none l l' t hs)
    · simp only [distOn, answersOn, PMF.pure_bind]
      rw [hs]
      exact ih _ l l' t hs
    · simp only [distOn, answersOn, PMF.pure_bind]
      exact ih _ l l' t hs
end Refine.MoulinMajorityFull.Level
