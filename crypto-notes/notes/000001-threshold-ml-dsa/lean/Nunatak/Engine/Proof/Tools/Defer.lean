import Nunatak.Engine.Proof.Tools.Statement
import Nunatak.Proof.Runs
/-! # Deferred draws on live states, rewriting and abstraction: proofs

The proof of `DeferLive` goes by induction on the program, as for the deferred draws of the signing layer. At a call it
takes as test of the step the mean of the rest of the run, which is zero from a dead state since each host keeps a dead
state dead. Rewriting and abstraction are its cases with a kernel that draws one state. -/
noncomputable section
namespace Nunatak.Engine.Tools
open Classical Function Common
open scoped ENNReal

theorem deferLive : DeferLive := by
  intro Q σ τ R h h' ρ Live Live' Inv hd hd' hi hc α p
  induction p with
  | ret a =>
    intro t _ hl F _
    show mean ((ρ t).bind fun s => PMF.pure (a, s)) F = mean (PMF.pure (a, t)) (after ρ Live' F)
    rw [mean_bind, mean_pure]
    simp only [mean_pure, after, if_pos hl]
  | draw l k ih =>
    intro t ht hl F hF
    show mean ((ρ t).bind fun s => l.bind fun b => lawWith h (k b) s) F =
      mean (l.bind fun b => lawWith h' (k b) t) (after ρ Live' F)
    rw [PMF.bind_comm, mean_bind, mean_bind]
    exact congrArg _ (funext fun b => ih b t ht hl F hF)
  | ask x k ih =>
    intro t ht hl F hF
    show mean ((ρ t).bind fun s => (h x s).bind fun r => lawWith h (k r.1) r.2) F =
      mean ((h' x t).bind fun r => lawWith h' (k r.1) r.2) (after ρ Live' F)
    have hΦ : ∀ r : R x × σ, ¬ Live r.2 → mean (lawWith h (k r.1) r.2) F = 0 := fun r hr =>
      Nunatak.mean_lawWith_of_dead (Inv := fun _ => True) (Dead := fun s => ¬ Live s)
        (fun y s _ hs r' hr' => ⟨trivial, hd y s hs r' hr'⟩) (fun r' hr' => hF r' hr') (k r.1) trivial hr
    rw [← PMF.bind_bind, mean_bind, hc x t ht hl _ hΦ, mean_bind]
    refine mean_congr _ fun r hr => ?_
    unfold after
    by_cases hlr : Live' r.2
    · rw [if_pos hlr]
      dsimp only
      rw [← mean_bind]
      exact ih r.1 r.2 (hi x t ht hl r hr hlr) hlr F hF
    · rw [if_neg hlr]
      refine (Nunatak.mean_lawWith_of_dead (Inv := fun _ => True) (Dead := fun s => ¬ Live' s)
        (fun y s _ hs r' hr' => ⟨trivial, hd' y s hs r' hr'⟩) (fun r' hr' => ?_) (k r.1) trivial hlr).symm
      simp [after, hr']

theorem rewriteLive : RewriteLive := by
  intro Q σ R h h' Live Inv hd hd' hi hag α p s hs hl F hF
  have key := deferLive h h' PMF.pure Live Live Inv hd hd' hi (fun x t ht hlt Φ hΦ => ?_) p s hs hl F hF
  · rw [PMF.pure_bind] at key
    rw [key]
    refine mean_congr _ fun r _ => ?_
    unfold after
    by_cases hr : Live r.2
    · rw [if_pos hr, mean_pure]
    · rw [if_neg hr, hF r hr]
  · rw [PMF.pure_bind]
    unfold mean
    refine tsum_congr fun r => ?_
    unfold after
    by_cases hr : Live r.2
    · rw [if_pos hr, mean_pure, hag x t ht hlt r hr]
    · rw [if_neg hr, hΦ r hr, mul_zero, mul_zero]

theorem abstractLive : AbstractLive := by
  intro Q σ τ R h h' abs Live Inv hd hd' hi hsq α p t ht hl F hF
  have key := deferLive h h' (fun t => PMF.pure (abs t)) Live (fun t => Live (abs t)) Inv hd hd' hi
    (fun x t ht hlt Φ hΦ => ?_) p t ht hl F hF
  · rw [PMF.pure_bind] at key
    rw [key]
    refine mean_congr _ fun r _ => ?_
    unfold after
    by_cases hr : Live (abs r.2)
    · rw [if_pos hr, mean_pure]
    · rw [if_neg hr, hF (r.1, abs r.2) hr]
  · rw [PMF.pure_bind]
    have e : mean (h' x t) (after (fun t => PMF.pure (abs t)) (fun t => Live (abs t)) Φ) =
        mean ((h' x t).map fun r' => (r'.1, abs r'.2)) Φ := by
      rw [mean_map]
      refine mean_congr _ fun r _ => ?_
      unfold after
      by_cases hr : Live (abs r.2)
      · rw [if_pos hr, mean_pure]
      · rw [if_neg hr, hΦ (r.1, abs r.2) hr]
    rw [e]
    unfold mean
    refine tsum_congr fun r => ?_
    by_cases hr : Live r.2
    · rw [hsq x t ht hlt r hr]
    · rw [hΦ r hr, mul_zero, mul_zero]

theorem defersBind : DefersBind := by
  intro A A' B B' C C' ρA ρB ρC DB LB' DC LC' GA GB k₁ k₁' k₂ k₂' d₁ d₂ hDB hLB hG a' ha Φ hΦ
  show mean ((ρA a').bind fun a => (k₁ a).bind k₂) Φ =
    mean ((k₁' a').bind k₂') (fun c' => if LC' c' then mean (ρC c') Φ else 0)
  have hΨ : ∀ b, DB b → mean (k₂ b) Φ = 0 := fun b hb => by
    rw [mean_congr _ fun c hc => hΦ c (hDB b hb c hc)]; exact mean_const _ _
  calc mean ((ρA a').bind fun a => (k₁ a).bind k₂) Φ
      = mean ((ρA a').bind k₁) (fun b => mean (k₂ b) Φ) := by rw [← PMF.bind_bind, mean_bind]
    _ = mean (k₁' a') (fun b' => if LB' b' then mean (ρB b') (fun b => mean (k₂ b) Φ) else 0) := d₁ a' ha _ hΨ
    _ = mean (k₁' a') (fun b' => mean (k₂' b') (fun c' => if LC' c' then mean (ρC c') Φ else 0)) := by
        refine mean_congr _ fun b' hb' => ?_
        by_cases hl : LB' b'
        · rw [if_pos hl, ← mean_bind]
          exact d₂ b' (hG a' ha b' hb' hl) Φ hΦ
        · rw [if_neg hl]
          symm
          rw [mean_congr _ fun c' hc' => if_neg (hLB b' hl c' hc')]
          exact mean_const _ _
    _ = mean ((k₁' a').bind k₂') (fun c' => if LC' c' then mean (ρC c') Φ else 0) := by rw [mean_bind]

theorem defersStep : DefersStep := by
  intro Q σ τ R h h' ρ Live Live' Inv x hd t ht hl Φ hΦ
  refine (hd t ⟨ht, hl⟩ Φ hΦ).trans (mean_congr _ fun r _ => ?_)
  show (if Live' r.2 then mean ((ρ r.2).map (r.1, ·)) Φ else 0) = after ρ Live' Φ r
  rw [mean_map]
  rfl

theorem deferClose : DeferClose := by
  intro Q σ τ R h h' ρ Live Live' Inv hd hd' hi hc α p t ht hl F F' hF hFF hF0
  rw [deferLive h h' ρ Live Live' Inv hd hd' hi hc p t ht hl F hF]
  refine mean_congr _ fun r _ => ?_
  unfold after
  by_cases hr : Live' r.2
  · rw [if_pos hr, mean_congr _ fun s hs => hFF r.1 r.2 hr s hs, mean_const]
  · rw [if_neg hr]
    exact (hF0 r.1 r.2 hr).symm

end Nunatak.Engine.Tools
