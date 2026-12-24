import MoulinMajority.Witness.Controls.RunFitLost
import MoulinMajority.Witness.Controls.RunFitPass
import MoulinMajority.Witness.Controls.RunFitReplyStep
noncomputable section
namespace MoulinMajority.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

abbrev hS (T : Table G3) : (x : Move G3) → World G3 × (U3 G3).σ → PMF (x.Reply × World G3 × (U3 G3).σ) :=
  stepC noFit true ρ0 (μS.fixT 0 T)

theorem stage_shift (n : ℕ) (j : Party G3) : stage n 4 j = stage (n + 1) 0 j := by
  have := j.isLt; simp only [G3] at this; simp [stage, this]

theorem inv_shift {T : Table G3} {n : ℕ} {w : World G3} (h : Inv4 T n 4 w) : Inv4 T (n + 1) 0 w := by
  obtain ⟨hl, hr, ht, htb, hp⟩ := h
  refine ⟨hl, fun j => ?_, fun j => ?_, ?_, hp⟩
  · rw [← stage_shift]; exact hr j
  · rw [← stage_shift]; exact ht j
  · rw [htb]; simp

theorem four_bodies (T : Table G3) (n : ℕ) :
    four (.sent (bodies T n s0)) (.sent (bodies T n s1)) (.sent (bodies T n s2)) (.sent (bodies T n s3)) = bodies T n := by
  funext j
  have := j.isLt; simp only [G3] at this
  simp only [four, bodyOf]
  split_ifs with h0 h1 h2
  · rw [show j = s0 from Fin.ext h0]
  · rw [show j = s1 from Fin.ext h1]
  · rw [show j = s2 from Fin.ext h2]
  · rw [show j = s3 from Fin.ext (show j.val = 3 by omega)]
theorem round_step (T : Table G3) (hB : ¬ BadT T) {n : ℕ} (hn : n ≤ 8) {w : World G3} (h : Inv4 T n 0 w) :
    ∃ w', Inv4 T (n + 1) 0 w' ∧ ∀ {β : Type} (g : (Party G3 → Message G3) → Prog (Move G3) Move.Reply β),
      lawWith (hS T) (round3 (decide (n = 0)) (bodies T n) >>= g) ((w, false) : World G3 × (U3 G3).σ) =
        lawWith (hS T) (g (bodies T (n + 1))) ((w', false) : World G3 × (U3 G3).σ) := by
  obtain ⟨w1, e0, h1⟩ := reply_step' T hB hn 0 h
  obtain ⟨w2, e1, h2⟩ := reply_step' T hB hn 1 h1
  obtain ⟨w3, e2, h3⟩ := reply_step' T hB hn 2 h2
  obtain ⟨w4, e3, h4⟩ := reply_step' T hB hn 3 h3
  refine ⟨w4, inv_shift h4, fun g => ?_⟩
  have e0' : hS T (.reply 0 (common3 (decide (n = 0)) (bodies T n)) (priv3 s0 (bodies T n))) (w, false) =
      PMF.pure (.sent (bodies T (n + 1) s0), w1, false) := e0
  have e1' : hS T (.reply 1 (common3 (decide (n = 0)) (bodies T n)) (priv3 s1 (bodies T n))) (w1, false) =
      PMF.pure (.sent (bodies T (n + 1) s1), w2, false) := e1
  have e2' : hS T (.reply 2 (common3 (decide (n = 0)) (bodies T n)) (priv3 s2 (bodies T n))) (w2, false) =
      PMF.pure (.sent (bodies T (n + 1) s2), w3, false) := e2
  have e3' : hS T (.reply 3 (common3 (decide (n = 0)) (bodies T n)) (priv3 s3 (bodies T n))) (w3, false) =
      PMF.pure (.sent (bodies T (n + 1) s3), w4, false) := e3
  show (hS T _ (w, false)).bind _ = _
  rw [e0']; refine (PMF.pure_bind _ _).trans ?_
  show (hS T _ (w1, false)).bind _ = _
  rw [e1']; refine (PMF.pure_bind _ _).trans ?_
  show (hS T _ (w2, false)).bind _ = _
  rw [e2']; refine (PMF.pure_bind _ _).trans ?_
  show (hS T _ (w3, false)).bind _ = _
  rw [e3']; refine (PMF.pure_bind _ _).trans ?_
  show lawWith (hS T) (g (four _ _ _ _)) _ = _
  rw [four_bodies]
  rfl
theorem rounds_lost (T : Table G3) (hB : ¬ BadT T) : ∀ m n : ℕ, n + m = 9 → ∀ w : World G3, Inv4 T n 0 w →
    ∀ r ∈ (lawWith (hS T) (rounds3 (m + 3) (decide (n = 0)) (bodies T n)) ((w, false) : World G3 × (U3 G3).σ)).support,
      r.2.2 = true := by
  intro m
  induction m with
  | zero =>
    intro n hn w h r hr
    obtain rfl : n = 9 := by omega
    have hr' : r ∈ ((hS T _ (w, false)).bind fun y => lawWith (hS T) _ y.2).support := hr
    rw [PMF.mem_support_bind_iff] at hr'
    obtain ⟨y, hy, hr⟩ := hr'
    exact lost_ends T _ y.2 (pass_lost' T hB h y hy) r hr
  | succ m ih =>
    intro n hn w h r hr
    obtain ⟨w', h', e⟩ := round_step T hB (n := n) (by omega) h
    have e' := e (fun bs' => rounds3 (m + 3) false bs')
    have hr' : r ∈ (lawWith (hS T) (round3 (decide (n = 0)) (bodies T n) >>= fun bs' => rounds3 (m + 3) false bs')
      ((w, false) : World G3 × (U3 G3).σ)).support := hr
    rw [e'] at hr'
    exact ih (n + 1) (by omega) w' h' r (by simpa using hr')

end MoulinMajority.Ablation.Game.Fit
