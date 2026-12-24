import MoulinMajority.Witness.PackedControls.GameCoverDrawPass
import MoulinMajority.Witness.PackedControls.GameCoverDrawReply
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Packed.Ablation.Walk (hon num runC γC pC ridC afterW LW buildS saidC)
open MoulinMajority.Ablation.Game (stepC)

variable {T : Table Gc} {δ : Party Gc → ℕ → Pair}

theorem buildS_fst_high (e : ℕ) : ∀ n, n < e →
    (buildS tc rc T Kc (dRound δ) 0 (saidC tc bareCopy) (bareGives tc) n).1 e = rc e
  | 0, _ => rfl
  | n + 1, h => by
    rw [Walk.buildS_fst_succ tc rc T Kc (dRound δ) 0 _ _ n e (by omega)]
    exact buildS_fst_high e n (by omega)

theorem dreply : (⟨tc, (LW (γT T δ) 18).reverse⟩ : Transcript Gc).reply = γT T δ := by
  funext e
  rcases (show e = 0 ∨ (1 ≤ e ∧ e ≤ 18) ∨ 19 ≤ e by omega) with rfl | ⟨h1, h18⟩ | h19
  · show _ = γC tc rc T Kc (dRound δ) 0 (bareGives tc) bareCopy 0
    rw [Walk.γC_zero quiet_rc]
    exact Walk.reply_LW (t := tc) (γT T δ) (n := 18) (e := 1) le_rfl (by omega)
  · exact Walk.reply_LW (t := tc) (γT T δ) h1 h18
  · have hr : rc e = {} := by
      simp only [rc, show ¬ e ≤ 1 by omega, show e ≠ 3 by omega, if_false]
    have hg : γT T δ e = rc e := buildS_fst_high e 18 (by omega)
    rw [hg, hr]
    simp only [Transcript.reply, List.reverse_reverse]
    rw [List.getD_eq_default]
    simp [Walk.LW_length]
    omega

theorem keptT_new (j : Party Gc) : (keptT T δ j).transcript.task.receivers = ∅ := by rw [keptT_dg]; rfl
theorem keptT_new' (j : Party Gc) : (keptT T δ j).transcript.afterCommit.task.receivers = ∅ := by rw [keptT_dg]; rfl

theorem step_later (hgo : Goes tc (γT T δ) 17) {j : Party Gc} (hj : j ∈ three) (w : World Gc) (s : Uc.σ)
    (hr : Ready (T := T) (δ := δ) w j) (v : Party Gc → OutputShares) (hp : w.committed = [(ridC tc (γT T δ), v)]) :
    stepC bareCopy.mem true Task.plan (μD T δ) (.reply (num tc j) (γT T δ 18) (pT T δ 18 j)) (w, s) =
      PMF.pure (.quiet, { w with runs := w.runs.set (num tc j) (keptT T δ j) },
        ((if s.1 j = none then Function.update s.1 j (some (outOf w (keptT T δ j) (ended tc (γT T δ)) v)) else s.1), s.2)) := by
  rw [settle_keeper hgo _ hj w s hr]
  have e := pass_later (μD T δ) enter_draw { w with runs := w.runs.set (num tc j) (keptT T δ j) } (keptT T δ j)
    (ended tc (γT T δ)) s v (keptT_rid j) hp (keptT_new j) (keptT_new' j)
  rw [keptT_seat] at e
  rw [e]
  exact (PMF.pure_map _ _).trans rfl

theorem step_first (hgo : Goes tc (γT T δ) 17) (w : World Gc) (s : Uc.σ) (hr : Ready (T := T) (δ := δ) w s0)
    (hp : w.committed = []) :
    stepC bareCopy.mem true Task.plan (μD T δ) (.reply (num tc s0) (γT T δ 18) (pT T δ 18 s0)) (w, s) =
      let w' : World Gc := { w with runs := w.runs.set (num tc s0) (keptT T δ s0) }
      if w'.Sound Task.plan (keptT T δ s0).transcript then
        (w'.redraw Task.plan (keptT T δ s0) (ended tc (γT T δ))).bind fun aim => (unif (Table Gc)).bind fun π =>
          PMF.pure (.quiet, { w' with committed := [(ridC tc (γT T δ), w'.added (keptT T δ s0) (ended tc (γT T δ)) aim π)] },
            ((if s.1 s0 = none then Function.update s.1 s0 (some (outOf w (keptT T δ s0) (ended tc (γT T δ))
              (w'.added (keptT T δ s0) (ended tc (γT T δ)) aim π))) else s.1), s.2))
      else PMF.pure (.quiet, { w' with committed := [(ridC tc (γT T δ), 0)] },
        ((if s.1 s0 = none then Function.update s.1 s0 (some (outOf w (keptT T δ s0) (ended tc (γT T δ)) 0)) else s.1), true)) := by
  rw [settle_keeper hgo _ s0_three w s hr]
  have e := pass_first_draw (T := T) (δ := δ) { w with runs := w.runs.set (num tc s0) (keptT T δ s0) } (keptT T δ s0)
    (ended tc (γT T δ)) s (keptT_rid s0) hp (index_keptT _ hr.tables s0) (keptT_new s0) (keptT_new' s0)
  rw [keptT_seat] at e
  rw [e]
  dsimp only
  by_cases hs : World.Sound Task.plan { w with runs := w.runs.set (num tc s0) (keptT T δ s0) } (keptT T δ s0).transcript
  · rw [if_pos hs, if_pos hs]
    refine (PMF.map_bind _ _ _).trans (congrArg _ (funext fun aim => ?_))
    refine (PMF.map_bind _ _ _).trans (congrArg _ (funext fun π => ?_))
    exact (PMF.pure_map _ _).trans rfl
  · rw [if_neg hs, if_neg hs]
    exact (PMF.pure_map _ _).trans rfl
end MoulinMajority.Packed.Ablation.Game.Cover
