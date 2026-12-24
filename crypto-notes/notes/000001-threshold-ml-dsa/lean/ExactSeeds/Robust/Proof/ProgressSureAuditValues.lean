import ExactSeeds.Robust.Proof.ProgressSureDefs
/-! Progress: a refusal on true replies is one of the steps on true values. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open LowerBounds.Exact (fixedHash)
open Protocol (topsIn)
open Runs (unmarked_iff honest_eq small_of_valid)
open ExactSeeds.Proof (marks)
open ExactSeeds.Proof.Loop (AllClear honest_marked honest_capped join_range capped_eq)

variable {E : Runs.Scene} {st : E.St}
/-- The replies that decide a refusal are the true values. -/
structure Exact (st : E.St) (r : Request E.Γ) (v : List Reply) (x : Reply) (a : ℕ) : Prop where
  top : ∀ w u, v = .tops w :: u → w a = tops (E.a.2.app (modq (st.values.nonce (r.name a))))
  mark : ∀ side φ, E.stepAt r v = .mark side → x = .marks φ → φ a = E.markV r st.values side a (E.shiftV r st.values side a)
  low : ∀ g L, E.stepAt r v = .low a g → x = .low L → L = E.lowAt r st.values v a g
  band : ∀ g D m, E.stepAt r v = .band a g D → x = .band m → m = E.bandAt r st.values g D
theorem exact_none (V : E.Γ.Valid) (key : size E.s.2 ≤ 4) (K : Core E.C (Sound.hints E) st) (S : Sound.Seconds st) (T : Sound.Tied st)
    {j r v x a} (sent : HasSent st j r (v ++ [x])) (l : a < r.attempts.length) (ref : r.Refuses (Sound.hints E r (v ++ [x]).head?) v x a)
    (t : Exact st r v x a) : ∃ g, honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu r.msg) (st.values.nonce (r.name a))
      (st.values.gate g) = pure none := by
  by_cases c : AllClear E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) (st.values.nonce (r.name a))
  swap
  · exact ⟨default, honest_marked c _⟩
  have wired := T.wired (Sound.live_attempt K sent.has l).1 (Sound.live_attempt K sent.has l).2
  have clear := (unmarked_iff marks l wired).2 c
  obtain ⟨side, φ, k, rfl⟩ | ⟨g, L, k, rfl⟩ | ⟨g, D, m, k, rfl⟩ := refuses_step ref
  all_goals have k' := (Sound.stepAt_hints r v).trans (stepAt_of (List.prefix_append _ _) k nofun)
  · have z := ((refuses_mark k).1 ref).1
    refine (z ((t.mark side φ k' rfl).trans ?_)).elim
    cases side
    · simpa only [Runs.Scene.φ0, Runs.Scene.s0, if_pos l] using clear _ List.mem_cons_self
    · simpa only [Runs.Scene.φ1, Runs.Scene.s1, if_pos l, if_pos (clear _ List.mem_cons_self)] using clear (E.φ1 r st.values) (by simp)
  · have eL := t.low g L k' rfl
    obtain ⟨w, _, _, _, _, _, rfl, -⟩ := step_tail (a := a) (g := g) (by rw [k]; rfl)
    have top := t.top w _ rfl
    have shut := (refuses_count k rfl).1 ref
    replace eL : L = E.lowAt r st.values (E.five r st.values) a g := by
      rw [eL]
      unfold Runs.Scene.lowAt
      rw [Sound.chal_true l top]
      simp only [topsIn, Runs.Scene.five, Runs.Scene.top0, if_pos l, top]
      rfl
    rw [eL] at shut
    refine ⟨_, (honest_eq (g := g) l key (small_of_valid V) (T.gate _) c).trans (congrArg pure (if_neg fun x => x.1 ?_))⟩
    rw [← Sound.eps_true l top, show topsIn (E.five r st.values) a = w a from (if_pos l).trans top.symm]
    exact shut
  · have em := t.band g D m k' rfl
    obtain ⟨u, L, w, rfl, e1, -, e2, hd, bn, rfl⟩ := step_band k
    obtain ⟨u, rfl⟩ : ∃ u', u = .tops w :: u' := by
      rcases u with _ | ⟨_, u⟩ <;> cases hd
      exact ⟨u, rfl⟩
    have top := t.top w _ rfl
    have fails := (refuses_banded k rfl).1 ref
    have eL := Sound.low_true T l top ((Sound.stepAt_hints r (.tops w :: u)).trans e1) (S j r (.tops w :: u) L a g (sent.take (by simp)) e2)
    refine ⟨_, (honest_eq (g := g) l key (small_of_valid V) (T.gate _) c).trans (congrArg pure (if_neg fun x => ?_))⟩
    rw [← Sound.eps_true l top, show topsIn (E.five r st.values) a = w a from (if_pos l).trans top.symm, ← eL] at x
    exact x.2.elim bn.2 (em ▸ fails)
theorem exact_turned {X : Setup} {st : X.St} (k₁ : size X.s.1 ≤ 4) (k₂ : size X.s.2 ≤ 4) (I : Ideal st) {j r v x a}
    (sent : HasSent st j r (v ++ [x])) (l : a < r.attempts.length) (ref : r.Refuses (hintOf X.H X.pk r (v ++ [x]).head?) v x a)
    (t : Exact (E := scene X) st r v x a) : Turned X r.msg (st.values.nonce (r.name a)) := by
  obtain ⟨g, e⟩ := exact_none (E := scene X) X.fits.profile k₂ (I.reach.core X.fits.profile (few X)) I.seconds I.tied sent l ref t
  have e' := (honest_capped (H := X.H) (σ := X.Γ.σ) (A := X.a.2) (mu := (scene X).mu r.msg) k₁ k₂
    (join_range (I.tied.kept (st.values.parts (r.name a)).1).1 (I.tied.fresh (st.values.parts (r.name a)).2).1) (I.tied.gate g)).symm.trans e
  rw [← capped_eq] at e'
  by_cases c : X.Γ.σ.Over (leakW (X.a.2.app (modq (st.values.nonce (r.name a)))) 0) (leakY (st.values.nonce (r.name a)) 0)
  exacts [.inr c, .inl ((if_neg c).symm.trans e')]
end ExactSeeds.Robust.Proof.Progress
