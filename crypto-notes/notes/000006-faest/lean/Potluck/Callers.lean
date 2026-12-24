import Potluck.Deployment
import Potluck.Static.Main
import Potluck.Threshold.Count
/-! Behind callers that follow rule (b) or (c), no forger breaks the rules. -/
namespace Faest
open Prog hiding pure bind
namespace Callers
open Thr Thr.Once
variable {G : Group} {ok : G.Sid → G.Quorum → Bool}

def Approved (ok : G.Sid → G.Quorum → Bool) (votes : List G.Vote) : Prop := ∀ v ∈ votes, ok v.req.sid v.req.Q = true

theorem coordinated {β} {what : G.Vote → β} (hr : G.records = true) (hp : G.Policy ok) {s : G.State} (h : Approved ok s.votes) (sid) :
    G.Coordinated what s sid := by
  have get (v) (hv : v ∈ s.votes.filter (·.req.sid = sid)) : ok sid v.req.Q = true := by
    obtain ⟨a, b⟩ := List.mem_filter.1 hv
    exact of_decide_eq_true b ▸ h v a
  exact .inr ⟨hr, (hp sid).imp (fun e v hv w hw => e _ _ (get v hv) (get w hw)) fun e v hv => e _ (get v hv)⟩

theorem step {k pk share keys} (q : G.Call) (s : G.State) (h : Approved ok s.votes) :
    All (fun r => Approved ok r.2.votes) ((G.callers ok q).simulate (G.oracles k pk share keys) s) := by
  cases q with
  | round1 sid i Q msg =>
    simp only [Group.callers]
    split
    · next e =>
      simp only [ask, simulate_query, simulate_pure, Group.oracles, bind_eq, pure_eq]
      refine all_bind.2 ?_
      repeat' first
        | with_reducible exact all_pure.2 (all_pure.2 h)
        | exact all_pure.2 (all_pure.2 (List.forall_mem_cons.2 ⟨e, h⟩))
        | (with_reducible refine all_then fun _ => ?_)
        | split
    · exact h
  | _ =>
    simp only [Group.callers, ask, simulate_query, simulate_pure, Group.oracles, bind_eq, pure_eq]
    refine all_bind.2 ?_
    repeat' first
      | with_reducible exact all_pure.2 (all_pure.2 h)
      | (with_reducible refine all_then fun _ => ?_)
      | split

theorem stepS (E : Static.Setup G) {k pk lbl share} (q : Static.Call G) (s : Static.State G) (h : Approved ok s.votes) :
    All (fun r => Approved ok r.2.votes) ((Static.callers ok q).simulate (Static.oracles E k pk lbl share) s) := by
  cases q with
  | ro q => exact fun _ => h
  | round1 sid i Q msg known =>
    simp only [Static.callers]
    split
    · next e =>
      simp only [ask, simulate_query, simulate_pure, Static.oracles, bind_eq, pure_eq]
      refine all_bind.2 ?_
      repeat' first
        | with_reducible exact all_pure.2 (all_pure.2 h)
        | exact all_pure.2 (all_pure.2 (List.forall_mem_cons.2 ⟨e, h⟩))
        | (with_reducible refine all_then fun _ => ?_)
        | split
    · exact h
  | _ =>
    simp only [Static.callers, ask, simulate_query, simulate_pure, Static.oracles, bind_eq, pure_eq]
    refine all_bind.2 ?_
    repeat' first
      | with_reducible exact all_pure.2 (all_pure.2 h)
      | (with_reducible refine all_then fun _ => ?_)
      | split

theorem play (A : G.Forger) : All (fun r => Approved ok r.2.2.votes) (G.play fun pk => (A pk).lift (G.callers ok)) := by
  simp only [Group.play, bind_eq, pure_eq, simulate_lift]
  refine all_then fun kp => all_then fun share => all_then fun keys => all_bind.2 ?_
  exact all_simulate (I := fun s : G.State => Approved ok s.votes) step _ nofun

theorem playS (E : Static.Setup G) (A : Static.Forger G) :
    All (fun r => Approved ok r.2.2.votes) (Static.play E fun pk sh => (A pk sh).lift (Static.callers ok)) := by
  simp only [Static.play, bind_eq, pure_eq, simulate_lift]
  refine all_then fun kp => all_then fun lbl => all_then fun share => all_bind.2 ?_
  exact all_simulate (I := fun s : Static.State G => Approved ok s.votes) (stepS E) _ nofun

theorem never {m} (H : Query → BitVec m) {p : Prog (RO m) Bool} (h : All (· = false) p) : probWith H p ≤ 0 := by
  rw [probWith_eq]
  exact expect_le_on (all_lift _ h) fun b e => by simp [e, ind]

theorem count (p : G.Call → Bool) (q) : (G.callers ok q).AtMost p (if p q then 1 else 0) := by
  cases q with
  | round1 => simp only [Group.callers]; split; exact atMost_ask _; trivial
  | _ => exact atMost_ask (S := G.Api) _

theorem countS (p : Static.Call G → Bool) (q) : (Static.callers ok q).AtMost p (if p q then 1 else 0) := by
  cases q with
  | round1 => simp only [Static.callers]; split; exact atMost_ask _; trivial
  | _ => exact atMost_ask (S := Static.Api G) _

end Callers
open Callers

theorem callersSuffice : CallersSuffice := fun G ok A hf hr hp => by
  refine ⟨fun strong => ?_, fun q h pk => ?_⟩
  · have fixed (H) : probWith H (G.forges strong fun pk => (A pk).lift (G.callers ok)) ≤
        probWith H (G.game strong fun pk => (A pk).lift (G.callers ok)) := by
      have a := (rulesSuffice G strong (fun pk => (A pk).lift (G.callers ok)) hf).1 H
      have b := never H (p := G.breaksRules fun pk => (A pk).lift (G.callers ok)) (by
        simp only [Group.breaksRules, bind_eq, pure_eq]
        refine (play (ok := ok) A).bind fun r h => all_pure.2 ?_
        simp only [decide_eq_false_iff_not, Classical.not_not]
        exact coordinated (s := G.honestPart r.2.2) hr hp fun v hv => h v (List.mem_filter.1 hv).1)
      grind
    refine ⟨fixed, ?_⟩
    have := probROM_le_of_probWith (p := G.forges strong fun pk => (A pk).lift (G.callers ok))
      (p₁ := G.game strong fun pk => (A pk).lift (G.callers ok)) (p₂ := .pure false) (ε := 0)
      fun H => by have := fixed H; have e : probWith H (.pure false) = 0 := rfl; grind
    have e : probROM (m := G.C.P.M) (.pure false) = 0 := rfl
    grind
  · obtain ⟨a, b, c, d, e, f⟩ := h pk
    exact ⟨fun t => (a t).lift (Callers.count _), b.lift (Callers.count _), c.lift (Callers.count _), d.lift (Callers.count _), e.lift (Callers.count _), f.lift (Callers.count _)⟩

theorem Static.callersSuffice : Static.CallersSuffice := fun G E ok A hc hr hp => by
  refine ⟨fun H F strong => ?_, fun q h pk sh => ?_⟩
  · have a := Static.rulesSuffice G E hc H F strong fun pk sh => (A pk sh).lift (Static.callers ok)
    have b := never H (p := Static.breaksRules E F fun pk sh => (A pk sh).lift (Static.callers ok)) (by
      simp only [Static.breaksRules, Static.withPrf, bind_eq, pure_eq]
      refine all_bind.2 (((playS (ok := ok) E A).simulate _ _).bind fun r h => all_pure.2 (all_pure.2 ?_))
      simp only [decide_eq_false_iff_not, Classical.not_not]
      exact coordinated hr hp h)
    grind
  · obtain ⟨a, b, c, d, e, f⟩ := h pk sh
    exact ⟨fun t => (a t).lift (countS _), b.lift (countS _), c.lift (countS _), d.lift (countS _), e.lift (countS _), f.lift (countS _)⟩

end Faest
