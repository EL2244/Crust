import Rep3.Spec.AdaptiveSanity
import Rep3.EndToEnd.AdaptiveQuantum
import Rep3.EndToEnd.SanityParts
import Rep3.EndToEnd.SanityBound
/-! The theorems of `Spec/AdaptiveSanity.lean`. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open Faest.Quantum
open Thr.Once (all_then)

namespace Adaptive
variable {D : Scenario}

theorem playIsTheGame : PlayIsTheGame := fun D strong A => by
  simp only [advantage, play, bind_eq, pure_eq, bind_assoc', pure_bind']

theorem mirrors (s : Game D.C) (pre) : Sanity.Mirrors (D.corrupting s.corrupt)
    { s.memory with votes := s.memory.votes.filter (s.corrupt ≠ some ·.party) }
    ((trio D.C).honestPart (Sanity.ledger (D.corrupting s.corrupt) s.memory pre)) :=
  have h := Sanity.mirrors_ledger (D := D.corrupting s.corrupt) s.memory pre
  ⟨rfl, List.filter_congr fun v _ => by simp [Sanity.ledger], rfl, h.nodup, fun v m => h.covers v (List.mem_filter.1 m).1⟩

theorem sameWins : SameWins := fun _ owner strong out s pre => (mirrors s pre).wins owner strong out

theorem serve_static {α} (c) (P : Prog (Needs D.C) α) (runs ring) :
    (((P.simulate (serve (realBox D) c) runs).simulate (drawKeys D.C _) ring).bind fun r =>
      .pure ((r.1.1, r.2), fun job => net D c job (r.1.2 job))) =
    (P.simulate (keys D.C) ring).simulate (realBoxes (D.corrupting c)) fun job => net D c job (runs job) := by
  induction P generalizing runs ring with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i runs ring)
  | query q k ih =>
    cases q with
    | box m =>
      have := staticBox_eq D c m (fun job => net D c job (runs job)) (runs m.job) rfl
      simp only [staticBox] at this
      simp only [simulate_query, simulate_bind, serve, realBox, keys, bind_eq, pure_eq, step_simulate, bind_assoc', pure_bind',
        simulate_pure, ih, this, update_map (net D c)]
    | key name =>
      simp only [simulate_query, simulate_bind, serve, keys, drawKeys, pure_eq, bind_assoc', pure_bind', simulate_pure, ih,
        Keys.lazily_simulate]

theorem callsAreStatic : CallsAreStatic := fun D owner s q ring => by
  simp only [oracles, bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind', ← serve_static]

theorem lateCorruptionShows : LateCorruptionShows := fun D owner s i h =>
  ⟨_, by simp only [oracles, h]; rfl, rfl, fun _ => rfl, fun name m => by simp only [oracles]; rw [ite_eq_left (by simpa using m)]; rfl⟩

theorem forger_mute (c pk sh) :
    All (fun r => r.2 = []) ((D.corrupting c).forger (Sanity.mute D.C) (guessing D c (atOnce none (Sanity.careful D))) pk sh) := by
  unfold Scenario.forger guessing atOnce Sanity.careful Sanity.runJob
  generalize Sanity.sweep ++ Sanity.sweep = l
  simp only [bind_eq, pure_eq, Option.elim_none, pure_bind', lift_bind, lift_pure, simulate_bind, simulate_pure, bind_assoc']
  refine all_then fun _ => all_then fun _ => all_then fun _ => ?_
  simp only [ask, lift_query, simulate_query, copy, oracles, Scenario.parties, Scenario.move, serve, relayBox, look, static, drawKeys,
    Scenario.simulatedParties, bind_eq, pure_eq, query_bind, pure_bind', lift_pure, simulate_bind, simulate_pure, bind_assoc']
  refine all_then fun _ => (Sanity.move_mute (D := D.corrupting c) _ _ _ _).bind fun r h => ?_
  have no (i) (e : c ≠ some i) (k own) : outputs (shown (splice c k own r.1)) i = none := by
    have := h i
    simp only [outputs, shown, splice, ite_eq_right e] at this ⊢
    cases e : r.1.status i <;> simp_all
  by_cases e : c = some 0
  · simp [no 1 (by simp [e])]
  · simp [no 0 e]

theorem atOnce_bounded {A : Adversary D.C} {qr qs} (h : A.Bounded qr qs) : (atOnce none A).Bounded qr qs := fun _ =>
  ⟨(h _).1.lift fun q => atMost_ask (S := Requests D.C) (.call q), (h _).2.lift fun q => atMost_ask (S := Requests D.C) (.call q)⟩

theorem leakBeatsBound : LeakBeatsBound := fun D hD strong η hη => by
  have b : (atOnce none (Sanity.careful D)).Bounded 0 0 := atOnce_bounded Sanity.careful_bounded
  have e (c) := Sanity.bound_mute (D := D.corrupting c) hD (guessing_bounded D c b) (forger_mute c) strong hη
  simp only [overGuesses, e]; grind

theorem quantumExtends : QuantumExtends := fun D A => by
  refine ⟨fun strong => ?_, fun c => ?_⟩
  · simp only [quantumAdvantage, advantage, QProg.simulate_ofProg, bind_eq, pure_eq, ← QProg.ofProg_pure, ext_ofProg_bind]
    rw [QLift.acts_prob (QLift.acts_ofProg _), ext_qnorm_init, Rat.one_mul]
  · simp only [quantumGuessing, guessing, QProg.simulate_ofProg, ← QProg.ofProg_pure, ext_ofProg_bind]

end Adaptive

theorem static_terms {G : Group} (E : Static.Setup G) (H F strong) (B : Static.Forger G) {Q : Static.QuantumForger G}
    (e : Q = ⟨1, fun pk sh => .ofProg (B pk sh)⟩) :
    qProbWith H (G.C.qPreGame strong (Static.quantumReduction E Q)) = probWith H (G.C.preGame strong (Static.reduction E B)) ∧
    qProbWith H (Static.quantumCollision E Q) = probWith H (G.C.collisionGame (Static.collisionFinder E B)) ∧
    Static.qAdvPrf (qProbWith H) F (Static.quantumExperiment E strong Q) = Static.advPrf H F (Static.experiment E strong B) := by
  subst e
  have same (P : Prog G.C.O Bool) : qProbWith (d := 1) H (.ofProg P) = probWith H P := by
    rw [QLift.acts_probWith (QLift.acts_ofProg _), ext_qnorm_init, Rat.one_mul]
  obtain ⟨-, red, col, -⟩ := Static.qSameOnClassical G E B
  refine ⟨.trans (congrArg _ ?_) (same _), col ▸ same _, ?_⟩
  · simp only [Ctx.qPreGame, red, ext_ofProg_simulate, ext_ofProg_bind]; rfl
  · simp only [Static.qAdvPrf, Static.advPrf, Static.qWithPrf, Static.qWithRandom, Static.withPrf, Static.withRandom,
      Static.quantumExperiment, Static.experiment, Static.quantumPlay, Static.play, QProg.simulate_ofProg, bind_eq, pure_eq,
      ← QProg.ofProg_pure, ext_ofProg_bind, same]

theorem quantumBoundExtends : QuantumBoundExtends := fun D M strong A qr η => by
  obtain ⟨-, -, ctr, forger⟩ := quantumExtends D A
  obtain ⟨a, b, c⟩ := static_terms D.setup D.H D.prf strong (D.forger M A)
    (Q := D.quantumForger M ⟨1, fun start => .ofProg (A start)⟩) (congrArg _ (funext fun pk => funext fun sh => forger M pk sh))
  rw [Scenario.quantumBound, Scenario.bound, ctr, a, b, c]

theorem fewer {S α} {c : S.Q → Bool} {p : Prog S α} {n} (h : p.AtMost (fun _ => true) n) : p.AtMost c n :=
  lift_id p ▸ h.lift fun q => (atMost_ask (p := c) q).mono (by split <;> simp)

theorem fewerQ {S α m d} {c : S.Q → Bool} {c'} {p : QProg S m d α} {n} (h : p.AtMost (fun _ => true) (fun _ => true) n) :
    p.AtMost c c' n := by
  induction p generalizing n with
  | pure => trivial
  | unif _ _ ih | measure _ _ ih => exact fun i => ih i (h i)
  | gate _ _ _ ih => exact ih h
  | query q k ih =>
    simp only [QProg.AtMost, ite_true] at h ⊢
    split
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact fun r => (ih r (h.2 r)).mono (Nat.sub_le ..)
  | qquery x put _ k ih =>
    simp only [QProg.AtMost] at h ⊢
    split at h <;> split
    · exact ⟨h.1, ih h.2⟩
    · exact (ih h.2).mono (Nat.sub_le ..)
    next a b => exact absurd (List.any_eq_true.2 ((List.any_eq_true.1 b).imp fun _ e => ⟨e.1, rfl⟩)) a
    · exact ih h

theorem budgetsCount : BudgetsCount := fun _ _ =>
  ⟨fun _ h s => ⟨fewer (h s), fewer (h s)⟩, fun _ h s => ⟨fewer (h s), fewer (h s)⟩,
    fun _ h s => ⟨fun _ => fewerQ (h s), fewerQ (h s), fewerQ (h s)⟩, fun _ h s => ⟨fun _ => fewerQ (h s), fewerQ (h s), fewerQ (h s)⟩⟩

end Faest.Rep3.E2E
