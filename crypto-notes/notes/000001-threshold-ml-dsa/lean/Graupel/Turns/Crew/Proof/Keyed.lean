import Graupel.Proof.Top.OutKeys
import Graupel.Statement.Claim
/-! # Graupel's game with the keys of the PRF's game gives no more than the real game -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Function Common Common.Threshold Common.Hop Graupel.Out Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (serve_kept map_twice map_then then_map then_assoc lazy_of_fixed fixed_sample)
open scoped ENNReal
variable {E : Evaluator} (F : Graupel.Primitives E) (T N : ℕ) (mo : Graupel.Moment) (C : Finset Party)

theorem le_forge (A : Graupel.Adversary F T N) :
    (lazy Graupel.Oracle.dist (real F T N mo C A) (fun _ => none) true).toReal ≤ forge F T N mo C A := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_random]
  have one (p : PMF Prop) : p.map (fun b => decide b) true ≤ p True :=
    ((PMF.map_apply ..).trans ((tsum_eq_single True fun b ne =>
      if_neg fun e => ne (eq_true (of_decide_eq_true e.symm))).trans (if_pos (by simp)))).le
  refine le_trans ?_ (one _)
  rw [← lazy_map]
  have e : (fun b => decide b) <$> (Graupel.model F T N).game C (Graupel.goal F T N mo) A =
      play (Graupel.opening F T N C call) (Graupel.model F T N).answer (Graupel.verdict F T N mo call) A := by
    simp only [Model.game, Model.play, play, Graupel.opening, Graupel.verdict, Graupel.scheme, via_self, then_map, map_then, then_assoc]
  rw [e, real, run]
  refine lazy_of_fixed _ fun g => play_le g (fun s t => s = (t, ())) (fun G G' le => ?_) (fun x s t G G' e le => ?_)
    (fun a s t e => ?_) A
  · rw [fixed_map g _ (Graupel.opening ..), Hop.avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rw [answer_eq, Hop.avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rfl
theorem keyed_back (K : Party × Party → Key) (g) (x : Move (Graupel.scheme F T N)) (t s) (G G' : _ → ℝ≥0∞) (h : Keyed F T N C K s t)
    (le : ∀ r t' s', Keyed F T N C K s' t' → G (r, t') ≤ G' (r, s')) :
    avg (fixed g (Graupel.hosting F T N call (fun p x (u : Unit) =>
      (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x t)) G ≤
      avg (fixed g (Graupel.hosting F T N call (direct F) x s)) G' := by
  have same {r} : avg (.pure (r, t)) G ≤ avg (.pure (r, s)) G' := by rw [avg_pure, avg_pure]; exact le _ _ _ h
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact same
  · obtain ⟨log, bad, states⟩ := id h
    obtain ⟨s, _⟩ := s; obtain ⟨t, _⟩ := t
    have ok : Out.Allowed F T N s i n x ↔ Out.Allowed F T N t i n x := by simp only [Out.Allowed, show s.log = t.log from log]
    rw [Out.hosting_step, Out.hosting_step]
    by_cases a : Out.Allowed F T N s i n x
    swap; rw [if_neg a, if_neg (mt ok.2 a)]; exact same
    obtain ⟨p, k, run, batch, et, es, ans⟩ := states i fun m => a.1 (bad i m)
    have own : moved ⟨p, run, batch⟩ n x = seat p <$> moved ⟨p, run, batch⟩ n x := moved_keys p.keys p run batch n x
    rw [if_pos a, if_pos (ok.1 a), show s.state i = _ from es, show t.state i = _ from et]
    erw [own, moved_keys k p run batch n x, serve_kept (r := route F C call _ p) fun _ => rfl,
      serve_kept (r := Graupel.primitives F k) fun _ => rfl, funext ans]
    simp only [Hop.via_map, map_twice]
    erw [fixed_map, fixed_map, Hop.avg_map, Hop.avg_map]
    refine avg_le_avg fun y _ => le _ _ _ ⟨by simp only [Out.after, seat, show s.log = t.log from log],
      fun j m => List.mem_cons_of_mem _ (bad j m), fun j m => ?_⟩
    by_cases e : j = i
    · subst e; exact ⟨p, k, _, _, update_self .., update_self .., ans⟩
    · obtain ⟨p, k, run, batch, et, es, ans⟩ := states j m
      exact ⟨p, k, run, batch, (update_of_ne e ..).trans et, (update_of_ne e ..).trans es, ans⟩
  · exact same
  · exact x.elim
theorem keyed_le (A : Graupel.Adversary F T N) :
    (prf F true).chance (fun _ => (toPrf F T N mo C).run A ()) ≤ forge F T N mo C A := by
  refine le_trans ?_ (le_forge F T N mo C A)
  rw [prf_true, toPrf_run]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Graupel.Oracle Graupel.Oracle.Ans Bool) :
      avg q (fun b => lazy Graupel.Oracle.dist (f b) (fun _ => none) true) =
      lazy Graupel.Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, table, own, id, deal⟩ := deal_eq F T N
  simp only [real, Out.routed, run, play, Graupel.opening, deal, via_self, map_then, then_assoc, fixed_bind, fixed_sample, bind_true]
  refine le_of_eq_of_le (Hyb.avg_comm _ _ _) (avg_le_avg fun x _ => ?_)
  refine le_of_le_of_eq ?_ (avg_mix (fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C) _)
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  have key {p p'} (e : p = p') (s t) (h : Keyed F T N C K s t) := (val_le_rel (fun t s => Keyed F T N C K s t)
    (fun a t s h => (congrArg (fixed g · true) (verdict_log F T N mo call a h.1)).ge) (keyed_back F T N C K g) p t s h).trans_eq
    (congrArg (val _ _ · s) e)
  refine key (congrArg (fun f => A (table x, f)) (funext fun i => ?_)) _ _
    ⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]; rfl
    · simp only [h, if_false]; rfl
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [Graupel.primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
end Graupel.Turns.Crew
