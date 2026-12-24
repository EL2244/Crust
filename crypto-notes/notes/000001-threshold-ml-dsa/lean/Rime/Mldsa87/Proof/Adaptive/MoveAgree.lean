import Rime.Mldsa87.Proof.Adaptive.Move
import Rime.Mldsa87.Proof.Adaptive.MoveRound
import Rime.Mldsa87.Proof.Adaptive.MoveSess
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α β : Type} (cs : Finset (Fin ρ.n) × Fin ρ.n)

theorem run_up (f : α → β) (p : Y (signer ρ W) α) : (f <$> up cs p).run = Option.map f <$> p.run.via (ren cs) :=
  congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
theorem opening_up : opening (W := recast W cs) = (fun r => (r.1, mvAState cs r.2)) <$> (opening (W := W)).via (ren cs) := by
  simp only [opening, Hop.via_bind, Hop.via_pure, via_each, via_sample, pm_bind, pm_pure]
  rfl
theorem back_request (m : ℕ) (y : Masked.Req ρ W) (r : Option (moveReq cs y).Rep) :
    backReply cs (.request m y) r = r.map (backRep cs y) := by cases y <;> cases r <;> rfl
theorem answer_up (x : Tests) (y : Act ρ W) (s : State ρ W) :
    (fun r => (backAct cs y r.1, r.2)) <$> answer x (mvAct cs y) (mvAState cs s) =
    (fun r => (r.1, mvAState cs r.2)) <$> (answer x y s).via (ren cs) := by
  obtain ⟨⟨seed, vk, params, runs, procs, kept, log⟩, B⟩ := s
  cases y with
  | corrupt i => simp only [answer, mvAct, mvAState, Hop.via_pure, pm_pure, backAct, secret_mv, secret_back]
  | move y =>
  cases y with
  | name p =>
    simp only [answer, mvAct, moveMove, mvAState, mvState, Hop.via_pure, pm_pure, Option.map_eq_none_iff]
    refine congrArg (fun s => Prog.ret ((), s)) ?_
    split <;> rfl
  | start j =>
    cases params with
    | none => rfl
    | some p =>
      simp only [answer, mvAct, moveMove, mvAState, mvState, Option.map_some, round1_up, run_up, via_ite, Hop.via_map, Hop.via_pure,
        pm_ite, pm_pure, drawn_map, drawn_ren, Functor.map_map, backAct, backReply, List.map_append, List.map_cons,
        List.map_nil, Option.map_map, comp_def, back_mvSent]
      rfl
  | deliver m r =>
    cases params with
    | none => rfl
    | some p =>
      simp only [answer, mvAct, moveMove, mvAState, mvState, Option.map_some, List.getElem?_map]
      rcases runs[m]? with _ | ⟨j, _ | a⟩
      · rfl
      · rfl
      · simp only [Option.map_some, round_up, run_up, via_ite, Hop.via_map, Hop.via_pure, pm_ite, pm_pure, drawn_map, drawn_ren,
          Functor.map_map, List.map_set]
        split
        · refine congrArg (· <$> _) (funext fun o => ?_)
          rcases o with ⟨_ | ⟨m, _⟩, c⟩
          · rfl
          · exact congrArg (fun m => (some m, _)) (back_mvSent cs m)
        · rfl
  | recover j r =>
    cases params with
    | none => rfl
    | some p =>
      simp only [answer, mvAct, moveMove, mvAState, mvState, Option.map_some, recover_up, run_up, via_ite, Hop.via_map, Hop.via_pure,
        pm_ite, pm_pure, drawn_map, drawn_ren, Functor.map_map, List.map_append, Option.toList_map, Option.isSome_map,
        backAct, backReply]
  | ack j gid =>
    have e : (sample (unif Key) >>= fun rnd => (identitySign (W := recast W cs) (seed j) "ack" gid rnd).run) =
        (sample (unif Key) >>= fun rnd => (identitySign (W := W) (seed j) "ack" gid rnd).run).via (ren cs) := rfl
    simp only [answer, mvAct, moveMove, mvAState, mvState, e, drawn_ren, via_ite, Hop.via_map, Hop.via_pure, pm_ite, pm_pure,
      Functor.map_map]
    rfl
  | request m y =>
    simp only [answer, mvAct, moveMove, mvAState, mvState, List.getElem?_map]
    rcases procs[m]? with _ | ⟨g, a⟩
    · cases y <;> rfl
    · simp only [Option.map_some, show (mvHeld cs a).i = a.i from rfl]
      by_cases c : a.i ∉ B.bad
      · simp only [if_pos c]
        have e := congrArg (fun p => Prog.via ((mvHeld cs a).answer (T := signer ρ (recast W cs))) p) (session_ask cs g a.toShare y (kept m))
        simp only [Hop.via_map, via_via] at e
        rw [funext (ask_answer cs a), ← via_via] at e
        have d := congrArg drawn e
        rw [drawn_map, drawn_map, drawn_ren] at d
        have e' := congrArg (fun p => (fun r => (r.1.1, ((⟨seed, vk, params.map (mvParams cs),
          runs.map fun y => (y.1, y.2.map (mvInst cs)), procs.map fun y => (mvGroup cs y.1, mvHeld cs y.2),
          update (fun m => mvStore cs (kept m)) m r.1.2.1, r.1.2.2.map (g.gid, a.i, ·) ++ mvLog cs log⟩ : Model.State ρ (recast W cs)),
          B.note a.i r.2))) <$> p) d
        simp only [Functor.map_map] at e'
        simp only [Hop.via_map, Functor.map_map, backAct, back_request]
        refine e'.trans (congrArg (· <$> _) (funext fun r => ?_))
        simp only [mvLog, List.map_append, List.map_map, Prod.mk.injEq, State.mk.injEq, true_and]
        refine ⟨⟨(comp_update (mvStore cs) kept m r.1.2.1).symm, ?_⟩, ?_⟩ <;> first | rfl | trivial
      · simp only [if_neg c, Hop.via_pure, pm_pure]
        cases y <;> rfl
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
