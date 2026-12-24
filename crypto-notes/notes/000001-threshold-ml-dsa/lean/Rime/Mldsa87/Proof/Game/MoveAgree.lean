import Rime.Mldsa87.Proof.Game.MoveRound
import Rime.Mldsa87.Proof.Game.MoveSess
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α β : Type} (h : Fin ρ.n)

theorem run_up (f : α → β) (p : Y (signer ρ W) α) : (f <$> up h p).run = Option.map f <$> p.run.via (ren h) :=
  congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
theorem opening_up : setup (W := counting W h) = (fun r => (r.1, mvState h r.2)) <$> (setup (W := W)).via (ren h) := by
  simp only [setup, Hop.via_bind, Hop.via_pure, via_each, via_ite, via_sample, pm_bind, pm_pure]
  rfl
theorem back_request (m : ℕ) (y : Masked.Req ρ W) (r : Option (moveReq h y).Rep) :
    backReply h (.request m y) r = r.map (backRep h y) := by cases y <;> cases r <;> rfl
theorem answer_up (x : Tests) (y : Move ρ W) (s : State ρ W) :
    (fun r => (backReply h y r.1, r.2)) <$> answer x (moveMove h y) (mvState h s) =
    (fun r => (r.1, mvState h r.2)) <$> (answer x y s).via (ren h) := by
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  cases y with
  | name p =>
    simp only [answer, moveMove, mvState, Hop.via_pure, pm_pure, Option.map_eq_none_iff]
    refine congrArg (fun s => Prog.ret ((), s)) ?_
    split <;> rfl
  | start j =>
    cases params with
    | none => rfl
    | some p =>
      simp only [answer, moveMove, mvState, Option.map_some, round1_up, run_up, via_ite, Hop.via_bind, Hop.via_pure, pm_ite, pm_bind,
        pm_pure, bind_map_left, backReply, List.map_append, List.map_cons, List.map_nil, Option.map_map, comp_def, back_mvSent]
      rfl
  | deliver m r =>
    cases params with
    | none => rfl
    | some p =>
      simp only [answer, moveMove, mvState, Option.map_some, List.getElem?_map]
      rcases runs[m]? with _ | ⟨j, _ | a⟩
      · rfl
      · rfl
      · simp only [Option.map_some, round_up, run_up, Hop.via_bind, Hop.via_pure, pm_bind, pm_pure, bind_map_left, List.map_set]
        refine congrArg _ (funext fun o => ?_)
        rcases o with _ | ⟨m, _⟩
        · rfl
        · exact congrArg (fun m => Prog.ret (some m, _)) (back_mvSent h m)
  | recover j r =>
    cases params with
    | none => rfl
    | some p =>
      simp only [answer, moveMove, mvState, Option.map_some, recover_up, run_up, via_ite, Hop.via_bind, Hop.via_pure, pm_ite, pm_bind,
        pm_pure, bind_map_left, List.map_append, Option.toList_map, Option.isSome_map]
      rfl
  | ack j gid =>
    simp only [answer, moveMove, via_ite, Hop.via_bind, Hop.via_map, Hop.via_pure, via_sample, pm_ite, pm_bind, pm_pure]
    rfl
  | request m y =>
    simp only [answer, moveMove, mvState, List.getElem?_map]
    rcases procs[m]? with _ | ⟨g, a⟩
    · cases y <;> rfl
    · have e := congrArg (fun p => Prog.via ((mvHeld h a).answer (T := signer ρ (counting W h))) p) (session_ask h g a.toShare y (kept m))
      simp only [Hop.via_map, via_via] at e
      rw [funext (ask_answer h a)] at e
      have e' := congrArg (fun p => (fun r => (r.1, (⟨seed, vk, params.map (mvParams h),
        runs.map fun y => (y.1, y.2.map (mvInst h)), procs.map fun y => (mvGroup h y.1, mvHeld h y.2),
        update (fun m => mvStore h (kept m)) m r.2.1, r.2.2.map (g.gid, a.i, ·) ++ mvLog h log⟩ : State ρ (counting W h)))) <$> p) e
      simp only [Functor.map_map] at e'
      simp only [Option.map_some, Hop.via_map, via_via, Functor.map_map, back_request]
      refine e'.trans (congrArg (· <$> _) (funext fun r => ?_))
      simp only [mvLog, List.map_append, List.map_map, Prod.mk.injEq, State.mk.injEq, true_and]
      exact ⟨(comp_update (mvStore h) kept m r.2.1).symm, rfl⟩
theorem under_log (l : Log ρ W) (gid : Dig) :
    under (G := setting ρ (counting W h)) (mvLog h l) gid = (under (G := setting ρ W) l gid).map fun y => (y.1, mvNote h y.2) := by
  simp only [under, mvLog, List.filter_map, List.map_map]; rfl
theorem note_inj : Injective (mvNote (W := W) h) := fun a b e => by
  cases a <;> cases b <;> simp_all [mvNote]
theorem mem_mv {l : List (Fin ρ.n × Note (setting ρ W))} {j} {y : Note (setting ρ W)} :
    (j, mvNote h y) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, y) ∈ l :=
  List.mem_map_of_injective (f := Prod.map id (mvNote h)) (a := (j, y)) (injective_id.prodMap (note_inj h))
theorem core_up (weak : Bool) (f : Output ρ W) (s : State ρ W) :
    core weak (mvOut h f) (mvState h s) = (core weak f s).via (ren h) := by
  have b {l : List (Party (setting ρ W) × Note (setting ρ W))} {j : Party (setting ρ (counting W h))} {S : SignerSet (setting ρ (counting W h))} {c m} :
    (j, Note.bind S c m) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, Note.bind (G := setting ρ W) S c m) ∈ l := mem_mv (W := W) h (y := .bind S c m)
  have g {l : List (Party (setting ρ W) × Note (setting ρ W))} {j : Party (setting ρ (counting W h))} {c m} :
    (j, Note.answer c m) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, Note.answer (G := setting ρ W) c m) ∈ l := mem_mv (W := W) h (y := .answer c m)
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  cases params with
  | none => rfl
  | some p =>
    simp only [core, mvOut, mvState, Option.map_some, Option.elim_some, check_up, run_up, Hop.via_bind, bind_map_left]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.elim_some, Hop.via_bind, Hop.via_pure, via_pointOf, under_log, Released, b, g]
      rfl
theorem agrees (ρ : Row) (W : World ρ.n) (h : Fin ρ.n) : Agrees W h := ⟨opening_up h, answer_up h, core_up h⟩
end Rime.Mldsa87.MaskedForm.Model.Moves
