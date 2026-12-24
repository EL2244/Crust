import Rime.Estimates.Repair.Proof.Forgery.MoveRound
open Common.Hop Rime.Model.Moves
noncomputable section
namespace Rime.Estimates.Repair.Model.Shift
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Moves (via_via via_each via_ite via_sample via_pointOf pm_bind pm_pure pm_ite)
variable {ρ : Row} {W : World ρ.n} {α β γ : Type} (h : Fin ρ.n)

theorem run_up (f : α → β) (p : Y (signer ρ W) α) : (f <$> up h p).run = Option.map f <$> p.run.via (ren h) :=
  congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
theorem step_mv (s : State ρ W) (r₀ : α) {p : Y (signer ρ W) (α × State ρ W)} {p' : Y (signer ρ (counting W h)) (α × State ρ (counting W h))}
    (e : p' = (fun r => (r.1, mvState h r.2)) <$> up h p) :
    (fun r => (r.1, r.2)) <$> ((·.getD (r₀, mvState h s)) <$> p'.run) =
      (fun r => (r.1, mvState h r.2)) <$> (((·.getD (r₀, s)) <$> p.run).via (ren h)) := by
  rw [e, run_up, Hop.via_map, Functor.map_map, Functor.map_map, Functor.map_map]
  exact congrArg (· <$> _) (funext fun o => by cases o <;> rfl)
theorem opening_up (d : ℕ) :
    setup (W := counting W h) d = (fun r => (r.1, mvState h r.2)) <$> (setup (W := W) d).via (ren h) := by
  simp only [setup, Hop.via_bind, Hop.via_pure, Model.Moves.via_each, Model.Moves.via_ite, Model.Moves.via_sample, pm_bind, pm_pure]
  rfl
theorem back_request (m : ℕ) (y : Masked.Req ρ W) (r : Option (moveReq h y).Rep) :
    backReply h (.request m y) r = r.map (backRep h y) := by cases y <;> cases r <;> rfl
theorem request_up (d m : ℕ) (y : Masked.Req ρ W) (s : State ρ W) :
    (fun r => (backReply h (.request m y) r.1, r.2)) <$> answer d (moveMove h (.request m y)) (mvState h s) =
    (fun r => (r.1, mvState h r.2)) <$> (answer d (.request m y) s).via (ren h) := by
  obtain ⟨seed, vk, params, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
  simp only [answer, moveMove, mvState, List.getElem?_map]
  rcases procs[m]? with _ | ⟨g, a⟩
  · cases y <;> rfl
  · have e := congrArg (fun p => Prog.via ((mvHeld h a).answer (T := signer ρ (counting W h))) p) (session_ask h a.toShare g y (kept m))
    simp only [Hop.via_map, Model.Moves.via_via] at e
    rw [funext (ask_answer h a)] at e
    have e' := congrArg (fun p => (fun r => (r.1, (⟨seed, vk, params.map (mvParams h),
      runs.map fun y => (y.1, y.2.map (mvInst h)), procs.map fun y => (mvGroup h y.1, mvHeld h y.2),
      update (fun m => mvStore h (kept m)) m r.2.1, r.2.2.map (g.gid, a.i, ·) ++ mvLog h log, more, homes, pairs, shown, gifts,
      takes⟩ : State ρ (counting W h)))) <$> p) e
    simp only [Functor.map_map] at e'
    simp only [Option.map_some, Hop.via_map, Model.Moves.via_via, Functor.map_map, back_request]
    refine e'.trans (congrArg (· <$> _) (funext fun r => ?_))
    simp only [mvLog, List.map_append, List.map_map, Prod.mk.injEq, State.mk.injEq, true_and, and_true]
    exact ⟨(comp_update (mvStore h) kept m r.2.1).symm, rfl⟩
theorem answer_up (d : ℕ) (y : Move ρ W) (s : State ρ W) :
    (fun r => (backReply h y r.1, r.2)) <$> answer d (moveMove h y) (mvState h s) =
    (fun r => (r.1, mvState h r.2)) <$> (answer d y s).via (ren h) := by
  cases y with
  | request m y => exact request_up h d m y s
  | requestRepair k r q =>
    refine step_mv h s none ?_
    obtain ⟨seed, vk, _ | p, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
    · rfl
    · simp only [up_bind, up_pure, up_test, up_need, fm_bind, fm_pure]
      show (test _ >>= fun _ => check (T := signer ρ (counting W h)) (mvParams h p) (moveRec h r) >>= _) = (test _ >>= fun _ => up h (check p r) >>= _)
      rw [check_up]; simp only [fm_left]; rfl
  | restore k r q l =>
    refine step_mv h s none ?_
    obtain ⟨seed, vk, _ | p, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
    · rfl
    · simp only [up_bind, up_pure, up_test, up_need, offered_up, tested_up, up_lift, fm_bind, fm_pure]
      show (test _ >>= fun _ => check (T := signer ρ (counting W h)) (mvParams h p) (moveRec h r) >>= _) = (test _ >>= fun _ => up h (check p r) >>= _)
      rw [check_up]; simp only [fm_left]
      iterate 5 refine bind_eq rfl fun _ => ?_
      refine bind_eq (congrArg OptionT.lift (Eq.symm ?_)) fun _ => rfl
      refine (up_bind h _ _).trans ?_
      simp only [rebox_up]; rfl
  | recoverDevice k r q b =>
    refine step_mv h s false ?_
    obtain ⟨seed, vk, _ | p, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
    · rfl
    · simp only [up_bind, up_pure, up_test, up_need, fm_bind, fm_pure]
      show (test _ >>= fun _ => reopen (T := signer ρ (counting W h)) (mvParams h p) (more k) q (moveRec h r) b >>= _) =
        (test _ >>= fun _ => up h (reopen p (more k) q r b) >>= _)
      rw [reopen_up]; simp only [fm_left]
      iterate 2 refine bind_eq rfl fun _ => ?_
      refine (congrArg (· >>= _) (load_up h r.publicValues q _)).trans ((fm_left ..).trans (bind_eq rfl fun a => ?_))
      simp only [mvState, List.map_append, List.map_cons, List.map_nil]
  | help m q ek =>
    obtain ⟨seed, vk, params, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
    simp only [answer, moveMove, mvState, List.getElem?_map]
    rcases procs[m]? with _ | ⟨g, a⟩
    · rfl
    rcases homes[m]? with _ | u
    · rfl
    simp only [Option.map_some, Model.Moves.via_ite, Hop.via_map, Hop.via_pure, pm_ite, pm_pure, Functor.map_map]
    refine if_congr Iff.rfl ?_ rfl
    exact congrArg (_ <$> ·) (give_up h _ g.gid q a ek).symm
  | name p =>
    obtain ⟨seed, vk, params, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
    simp only [answer, moveMove, mvState, Hop.via_pure, pm_pure, Option.map_eq_none_iff]
    refine congrArg (fun s => Prog.ret ((), s)) ?_
    split <;> rfl
  | start j =>
    obtain ⟨seed, vk, _ | p, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
    · rfl
    simp only [answer, moveMove, mvState, Option.map_some, start_up, run_up, Model.Moves.via_ite, Hop.via_map, Hop.via_pure, pm_ite, pm_pure,
      Functor.map_map]
    refine if_congr Iff.rfl (congrArg (· <$> _) (funext fun o => ?_)) rfl
    rcases o with _ | ⟨m, a⟩
    · simp [backReply]
    · simp [backReply, back_seen]
  | deliver m r =>
    obtain ⟨seed, vk, _ | p, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
    · rfl
    simp only [answer, moveMove, mvState, Option.map_some, List.getElem?_map]
    rcases runs[m]? with _ | ⟨j, _ | a⟩
    · rfl
    · rfl
    · simp only [Option.map_some, step_up, run_up, Hop.via_map, Functor.map_map, List.map_set]
      refine congrArg (· <$> _) (funext fun o => ?_)
      rcases o with _ | ⟨m, _⟩
      · rfl
      · exact congrArg (·, _) (back_seen h m)
  | recover j r =>
    obtain ⟨seed, vk, _ | p, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
    · rfl
    simp only [answer, moveMove, mvState, Option.map_some, recover_up, run_up, Model.Moves.via_ite, Hop.via_map, Hop.via_pure, pm_ite, pm_pure,
      Functor.map_map]
    refine if_congr Iff.rfl (congrArg (· <$> _) (funext fun o => ?_)) rfl
    cases o <;> simp [backReply]
  | ack j gid =>
    simp only [answer, moveMove, Model.Moves.via_ite, Hop.via_bind, Hop.via_map, Hop.via_pure, Model.Moves.via_sample, pm_ite, pm_bind, pm_pure]
    rfl
theorem under_log (l : Log ρ W) (gid : Dig) :
    under (G := setting ρ (counting W h)) (mvLog h l) gid = (under (G := setting ρ W) l gid).map fun y => (y.1, mvNote h y.2) := by
  simp only [under, mvLog, List.filter_map, List.map_map]; rfl
theorem note_inj : Injective (mvNote (W := W) h) := fun a b e => by
  cases a <;> cases b <;> simp_all [mvNote]
theorem mem_mv {l : List (Fin ρ.n × Note (setting ρ W))} {j} {y : Note (setting ρ W)} :
    (j, mvNote h y) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, y) ∈ l :=
  List.mem_map_of_injective (f := Prod.map id (mvNote h)) (a := (j, y)) (injective_id.prodMap (note_inj h))
theorem wins_mv (l : List (Fin ρ.n × Note (setting ρ W))) (msg y : Bytes) (t : Prop) (c : Win) :
    Wins (W := counting W h) (l.map fun y => (y.1, mvNote h y.2)) msg y t c = Wins l msg y t c := by
  have b {j : Fin ρ.n} {S : SignerSet (setting ρ (counting W h))} {c m} :
    (j, Note.bind S c m) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, Note.bind (G := setting ρ W) S c m) ∈ l := mem_mv (W := W) h (y := .bind S c m)
  have g {j : Fin ρ.n} {c m} :
    (j, Note.answer c m) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, Note.answer (G := setting ρ W) c m) ∈ l := mem_mv (W := W) h (y := .answer c m)
  cases c <;> simp only [Wins, Released, b, g]
theorem core_up (c : Win) (f : Forgery (setting ρ W)) (s : State ρ W) :
    core c (moveOut h f) (mvState h s) = (core c f s).via (ren h) := by
  obtain ⟨seed, vk, _ | p, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
  · rfl
  simp only [core, moveOut, mvState, Option.map_some, Option.elim_some, check_up, run_up, Hop.via_bind, bind_map_left]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none => rfl
  | some k =>
    simp only [Option.map_some, Option.elim_some, Hop.via_bind, Hop.via_pure, via_pointOf, under_log]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg pure ?_))
    exact congrArg (_ ∧ ·) (congrArg Exists (funext fun y => congrArg (_ ∧ ·) (wins_mv h _ _ _ _ c)))
theorem agrees (ρ : Row) (W : World ρ.n) (h : Fin ρ.n) : Agrees W h := ⟨opening_up h, answer_up h, core_up h⟩
end Rime.Estimates.Repair.Model.Shift
