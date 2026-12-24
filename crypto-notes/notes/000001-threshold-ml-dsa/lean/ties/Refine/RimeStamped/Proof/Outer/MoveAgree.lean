import Refine.RimeStamped.Proof.Outer.MoveKey
/-! # The move to the party h: sessions and the game's steps -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common Common.Hop
open Stamped (Token Batch Link Req Answered Given)
open MaskedForm.Model.Moves (fm_bind fm_pure fm_ite fm_left bind_eq pm_bind pm_pure pm_ite update_map)
variable {ρ : Row} {W : World ρ.n} {α β : Type} (h : Fin ρ.n)

def backValue : (x : Stamped.Point ρ W) → (mvTag h x).Ans → x.Ans
  | .handle _, a | .token .., a | .nonce .., a | .commit .., a | .stamp .., a | .session .., a | .digits .., a | .offset .., a
  | .challenges .., a | .coin .., a | .mask .., a => a
def ask : (x : Ask (setting ρ W) (Stamped.Point ρ W)) → Stamped.Z ρ (counting W h) (x.Reply Stamped.Point.Ans)
  | .h x => .ask (.h (mvTag h x)) fun a => .ret (backValue h x a)
  | .f y => .ask (.f y) .ret | .own u => .ask (.own u) .ret | .pair j u => .ask (.pair j u) .ret
theorem ask_answer (a : Held (setting ρ W)) (x : Ask (setting ρ W) (Stamped.Point ρ W)) :
    ((ask h x).via (Streamed.flows ρ (counting W h)).route).via ((mvHeld h a).answer (T := signer ρ (counting W h))) =
      (((Streamed.flows ρ W).route x).via (a.answer (T := signer ρ W))).via (ren h) := by
  rcases x with x | _ | _ | _
  · cases x <;> rfl
  all_goals rfl
theorem bind_same {Q γ δ : Type} {R : Q → Type} {p p' : Prog Q R γ} {f f' : γ → Prog Q R δ} (e : p = p') (e' : ∀ a, f a = f' a) :
    p >>= f = p' >>= f' := by rw [e, funext e']
section
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
omit g a in
theorem offer_ask : (Stamped.offer (W := W)).via (ask h) = Stamped.offer := rfl
omit g in
theorem masks_ask (S : SignerSet (setting ρ W)) (l : Dig) : (Stamped.masks a S l).via (ask h) = Stamped.masks (mvShare h a) S l := by
  simp only [Stamped.masks, Hop.via_bind, Hop.via_pure, MaskedForm.Model.Moves.via_each, MaskedForm.Model.Moves.via_ite]; rfl
omit g in
attribute [local irreducible] accept in
theorem share_ask (b X k u c) : (Stamped.share a b X k u c).via (ask h) = Stamped.share (mvShare h a) (mvToken h b) X k u c := by
  simp only [Stamped.share, Hop.via_bind, Hop.via_pure, MaskedForm.Model.Moves.via_ite, masks_ask]; rfl
attribute [local irreducible] Stamped.share Stamped.pointAt challenge in
theorem answers_ask (b total D mu ct u) : (Stamped.answers g a b total D mu ct u).via (ask h) =
    Stamped.answers (mvGroup h g) (mvShare h a) (mvToken h b) total D mu ct u := by
  simp only [Stamped.answers, Stamped.pick, Hop.via_bind, Hop.via_map, Hop.via_pure, MaskedForm.Model.Moves.via_each,
    MaskedForm.Model.Moves.via_elim, share_ask]
  rfl
def backRep : (y : Req ρ W) → Option (moveReq h y).Rep → Option y.Rep
  | .offer, r | .commit .., r | .bind .., r | .sign .., r => r
attribute [local irreducible] Stamped.answers narrow low Body.of shown Row.draw in
theorem step_ask (room) (y : Req ρ W) (l : Link ρ W) :
    (fun r => (backRep h y r.1, r.2)) <$> Stamped.step (mvGroup h g) (mvShare h a) room (moveReq h y) (mvLink h l) =
    (fun r => (r.1, mvLink h r.2.1, r.2.2.map (mvNote h))) <$> (Stamped.step g a room y l).via (ask h) := by
  obtain ⟨o, x⟩ := l
  cases y with
  | offer =>
    simp only [Stamped.step, moveReq, mvLink, MaskedForm.Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, offer_ask, pm_bind, pm_pure, pm_ite]
    rfl
  | commit u salt S =>
    simp only [Stamped.step, moveReq, mvLink, MaskedForm.Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, MaskedForm.Model.Moves.via_each,
      pm_bind, pm_pure, pm_ite]
    refine if_congr .rfl (bind_same rfl fun _ => bind_same rfl fun v => ?_) rfl
    cases Body.of v <;> rfl
  | bind u cms total =>
    rcases x with _ | ⟨k, _ | c⟩
    · rfl
    · simp only [Stamped.step, moveReq, mvLink, Option.map_some, Hop.via_pure, pm_pure, mvToken]
      refine congrArg pure ?_
      split_ifs <;> first | rfl | contradiction
    · rfl
  | sign u sd ctr ctx M =>
    rcases x with _ | ⟨k, _ | c⟩
    · rfl
    · rfl
    · simp only [Stamped.step, Stamped.muOf, moveReq, mvLink, Option.map_some, MaskedForm.Model.Moves.via_ite, Hop.via_bind, Hop.via_pure,
        MaskedForm.Model.Moves.via_each, answers_ask, pm_bind, pm_pure, pm_ite]
      rfl
omit g a in
theorem take_mv (y : Req ρ W) (s : Store ρ W) :
    (mvStore h s).take (moveReq h y) = ((s.take y).1, mvLink h (s.take y).2.1, mvStore h (s.take y).2.2) := by
  cases y <;> simp only [Store.take, moveReq, mvStore, mvLink, update_map, Option.map_map, Option.map_none] <;> rfl
omit g a in
theorem put_mv (s : Store ρ W) (u) (l : Link ρ W) : (mvStore h s).put u (mvLink h l) = mvStore h (s.put u l) := by
  obtain ⟨o, _ | ⟨k, _ | c⟩⟩ := l <;> simp only [Store.put, mvStore, mvLink, update_map, Option.map_some, Option.map_none]
end
/-- A request to a process, in the two worlds. -/
theorem session_ask (g : Group (setting ρ W)) (a : Held (setting ρ W)) (y : Req ρ W) (s : Store ρ W) :
    (fun r => (backRep h y r.1, r.2)) <$> (session (mvGroup h g) (mvHeld h a).toShare (moveReq h y) (mvStore h s)).via
      ((mvHeld h a).answer (T := signer ρ (counting W h))) =
    (fun r => (r.1, mvStore h r.2.1, r.2.2.map (mvNote h))) <$> ((session g a.toShare y s).via (a.answer (T := signer ρ W))).via (ren h) := by
  have e := congrArg (fun p => (fun r => (r.1, (mvStore h (s.take y).2.2).put (s.take y).1 r.2.1, r.2.2)) <$>
      (Prog.via (Streamed.flows ρ (counting W h)).route p).via ((mvHeld h a).answer (T := signer ρ (counting W h))))
    (step_ask h g a.toShare ⟨true, true, fun _ => true⟩ y (s.take y).2.1)
  simp only [Hop.via_map, Functor.map_map, put_mv] at e
  rw [MaskedForm.Model.Moves.via_via, MaskedForm.Model.Moves.via_via _ _ (Mldsa87.Held.answer _)] at e
  have one {W : World ρ.n} (g : Group (setting ρ W)) (a : Held (setting ρ W)) (y s) : (session g a.toShare y s).via (a.answer (T := signer ρ W)) =
      (fun r => (r.1, (s.take y).2.2.put (s.take y).1 r.2.1, r.2.2)) <$> (Stamped.step g a.toShare ⟨true, true, fun _ => true⟩ y (s.take y).2.1).via
        fun z => ((Streamed.flows ρ W).route z).via (a.answer (T := signer ρ W)) :=
    (Hop.via_map ..).trans (congrArg _ (MaskedForm.Model.Moves.via_via ..))
  rw [MaskedForm.Model.Moves.via_via (ask h)] at e
  rw [one, one, take_mv, Hop.via_map, MaskedForm.Model.Moves.via_via, Functor.map_map, Functor.map_map]
  refine e.trans (congrArg (fun r => _ <$> Prog.via r _) (funext fun z => ?_))
  exact (MaskedForm.Model.Moves.via_via ..).symm.trans (ask_answer h a z)
theorem drop_mv (s : Store ρ W) (u n) : (mvStore h s).drop u n = mvStore h (s.drop u n) := by
  rcases n with _ | _ | n <;> simp only [Store.drop, mvStore, update_map, Option.map_none]

theorem run_up (f : α → β) (p : Y (signer ρ W) α) : (f <$> up h p).run = Option.map f <$> p.run.via (ren h) :=
  congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
theorem opening_up : setup (W := counting W h) = (fun r => (r.1, mvState h r.2)) <$> (setup (W := W)).via (ren h) := by
  simp only [setup, Hop.via_bind, Hop.via_pure, MaskedForm.Model.Moves.via_each, MaskedForm.Model.Moves.via_ite, MaskedForm.Model.Moves.via_sample, pm_bind, pm_pure]
  rfl
theorem back_request (m : ℕ) (y : Req ρ W) (r : Option (moveReq h y).Rep) :
    backReply h (.request m y) r = backRep h y r := by cases y <;> rfl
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
      simp only [answer, moveMove, mvState, Option.map_some, round1_up, run_up, MaskedForm.Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, pm_ite, pm_bind,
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
      simp only [answer, moveMove, mvState, Option.map_some, recover_up, run_up, MaskedForm.Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, pm_ite, pm_bind,
        pm_pure, bind_map_left, List.map_append, Option.toList_map, Option.isSome_map]
      rfl
  | ack j gid =>
    simp only [answer, moveMove, MaskedForm.Model.Moves.via_ite, Hop.via_bind, Hop.via_map, Hop.via_pure, MaskedForm.Model.Moves.via_sample, pm_ite, pm_bind, pm_pure]
    rfl
  | drop m n u =>
    simp only [answer, moveMove, mvState, Hop.via_pure, pm_pure, drop_mv]
    exact congrArg (fun k => Prog.ret ((), (⟨_, _, _, _, _, k, _⟩ : State ρ (counting W h)))) (comp_update (mvStore h) kept m _).symm
  | request m y =>
    simp only [answer, moveMove, mvState, List.getElem?_map]
    rcases procs[m]? with _ | ⟨g, a⟩
    · cases y <;> rfl
    · have e' := congrArg (fun p => (fun r => (r.1, (⟨seed, vk, params.map (mvParams h),
        runs.map fun y => (y.1, y.2.map (mvInst h)), procs.map fun y => (mvGroup h y.1, mvHeld h y.2),
        update (fun m => mvStore h (kept m)) m r.2.1, r.2.2.map (g.gid, a.i, ·) ++ mvLog h log⟩ : State ρ (counting W h)))) <$> p)
        (session_ask h g a y (kept m))
      simp only [Functor.map_map] at e'
      simp only [Option.map_some, Hop.via_map, Functor.map_map, back_request]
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
      simp only [Option.map_some, Option.elim_some, Hop.via_bind, Hop.via_pure, MaskedForm.Model.Moves.via_pointOf, under_log, Given, Answered, b, g]
      rfl
end Rime.Mldsa87.StampedTie.Model.Moves
