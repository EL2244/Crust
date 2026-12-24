import Rime.OpenForm.Proof.MoveKey
/-! # The move to the party h: sessions and the game's steps -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common Common.Hop
open Rime.Open (setting signer Req Token Content Link)
open Model (Face Counts both)
open Rime.Model.Moves (fm_bind fm_pure fm_ite fm_left bind_eq pm_bind pm_pure pm_ite update_map)
variable {ℓ : Line} {W : World ℓ.n} {α β : Type} (h : Fin ℓ.n)

def ask : (x : Ask (setting ℓ W) (Open.Point ℓ W)) → Open.Z ℓ (counting W h) (x.Reply Open.Point.Ans)
  | .h x => .ask (.h (mvTag h x)) fun a => .ret (backTag h x a)
  | .f y => .ask (.f y) .ret | .own u => .ask (.own u) .ret | .pair j u => .ask (.pair j u) .ret
theorem ask_answer (a : Held (setting ℓ W)) (x : Ask (setting ℓ W) (Open.Point ℓ W)) :
    (ask h x).via ((mvHeld h a).answer (T := signer ℓ (counting W h))) = (a.answer (T := signer ℓ W) x).via (ren h) := by
  cases x <;> rfl
theorem pm_elim {Q γ δ : Type} {R : Q → Type} (f : γ → δ) (o : Option α) (x : γ) (k : α → γ) :
    f <$> (pure (o.elim x k) : Prog Q R γ) = pure (o.elim (f x) fun a => f (k a)) := by cases o <;> rfl
theorem bind_same {Q γ δ : Type} {R : Q → Type} {p p' : Prog Q R γ} {f f' : γ → Prog Q R δ} (e : p = p') (e' : ∀ a, f a = f' a) :
    p >>= f = p' >>= f' := by rw [e, funext e']
section
variable (g : Group (setting ℓ W)) (a : Share (setting ℓ W))
theorem seeds_ask (f) : (Open.seeds g a f).via (ask h) = Open.seeds (mvGroup h g) (mvShare h a) f := rfl
theorem opened_ask (s) : (Open.opened g a s).via (ask h) = Open.opened (mvGroup h g) (mvShare h a) s := by
  simp only [Open.opened, Model.Moves.via_each]; rfl
theorem offer_ask : (Open.offer g a).via (ask h) = Open.offer (mvGroup h g) (mvShare h a) := by
  simp only [Open.offer, Hop.via_bind, Hop.via_pure, Model.Moves.via_sample, seeds_ask, opened_ask]; rfl
theorem values_ask (k : Token ℓ W) : (Open.values g a k).via (ask h) = Open.values (mvGroup h g) (mvShare h a) (mvToken h k) := by
  simp only [Open.values, Hop.via_bind, Hop.via_pure, Model.Moves.via_each, seeds_ask, opened_ask]; rfl
theorem picks_ask (c : Content ℓ) (pad) :
    (Open.picks g (Open.fips (W := W)) c pad).via (ask h) = Open.picks (mvGroup h g) (Open.fips (W := counting W h)) c pad := by
  simp only [Open.picks, Model.Moves.via_each, Model.Moves.via_steer]; rfl
attribute [local irreducible] floorRule short sumTest gaussianSample in
theorem outcome_mv (S : SignerSet (setting ℓ W)) (v k c U R) :
    Open.outcome (mvGroup h g) (mvShare h a) S v k c U R = Open.outcome g a S v k c U R := (rfl)
omit g a in
theorem floor_ask (c i k) : (Open.H (W := W) (.floor c i k)).via (ask h) = Open.H (W := counting W h) (.floor c i k) := (rfl)
omit g a in
theorem cm_ask (c i) (S : SignerSet (setting ℓ W)) (k) :
    (Open.H (W := W) (.cm c i S k)).via (ask h) = Open.H (W := counting W h) (.cm c i S k) := (rfl)
omit g a in
theorem own_ask (u) : (Open.own (W := W) u).via (ask h) = Open.own (W := counting W h) u := (rfl)
def backRep : (y : Req ℓ W) → Option (moveReq h y).Rep → Option y.Rep
  | .offer, r | .commit .., r | .reveal .., r | .sign .., r => r
attribute [local irreducible] Open.outcome sumTest Open.points Open.values Open.picks in
theorem step_ask (room) (y : Req ℓ W) (l : Link ℓ W) :
    (fun r => (backRep h y r.1, r.2)) <$> Open.step (mvGroup h g) (mvShare h a) room (moveReq h y) (mvLink h l) =
    (fun r => (r.1, mvLink h r.2.1, r.2.2.map (mvNote h))) <$> (Open.step g a room y l).via (ask h) := by
  obtain ⟨o, x⟩ := l
  cases y with
  | offer =>
    simp only [Open.step, moveReq, mvLink, Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, offer_ask, pm_bind, pm_pure, pm_ite]
    rfl
  | commit u salt S =>
    rcases o with _ | ⟨f, u'⟩
    · rfl
    · simp only [Open.step, moveReq, mvLink, Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, values_ask, offer_ask, pm_bind, pm_pure, pm_ite]
      rfl
  | reveal u pick cms padded ctx M =>
    rcases x with _ | ⟨k, _ | c⟩
    · rfl
    · simp only [Open.step, moveReq, mvLink, Option.map_some, Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, Model.Moves.via_digest, values_ask, pm_bind,
        pm_ite, pm_elim]
      rfl
    · rfl
  | sign u sd sig =>
    rcases x with _ | ⟨k, _ | c⟩
    · rfl
    · rfl
    · simp only [Open.step, moveReq, mvLink, Option.map_some, Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, Model.Moves.via_each, Model.Moves.via_elim, picks_ask, values_ask,
        pm_bind, pm_pure, pm_ite, mvToken, ← outcome_mv h g a, backRep, floor_ask, cm_ask, own_ask]
      refine if_congr .rfl (bind_same rfl fun _ => if_congr .rfl (bind_same rfl fun _ => bind_same rfl fun _ => bind_same rfl fun _ =>
        bind_same rfl fun _ => congrArg pure (Prod.ext (if_congr .rfl rfl rfl) rfl)) rfl) rfl
omit g a in
theorem take_mv (y : Req ℓ W) (s : Store ℓ W) :
    (mvStore h s).take (moveReq h y) = ((s.take y).1, mvLink h (s.take y).2.1, mvStore h (s.take y).2.2) := by
  cases y <;> simp only [Store.take, moveReq, mvStore, mvLink, update_map, Option.map_map, Option.map_none] <;> rfl
omit g a in
theorem put_mv (s : Store ℓ W) (u) (l : Link ℓ W) : (mvStore h s).put u (mvLink h l) = mvStore h (s.put u l) := by
  obtain ⟨o, _ | ⟨k, _ | c⟩⟩ := l <;> simp only [Store.put, mvStore, mvLink, update_map, Option.map_some, Option.map_none]
theorem session_ask (y : Req ℓ W) (s : Store ℓ W) :
    (fun r => (backRep h y r.1, r.2)) <$> session (mvGroup h g) (mvShare h a) (moveReq h y) (mvStore h s) =
    (fun r => (r.1, mvStore h r.2.1, r.2.2.map (mvNote h))) <$> (session g a y s).via (ask h) := by
  have e := congrArg (fun p => (fun r => (r.1, (mvStore h (s.take y).2.2).put (s.take y).1 r.2.1, r.2.2)) <$> p)
    (step_ask h g a ⟨true, true, fun _ => true⟩ y (s.take y).2.1)
  simp only [Functor.map_map, put_mv] at e
  simp only [session, take_mv, Hop.via_map, Functor.map_map]
  exact e
end
theorem drop_mv (s : Store ℓ W) (u n) : (mvStore h s).drop u n = mvStore h (s.drop u n) := by
  rcases n with _ | _ | n <;> simp only [Store.drop, mvStore, update_map, Option.map_none]

theorem run_up (f : α → β) (p : Y (signer ℓ W) α) : (f <$> up h p).run = Option.map f <$> p.run.via (ren h) :=
  congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
theorem opening_up : setup (W := counting W h) = (fun r => (r.1, mvState h r.2)) <$> (setup (W := W)).via (ren h) := by
  simp only [setup, Hop.via_bind, Hop.via_pure, Model.Moves.via_each, Model.Moves.via_ite, Model.Moves.via_sample, pm_bind, pm_pure]
  rfl
theorem back_request (m : ℕ) (y : Req ℓ W) (r : Option (moveReq h y).Rep) :
    backReply h (.request m y) r = backRep h y r := by cases y <;> rfl
theorem answer_up (x : Bool) (y : Move ℓ W) (s : State ℓ W) :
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
      simp only [answer, moveMove, mvState, Option.map_some, start_up, run_up, Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, pm_ite, pm_bind,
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
      simp only [answer, moveMove, mvState, Option.map_some, recover_up, run_up, Model.Moves.via_ite, Hop.via_bind, Hop.via_pure, pm_ite, pm_bind,
        pm_pure, bind_map_left, List.map_append, Option.toList_map, Option.isSome_map]
      rfl
  | ack j gid =>
    simp only [answer, moveMove, Model.Moves.via_ite, Hop.via_bind, Hop.via_map, Hop.via_pure, Model.Moves.via_sample, pm_ite, pm_bind, pm_pure]
    rfl
  | drop m n u =>
    simp only [answer, moveMove, mvState, Hop.via_pure, pm_pure, drop_mv]
    exact congrArg (fun k => Prog.ret ((), (⟨_, _, _, _, _, k, _⟩ : State ℓ (counting W h)))) (comp_update (mvStore h) kept m _).symm
  | request m y =>
    simp only [answer, moveMove, mvState, List.getElem?_map]
    rcases procs[m]? with _ | ⟨g, a⟩
    · cases y <;> rfl
    · have e := congrArg (fun p => Prog.via ((mvHeld h a).answer (T := signer ℓ (counting W h))) p) (session_ask h g a.toShare y (kept m))
      simp only [Hop.via_map, Model.Moves.via_via] at e
      rw [funext (ask_answer h a)] at e
      have e' := congrArg (fun p => (fun r => (r.1, (⟨seed, vk, params.map (mvParams h),
        runs.map fun y => (y.1, y.2.map (mvInst h)), procs.map fun y => (mvGroup h y.1, mvHeld h y.2),
        update (fun m => mvStore h (kept m)) m r.2.1, r.2.2.map (g.gid, a.i, ·) ++ mvLog h log⟩ : State ℓ (counting W h)))) <$> p) e
      simp only [Functor.map_map] at e'
      simp only [Option.map_some, Hop.via_map, Model.Moves.via_via, Functor.map_map, back_request]
      refine e'.trans (congrArg (· <$> _) (funext fun r => ?_))
      simp only [mvLog, List.map_append, List.map_map, Prod.mk.injEq, State.mk.injEq, true_and]
      exact ⟨(comp_update (mvStore h) kept m r.2.1).symm, rfl⟩
theorem under_log (l : Log ℓ W) (gid : Dig) :
    under (G := setting ℓ (counting W h)) (mvLog h l) gid = (under (G := setting ℓ W) l gid).map fun y => (y.1, mvNote h y.2) := by
  simp only [under, mvLog, List.filter_map, List.map_map]; rfl
theorem note_inj : Injective (mvNote (W := W) h) := fun a b e => by
  cases a <;> cases b <;> simp_all [mvNote]
theorem mem_mv {l : List (Fin ℓ.n × Note (setting ℓ W))} {j} {y : Note (setting ℓ W)} :
    (j, mvNote h y) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, y) ∈ l :=
  List.mem_map_of_injective (f := Prod.map id (mvNote h)) (a := (j, y)) (injective_id.prodMap (note_inj h))
theorem core_up (c : Win) (f : Forgery (setting ℓ W)) (s : State ℓ W) :
    core c (mvOut h f) (mvState h s) = (core c f s).via (ren h) := by
  have b {l : List (Party (setting ℓ W) × Note (setting ℓ W))} {j : Party (setting ℓ (counting W h))} {S : SignerSet (setting ℓ (counting W h))} {c m} :
    (j, Note.bind S c m) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, Note.bind (G := setting ℓ W) S c m) ∈ l := mem_mv (W := W) h (y := .bind S c m)
  have g {l : List (Party (setting ℓ W) × Note (setting ℓ W))} {j : Party (setting ℓ (counting W h))} {c m} :
    (j, Note.answer c m) ∈ l.map (fun y => (y.1, mvNote h y.2)) ↔ (j, Note.answer (G := setting ℓ W) c m) ∈ l := mem_mv (W := W) h (y := .answer c m)
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  cases params with
  | none => rfl
  | some p =>
    simp only [core, mvOut, mvState, Option.map_some, Option.elim_some, check_up, run_up, Hop.via_bind, bind_map_left]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.elim_some, verdict, Hop.via_bind, Hop.via_pure, Model.Moves.via_pointOf]
      refine congrArg _ (funext fun a => congrArg _ (funext fun a' => congrArg pure (decide_eq_decide.2 ?_)))
      cases c <;> simp only [under_log, Open.Given, b, g] <;> rfl
end Rime.Tie.OpenTie.Outer.Moves
