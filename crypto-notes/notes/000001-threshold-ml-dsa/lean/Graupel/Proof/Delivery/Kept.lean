import Graupel.Proof.Delivery.KeptStep
import Graupel.Proof.TextBase
open Graupel.Control Graupel.Proof.Text
/-! # Graupel: the game with kept streams is the game without them -/
noncomputable section
namespace Graupel.Luck.Keeping
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Common (via_pure via_bind via_map via_call via_sample via_each via_ite via_via serve_map serve_call)
open Graupel.Proof.Text (serve_via serve_kept serve_along map_twice map_then then_map then_assoc)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α α' : Type}
set_option maxRecDepth 8000

/-- Under the primitives, a program and its form without kept streams are the same. -/
theorem Drops.run {f : α' → α} {p' : Code (keeping E) α'} {p : Code E α} (h : Drops f p' p) (k : Party → Key) :
    f <$> p'.via (primitives (ignoring F) k) = p.via (primitives F k) := by
  rw [← h, via_map, via_via]
  refine congrArg (fun r => f <$> p'.via r) (funext fun x => ?_)
  rcases x with z | x | ⟨j, x⟩ <;> exact (via_call ..).symm
theorem Drops.plain {p' : Code (keeping E) α} {p : Code E α} (h : Drops id p' p) (k : Party → Key) :
    p'.via (primitives (ignoring F) k) = p.via (primitives F k) := (id_map _).symm.trans (h.run F k)

/-! ## The log and the states -/
def event : Event (scheme (ignoring F) T N) → Event (scheme F T N)
  | .step i r x o n => .step i r x o n
  | .corrupt i => .corrupt i
def log (w : Log (scheme (ignoring F) T N)) : Log (scheme F T N) := ⟨w.pub, w.events.map (event F T N)⟩
def config (g : Config (scheme (ignoring F) T N)) : Config (scheme F T N) := ⟨log F T N g.log, fun i => state (g.state i), ()⟩
variable {F T N} (w : Log (scheme (ignoring F) T N))
theorem event_injective : Injective (event F T N) := by
  rintro (_ | _) (_ | _) h <;> cases h <;> rfl
theorem log_corrupt (i) : (log F T N w).Corrupt i ↔ w.Corrupt i :=
  List.mem_map_of_injective (a := Event.corrupt i) event_injective
theorem log_started (i r t) : (log F T N w).Started i r t ↔ w.Started i r t :=
  exists₂_congr fun o n => List.mem_map_of_injective (a := Event.step i r (.inl t) o n) event_injective
theorem log_blocks : blocks F T N (log F T N w) = blocks (ignoring F) T N w := by
  unfold blocks log
  rw [List.map_map]
  refine congrArg (fun f => (w.events.map f).sum) (funext fun e => ?_)
  rcases e with ⟨_, _, (_ | _ | _ | _ | (_ | _)) | _, _, _⟩ | _ <;> rfl
theorem log_attempts : attempts F T N (log F T N w) = attempts (ignoring F) T N w := by
  simp only [attempts, log_started]
theorem log_allows (i r x) : (model F T N).allows (log F T N w) i r x ↔ (model (ignoring F) T N).allows w i r x := by
  show blocks F T N (log F T N (w.add (.step i r x Output.refused []))) ≤ _ ∧
    (attempts F T N (log F T N (w.add (.step i r x Output.refused [])))).ncard ≤ _ ↔ _
  rw [log_blocks, log_attempts]; rfl

/-! ## Moves -/
variable (F T N)
/-- A move of the game with kept streams, made in the game without them. No party can be corrupted in the model. -/
def move : (x : Move (scheme (ignoring F) T N)) → Player F T N x.Reply
  | .oracle z => call (Move.oracle z)
  | .step i r x => call (Move.step (S := scheme F T N) i r x)
  | .corrupt _ => pure none
  | .ideal _ x => x.elim
/-- One step of the scheme, as a program on the oracles. -/
theorem step_served (bad i r x) (s : State E) : ((scheme F T N).step i r x () s).serve ((scheme F T N).link bad i) () =
    (·, ()) <$> (input s.secrets x).elim (pure ((.refused, []), s)) fun x =>
      (fun y => ((y.1, notes y.1), y.2)) <$> (step s r x).via (primitives F s.secrets.keys) := by
  refine (Proof.Text.serve_via ..).trans ((serve_kept (r := call) (fun z => ?_) _).trans (congrArg (_ <$> ·) (via_self _)))
  exact serve_call ..
theorem answered (x) (g : Config (scheme (ignoring F) T N)) : (move F T N x).serve (model F T N).answer (config F T N g) =
    (fun r => (r.1, config F T N r.2)) <$> (model (ignoring F) T N).answer x g := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact (serve_call ..).trans rfl
  · refine (serve_call ..).trans ?_
    have ok : (¬ (config F T N g).log.Corrupt i ∧ (model F T N).allows (config F T N g).log i r x ∧
        (x.isLeft → ∀ t, ¬ (config F T N g).log.Started i r t)) ↔ (¬ g.log.Corrupt i ∧ (model (ignoring F) T N).allows g.log i r x ∧
        (x.isLeft → ∀ t, ¬ g.log.Started i r t)) :=
      and_congr (not_congr (log_corrupt ..)) (and_congr (log_allows ..) (imp_congr_right fun _ =>
        forall_congr' fun _ => not_congr (log_started ..)))
    unfold Model.answer
    dsimp only
    by_cases a : ¬ g.log.Corrupt i ∧ (model (ignoring F) T N).allows g.log i r x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i r t)
    swap; · exact (if_neg (mt ok.1 a)).trans (Eq.symm ((congrArg (Functor.map _) (if_neg a)).trans rfl))
    refine (if_pos (ok.2 a)).trans (Eq.trans ?_ ((congrArg (Functor.map _) (if_pos a)).trans (then_map ..)).symm)
    refine congrArg (Prog.draw _) (funext fun u => ?_)
    show ((scheme F T N).step i r x () _).serve _ () >>= _ = _ <$> (((scheme (ignoring F) T N).step i r x () _).serve _ () >>= _)
    erw [step_served, step_served, then_map, map_then, map_then]
    have after [DecidableEq types.Id] (y : (Output × List (Note types)) × State (keeping E)) : config F T N
        ⟨g.log.add (.step i r x y.1.1 y.1.2), update g.state i y.2, ()⟩ =
        ⟨(config F T N g).log.add (.step i r x y.1.1 y.1.2), update (config F T N g).state i (state y.2), ()⟩ :=
      congrArg (fun f => (⟨_, f, ()⟩ : Config (scheme F T N))) (comp_update state g.state i y.2)
    show (input (g.state i : State (keeping E)).secrets x).elim _ _ >>= _ = (input (g.state i : State (keeping E)).secrets x).elim _ _ >>= _
    cases input (g.state i : State (keeping E)).secrets x with
    | none => exact congrArg (fun c => Prog.ret (some (Output.refused, []), c)) (@after (fun a b => propDecidable (a = b)) ((.refused, []), g.state i)).symm
    | some y =>
      dsimp only [Option.elim]
      erw [← (stepped (g.state i) r y).run F, map_twice, map_then, map_then]
      exact congrArg _ (funext fun v => congrArg (fun c => Prog.ret (some (v.1, notes v.1), c))
        (@after (fun a b => propDecidable (a = b)) ((v.1, notes v.1), v.2)).symm)
  · unfold Model.answer
    dsimp only
    rw [if_neg fun h => h.1]; rfl
  · exact x.elim
theorem served (p : Player (ignoring F) T N α) (g) : (p.via (move F T N)).serve (model F T N).answer (config F T N g) =
    (fun r => (r.1, config F T N r.2)) <$> p.serve (model (ignoring F) T N).answer g :=
  (Proof.Text.serve_via ..).trans (serve_along (config F T N) (answered F T N) p g)

/-! ## The coordinator -/
theorem asks_moved (p : Prog Oracle Oracle.Ans α) : (asks (ignoring F) T N p).via (move F T N) = asks F T N p :=
  (via_via ..).trans (congrArg (p.via ·) (funext fun _ => via_call ..))
theorem round_moved (n x l) : (Control.round (ignoring F) T N n x l).via (move F T N) = Control.round F T N n x l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [Control.round, via_bind, via_call, ih, via_pure, move]; rfl
theorem requested_moved (pk t I msg l) :
    (requested (ignoring F) T N pk t I msg l).via (move F T N) = requested F T N pk t I msg l := by
  simp only [requested, prepare, via_bind, via_map, via_pure, round_moved]
theorem unmasked (r j a) : Drops (E := E) id (unmask r j a) (unmask r j a) := by
  unfold unmask
  dsimp only
  cases (openersIn (r j)).2.1 a
  exacts [.pure rfl, (Drops.oracle _).onto fun _ => rfl]
theorem picked (A μ w) : Drops (E := E) id (pickOffset A μ w) (pickOffset A μ w) := by
  refine .next (.all fun _ => ?_) fun _ => .next (.all fun _ => ?_) fun _ => .pure rfl
  exacts [.shake _, (Drops.shake _).onto fun _ => rfl]
theorem first_moved (pk t I msg) : (firstRounds (ignoring F) T N pk t I msg).via (move F T N) = firstRounds F T N pk t I msg := by
  unfold firstRounds
  rw [via_bind, requested_moved]
  refine congrArg _ (funext fun ⟨⟨rid, x⟩, r⟩ => ?_)
  simp only [via_bind, asks_moved, round_moved, via_pure]
  rw [(Drops.all fun a => .all fun j => unmasked r j a).plain F, (Drops.digest pk msg).plain F]
  refine congrArg _ (funext fun o => congrArg _ (funext fun μ => congrArg (asks F T N · >>= _) (Drops.plain F ?_ _)))
  refine .all fun a => .ite Iff.rfl (.next (.openAll _ (fun _ _ => ?_) ..) fun z => ?_) (.pure rfl)
  · exact .oracle _
  · rcases z with _ | z
    exacts [.pure rfl, (picked ..).onto fun _ => rfl]
theorem last_moved (pk t r) : (lastRound (ignoring F) T N pk t r).via (move F T N) = lastRound F T N pk t r := by
  simp only [lastRound, via_bind, round_moved, asks_moved]

theorem delivery_eq (C t I msg) : delivery (ignoring F) T N C t I msg = delivery F T N C t I msg := by
  unfold delivery Model.adv
  refine congrArg _ ?_
  have deals : deal F T N = (fun d => (d.1, fun i => state (d.2 i))) <$> deal (ignoring F) T N := by
    simp only [deal, then_map]; rfl
  have game {E : Evaluator} (F : Primitives E) (A : Table → Player F T N (ByAttempt Sig)) :
      (model F T N).game C (delivered F T N msg) (fun y => A y.1) = deal F T N >>= fun d =>
        (A d.1).serve (model F T N).answer ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩ >>= fun r => delivered F T N msg r.1 r.2 :=
    (then_assoc ..).trans (map_then ..)
  refine (game (ignoring F) fun T' => firstRounds _ T N T'.pk t I msg >>= lastRound _ T N T'.pk t).trans
    (Eq.trans ?_ (game F fun T' => firstRounds _ T N T'.pk t I msg >>= lastRound _ T N T'.pk t).symm)
  rw [deals, map_then]
  refine congrArg _ (funext fun d => ?_)
  have moved : firstRounds F T N d.1.pk t I msg >>= lastRound F T N d.1.pk t =
      (firstRounds (ignoring F) T N d.1.pk t I msg >>= lastRound (ignoring F) T N d.1.pk t).via (move F T N) := by
    simp only [via_bind, first_moved, last_moved]
  dsimp only
  rw [moved]
  have start : (⟨⟨d.1, C.toList.map .corrupt⟩, fun i => state (d.2 i), ()⟩ : Config (scheme F T N)) =
      config F T N ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩ := by
    simp only [config, log, List.map_map]; rfl
  erw [start, served, map_then]
  rfl
theorem unchanged : Unchanged := fun E F =>
  ⟨fun _ _ => Iff.rfl, fun ε => by
    unfold Evaluator.Correct
    rw [show {κ | ¬ (keeping E).Right κ} = {κ | ¬ E.Right κ} from
      Set.ext fun κ => not_congr ⟨fun h => ⟨h.nonce, h.test, h.product⟩, fun h => ⟨h.nonce, h.test, h.product⟩⟩],
  fun _ _ _ => ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩, delivery_eq F⟩
theorem named : Named := fun _ _ _ h => (congrArg Prod.snd h).symm
theorem keptStreams : KeptStreams := ⟨unchanged, named⟩
end Graupel.Luck.Keeping
