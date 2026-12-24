import LargeTables.Proof.Many.EngineHost

/-! # Many runs below the simulator are many runs beside the functionality -/
noncomputable section
namespace LargeTables.Run.Several
open Common Common.KeyOnly Common.Prog Finset Function Classical LargeTables.Setting Frame Bridging
open MoulinCores.Run.Swap (lift aside_serve serve_quiet)
open MoulinTables (Shares)
open MoulinTables.Run.Local (via_congr)
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair)

def askAll (c : Moves F k F.setting.Adv) : F.Players k F.setting.Adv ℕ (Adv.Ans _) (c.Ans ℕ (Adv.Ans _)) := call c
def relayAll : (c : Moves F k F.Mail) → F.setting.Sim →
    F.Players k F.setting.Adv ℕ (Adv.Ans _) (c.Ans F.setting.Sent (fun z : F.Mail => Call.Ans _ z.call) × F.setting.Sim)
  | .inl z, s => (·, s) <$> askAll (.inl z)
  | .inr (r, .start j x), s => (front C C' X.profile (.start j (.inl x) 0) s).via fun
    | .inl (.start ..) => askAll (.inr (r, .start j x)) | .inl (.store ..) => pure () | .inl (.draw _) | .inl (.result ..) => pure none
    | .inr c => askAll (.inr (r, .engine c))
  | .inr (r, .engine z), s => (front C C' X.profile z.call s).via fun
    | .inl (.store ..) => pure () | .inl (.start ..) | .inl (.draw _) | .inl (.result ..) => pure none | .inr c => askAll (.inr (r, .engine c))
  | .inr (r, .key), s => (·, s) <$> askAll (.inr (r, .key)) | .inr (r, .share y a), s => (·, s) <$> askAll (.inr (r, .share y a))
  | .inr (r, .draw j), s => (·, s) <$> askAll (.inr (r, .draw j)) | .inr (r, .collect j n), s => (·, s) <$> askAll (.inr (r, .collect j n))
  | .inr (r, .take j a y), s => (·, s) <$> askAll (.inr (r, .take j a y)) | .inr (r, .weights g), s => (·, s) <$> askAll (.inr (r, .weights g))
  | .inr (r, .matrix), s => (·, s) <$> askAll (.inr (r, .matrix)) | .inr (r, .move x), s => (·, s) <$> askAll (.inr (r, .move x))
theorem allToRuns_eq (P : F.Forgers k) : allToRuns C C' X P =
    sample (unif F.setting.Table) >>= fun t => Prod.fst <$> P.serve (relayAll C C' X) { parties := { hid := t } } := by
  unfold allToRuns
  dsimp only
  congr; funext t; congr; funext c s
  rcases c with _ | ⟨r, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩
  case inr.start | inr.engine => simp only [relayAll]; congr; funext c; rcases c with (_ | _ | _ | _) | _ <;> rfl
  all_goals rfl
/-- The calls of the adversary's side alone. -/
def advOnly : (c : F.setting.Both) → Prog F.setting.Both (Both.Ans _) (Both.Ans _ c)
  | .inl (.store ..) => pure () | .inl (.start ..) | .inl (.draw _) | .inl (.result ..) => pure none | .inr c => call (R := Both.Ans _) (.inr c)
theorem after_calls (j x b s) : (after C C' X.profile j x b s).Calls Sum.isLeft 0 := by
  unfold after; split
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · trivial
theorem engineAll (M : Fin k → Mat) (r) (z : F.Mail) (h : F.Homes k) (s : F.setting.Sim) :
    (quietAll C C' N ν F.mailPorts M (.inr (r, .engine z)) h).serve (lift (lift (below C C' X))) s =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (relayAll C C' X (.inr (r, .engine z)) s).serve (quietAll C C' N ν (cleanPorts F X) M) h := by
  have c : (front C C' X.profile z.call s).Calls Sum.isLeft 0 := by
    cases z
    exacts [(Calls.call_zero rfl _).map, (Calls.call_zero rfl _).map, reply_calls ..]
  have e : below C C' X z.call s = (front C C' X.profile z.call s).via advOnly := via_congr c (by rintro (_ | _) e; exacts [absurd e nofun, rfl])
  rw [quietAll, serve_map, serve_tag, serve_port, relayAll, serve_quiet (g' := fun c => Frame.tag r (port (advOnly c)))
    (by rintro ((_ | _ | _ | _) | _) h <;> first | rfl | exact serve_call ..), Functor.map_map]
  refine congrArg _ ((congrArg (fun x => Frame.tag r (port x)) ((serve_call ..).trans e)).trans ?_)
  simp only [Frame.tag, port, via_via]
theorem startAll (M : Fin k → Mat) (r j x) (h : F.Homes k) (s : F.setting.Sim) :
    (quietAll C C' N ν F.mailPorts M (.inr (r, .start j x)) h).serve (lift (lift (below C C' X))) s =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (relayAll C C' X (.inr (r, .start j x)) s).serve (quietAll C C' N ν (cleanPorts F X) M) h := by
  let aft (b : Option (F.Dg × ℕ)) : F.Code F.setting.Both (Both.Ans _) _ := port ((after C C' X.profile j (.inl x) b s).via advOnly)
  have one (g : F.Home) : (Bridging.relay C C' X (.inr (.start j x)) s).serve (hosting C C' N (cleanPorts F X) false ν (keyAt (M r))) g =
      hosting C C' N (cleanPorts F X) false ν (keyAt (M r)) (.inr (.start j x)) g >>= fun o => (·, o.2) <$> aft o.1 := by
    rw [Bridging.relay, front_start, via_bind, via_call, serve_seq]
    refine congrArg₂ (· >>= ·) (serve_call ..) (funext fun o => ?_)
    rw [via_congr (after_calls C C' X ..) (g' := fun c => match c with
      | .inl (.store ..) => pure () | .inl (.start ..) | .inl (.draw _) | .inl (.result ..) => pure none | .inr c => ask (.inr (.engine c)))
      (by rintro (_ | _) e; exacts [absurd e nofun, rfl]),
      serve_quiet (g' := fun c => port (advOnly c)) (by rintro ((_ | _ | _ | _) | _) h <;> first | rfl | exact serve_call ..)]
    simp only [aft, port, via_via]
  have all : (relayAll C C' X (.inr (r, .start j x)) s).serve (quietAll C C' N ν (cleanPorts F X) M) h =
      quietAll C C' N ν (cleanPorts F X) M (.inr (r, .start j x)) h >>= fun o => (·, o.2) <$> Frame.tag r (aft o.1) := by
    rw [relayAll, front_start, via_bind, via_call, serve_seq]
    refine congrArg₂ (· >>= ·) (serve_call ..) (funext fun o => ?_)
    rw [via_congr (after_calls C C' X ..) (g' := fun c => match c with
      | .inl (.store ..) => pure () | .inl (.start ..) | .inl (.draw _) | .inl (.result ..) => pure none | .inr c => askAll (.inr (r, .engine c)))
      (by rintro (_ | _) e; exacts [absurd e nofun, rfl]),
      serve_quiet (g' := fun c => Frame.tag r (port (advOnly c))) (by rintro ((_ | _ | _ | _) | _) h <;> first | rfl | exact serve_call ..)]
    simp only [aft, Frame.tag, port, via_via]
  rw [all]
  simp only [quietAll, hostAll, Homes.move, serve_ite]
  split
  · rw [serve_map, serve_map, within_eq, serve_tag, turn_start C C' N X ν false, one]
    simp only [within_eq, tag_map, tag_bind, Functor.map_map, _root_.map_bind, bind_map_left]
    cases hX : X.profile (.inl x) with
    | some y =>
      refine congrArg _ (funext fun o => ?_)
      obtain ⟨_ | ⟨rid, n⟩, g⟩ := o
      · rfl
      · simp only [aft, after, hX]; rfl
    | none =>
      have e (g : F.Home) : hosting C C' N (cleanPorts F X) false ν (keyAt (M r)) (.inr (.start j x)) g =
          (fun o => (none, o.2)) <$> hosting C C' N (cleanPorts F X) false ν (keyAt (M r)) (.inr (.start j x)) g := by
        simp only [hosting, turn, cleanPorts, clean, hX, if_true]
        simp only [Bool.false_eq_true, if_false, Option.isSome_none, false_and]
        split
        · by_cases f : x.1 = .first
          · rw [if_pos f]; rfl
          · rw [if_neg f]; rfl
        · rfl
      rw [e, tag_map, bind_map_left, bind_map_left]
      rfl
  · rfl

theorem playAll_below (P : F.Forgers k) (s : F.setting.Sim) : Prod.fst <$> (closed (playAll C C' N F.mailPorts ν P)).serve (below C C' X) s =
    closed (playAll C C' N (cleanPorts F X) ν (Prod.fst <$> P.serve (relayAll C C' X) s)) := by
  refine playAll_serve C C' N ν ?_ P s
  have W := mail_bridge C C' X
  rintro M (z | ⟨r, _ | ⟨y, a⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, a, y⟩ | g | _ | x | z⟩) h s
  case inr.start => exact startAll ..
  case inr.engine => exact engineAll ..
  case inl => simp only [quietAll, hostAll, hashAll, relayAll, askAll, serve_map, serve_call, lift, via_map, via_call, Functor.map_map]
  case inr.key | inr.matrix => rfl
  all_goals simp only [quietAll, hostAll, Homes.move, relayAll, askAll, serve_map, serve_call, within, serve_tag, turn_share N W, turn_draw N W, turn_collect N W,
    turn_take N (E := F.mailPorts) (E' := cleanPorts F X), turn_weights N (E := F.mailPorts) (E' := cleanPorts F X),
    turn_move N (E := F.mailPorts) (E' := cleanPorts F X), tag_map, Functor.map_map]
theorem playAll_clean (P : F.Runners k) :
    (closed (playAll C C' N F.runPorts ν P)).via (clean X.profile) = closed (playAll C C' N (cleanPorts F X) ν P) := by
  have W : Bridge (fun c (s : Unit) => (·, s) <$> clean X.profile c) F.runPorts (cleanPorts F X) :=
    ⟨fun _ _ _ => serve_call .., fun _ _ => serve_call .., fun _ _ _ => serve_call ..⟩
  have := playAll_serve C C' N ν (b := fun c (s : Unit) => (·, s) <$> clean X.profile c) (E := F.runPorts) (E' := cleanPorts F X)
    (t := fun c s => (·, s) <$> call c) ?_ P ()
  · simp only [serve_still call, via_self, Functor.map_map, id_map'] at this
    rwa [serve_still, Functor.map_map, id_map'] at this
  intro M c h s
  simp only [serve_map, serve_call, Functor.map_map]
  rcases c with z | ⟨r, x⟩
  · simp only [quietAll, hostAll, hashAll, serve_map, serve_call, lift, via_map, via_call, Functor.map_map]
  by_cases e : ∃ z, x = .engine z
  · obtain ⟨z, rfl⟩ := e; rfl
  have q {E : Ports F F.setting.Both (Both.Ans _) F.setting.Adv ℕ (Adv.Ans _)} : quietAll C C' N ν E M (.inr (r, x)) h = hostAll C C' N ν E M (.inr (r, x)) h := by
    cases x <;> first | rfl | exact (e ⟨_, rfl⟩).elim
  rw [q, q]
  refine move_serve C C' N ν M r x h s fun g => ?_
  cases x
  case key | matrix => rfl
  case engine => exact (e ⟨_, rfl⟩).elim
  case share y a => exact turn_share (C := C) (C' := C') N W none (M r) (fun _ => masks) (fourthList · (M r)) ν g s y a
  case draw j => exact turn_draw (C := C) (C' := C') N W none (M r) (fun _ => masks) (fourthList · (M r)) ν g s j
  case collect j n => exact turn_collect (C := C) (C' := C') N W none (M r) (fun _ => masks) (fourthList · (M r)) ν g s j n
  case take j a y => exact turn_take (C := C) (C' := C') N (E := F.runPorts) (E' := cleanPorts F X) none (M r) (fun _ => masks) (fourthList · (M r)) ν g s j a y
  case weights w => exact turn_weights (C := C) (C' := C') N (E := F.runPorts) (E' := cleanPorts F X) none (M r) (fun _ => masks) (fourthList · (M r)) ν g s w
  case move y => exact turn_move (C := C) (C' := C') N (E := F.runPorts) (E' := cleanPorts F X) none (M r) (fun _ => masks) (fourthList · (M r)) ν g s y
  case start j x =>
    have one (a : F.setting.Priv) {γ : Type} (k : Option (F.Dg × ℕ) → γ) : (port (F.runPorts.start j x a) >>= fun b => (pure (k b) : F.Code _ _ γ)).serve
        (lift (lift (lift fun c (s : Unit) => (·, s) <$> clean X.profile c))) s = (·, s) <$> (port ((cleanPorts F X).start j x a) >>= fun b => pure (k b)) := by
      rw [serve_seq, serve_port, _root_.map_bind]
      exact (congrArg (· >>= _) ((congrArg port (serve_call ..)).trans (port_map ..))).trans (bind_map_left ..)
    simp only [hosting, turn]
    generalize (if false then some (keyAt (M r)) else none : Option KeyOnly.Key) = dl
    split
    · split
      · rfl
      · split
        · rw [serve_seq, serve_sample, bind_map_left, _root_.map_bind]
          exact congrArg _ (funext fun a => one a _)
        · exact one 0 _
    · rfl
section
variable {Q Z β ι : Type} {A : Q → Type} {B : Z → Type} (E : Ports F Q A Z β B)
theorem playAll_same {P P' : F.Players k Z β B (Fin k × Bytes × Sig)} (e : P.Same P') :
    (closed (playAll C C' N E ν P)).Same (closed (playAll C C' N E ν P')) := by
  rw [playAll_eq, playAll_eq]
  exact ((Prog.Same.right _ fun _ => ((((e.serve _ _).serve _ _).map _).left _)).serve _ _).map _
theorem playAll_sample (l : PMF ι) (P : ι → F.Players k Z β B (Fin k × Bytes × Sig)) :
    (closed (playAll C C' N E ν (sample l >>= P))).Same (sample l >>= fun i => closed (playAll C C' N E ν (P i))) := by
  simp only [playAll_eq, closed, serve_seq, serve_sample, bind_map_left, same_aside_sample, LawfulMonad.bind_assoc]
  exact Prog.Same.sample_swap _ _ _
end
theorem idealAll_eq (P : F.Forgers k) : (func C C' X.profile).law (simulated C C' X.profile (closed (playAll C C' N F.mailPorts ν P))) =
    (func C C' X.profile).law (closed (playAll C C' N F.runPorts ν (allToRuns C C' X P))) := by
  rw [← law_clean, ← law_clean C C' X.profile (closed _), playAll_clean, allToRuns_eq, (playAll_sample C C' N ν _ _ _).env_law, Setting.simulated, via_bind, via_sample]
  refine congrArg _ (congrArg _ (funext fun t => ?_))
  rw [via_map, via_serve]
  exact playAll_below ..

end LargeTables.Run.Several
