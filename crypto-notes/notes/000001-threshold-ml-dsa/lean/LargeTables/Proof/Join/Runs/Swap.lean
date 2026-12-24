import LargeTables.Proof.Join.Runs.Ports
import MoulinTables.Proof.Engine.Runs.Local

/-! # The game below the simulator is the game beside the functionality -/
noncomputable section
namespace LargeTables.Run.Bridging
open Common Common.KeyOnly Common.Prog Finset Function Classical LargeTables.Setting Frame
open MoulinCores.Run.Swap (lift aside_serve serve_quiet)
open MoulinTables (Shares)
open MoulinTables.Run.Local (via_congr)

section Engine
variable {G : Setting} (C C' : Finset G.H) (X : G.Profile)
/-- A start on an input that holds no request is refused at once. -/
def clean : (c : G.Both) → Prog G.Both (Both.Ans G) (Both.Ans G c)
  | .inl (.start i x a) => if X x = none then pure none else call (R := Both.Ans G) (.inl (.start i x a))
  | c => call c
theorem law_clean {α : Type} (A : Prog G.Both (Both.Ans G) α) : (func C C' X).law (A.via (clean X)) = (func C C' X).law A := by
  simp only [Env.law, lawWith_via]
  refine congrArg _ (funext fun s => congrArg _ (congrArg₂ (lawWith · A ·) (funext fun c => funext fun s => ?_) rfl))
  rcases c with (_ | _ | ⟨i, x, a⟩ | _) | c
  case inl.start =>
    simp only [clean]
    split
    · rename_i h
      simp only [func, Env.served, under, user, h, lawWith_pure, PMF.pure_map]; rfl
    · exact lawWith_call ..
  all_goals exact lawWith_call ..
theorem hashed_calls {α : Type} (x : G.Code α) : (Setting.hashed x).Calls Sum.isLeft 0 :=
  (Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun _ => Calls.call_zero rfl _) (Calls.none _ 0)).mono le_rfl
theorem reply_calls (i n e s) : (front C C' X (.reply i n e) s).Calls Sum.isLeft 0 := by
  simp only [front]
  refine Calls.bind_le (a := 0) (b := 0) (hashed_calls _) (fun o => ?_) le_rfl
  split
  · exact Calls.bind_le (a := 0) (b := 0) (Calls.call_zero rfl _) (fun _ => trivial) le_rfl
  · trivial
/-- What the simulator does after the functionality has answered a start. -/
def after (i : G.H) (x : G.Name) (a : Option (G.Dg × ℕ)) (s : G.Sim) : Prog G.Both (Both.Ans G) (Option (G.Dg × G.Sent) × G.Sim) := match a, X x with
  | some (rid, n), some y => do
    let priv : G.Priv ← call (R := Both.Ans G) (.inr (.chosen i n)); let t : G.Store ← call (R := Both.Ans G) (.inr .points)
    let o := s.parties.begin C C' i n { prog := y.prog, rid, priv, given := s.given C' y.prog t i }
    pure (some (rid, o.1), { s with parties := o.2, run := update s.run rid (update (s.run rid) i n) })
  | _, _ => pure (none, s)
theorem front_start (i x a s) : front C C' X (.start i x a) s = call (R := Both.Ans G) (.inl (.start i x a)) >>= fun b => after C C' X i x b s := by
  simp only [front]
  refine congrArg _ (funext fun b => ?_)
  unfold after
  rcases b with _ | ⟨rid, n⟩ <;> cases X x <;> rfl
end Engine

variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (dealer : Bool)
def ask (c : Bytes ⊕ F.Turn F.setting.Adv) : F.Player F.setting.Adv ℕ (Adv.Ans _) (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _)) c) := call c
/-- The host of the first translator. -/
def relay : (c : Bytes ⊕ F.Turn F.Mail) → F.setting.Sim →
    F.Player F.setting.Adv ℕ (Adv.Ans _) (Two (fun _ => Out) (Turn.Reply F.setting.Sent fun z : F.Mail => Call.Ans _ z.call) c × F.setting.Sim)
  | .inl z, s => (·, s) <$> ask (.inl z)
  | .inr (.start j x), s => (front C C' X.profile (.start j (.inl x) 0) s).via fun
    | .inl (.start ..) => ask (.inr (.start j x)) | .inl (.store ..) => pure () | .inl (.draw _) | .inl (.result ..) => pure none
    | .inr c => ask (.inr (.engine c))
  | .inr (.engine z), s => (front C C' X.profile z.call s).via fun
    | .inl (.store ..) => pure () | .inl (.start ..) | .inl (.draw _) | .inl (.result ..) => pure none | .inr c => ask (.inr (.engine c))
  | .inr .key, s => (·, s) <$> ask (.inr .key) | .inr (.share y r), s => (·, s) <$> ask (.inr (.share y r))
  | .inr (.draw j), s => (·, s) <$> ask (.inr (.draw j)) | .inr (.collect j n), s => (·, s) <$> ask (.inr (.collect j n))
  | .inr (.take j a y), s => (·, s) <$> ask (.inr (.take j a y)) | .inr (.weights g), s => (·, s) <$> ask (.inr (.weights g))
  | .inr .matrix, s => (·, s) <$> ask (.inr .matrix) | .inr (.move x), s => (·, s) <$> ask (.inr (.move x))
theorem toRuns_eq (P : F.Forger) : toRuns C C' X P =
    sample (unif F.setting.Table) >>= fun t => Prod.fst <$> P.serve (relay C C' X) { parties := { hid := t } } := by
  unfold toRuns
  dsimp only
  congr; funext t; congr; funext c s
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  case inr.start | inr.engine => simp only [relay]; congr; funext c; rcases c with (_ | _ | _ | _) | _ <;> rfl
  all_goals rfl
variable (F) in
def cleanPorts : Ports F F.setting.Both (Both.Ans _) F.setting.Adv ℕ (Adv.Ans _) :=
  { F.runPorts with start j x a := clean X.profile (.inl (.start j (.inl x) a)) }
/-- The simulator, with such starts refused. -/
def below (c : F.setting.Call) (s : F.setting.Sim) := (front C C' X.profile c s).via (clean X.profile)
theorem mail_bridge : Bridge (below C C' X) F.mailPorts (cleanPorts F X) where
  store _ _ _ := serve_call ..
  draw _ _ := serve_call ..
  result _ _ _ := serve_call ..

theorem turn_engine (key : KeyOnly.Key) (z : F.Mail) (h : F.Home) (s : F.setting.Sim) :
    (hosting C C' N F.mailPorts dealer ν key (.inr (.engine z)) h).serve (lift (lift (lift (below C C' X)))) s =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (relay C C' X (.inr (.engine z)) s).serve (hosting C C' N (cleanPorts F X) dealer ν key) h := by
  have c : (front C C' X.profile z.call s).Calls Sum.isLeft 0 := by
    cases z
    exacts [(Calls.call_zero rfl _).map, (Calls.call_zero rfl _).map, reply_calls ..]
  let g : (c : F.setting.Both) → Prog F.setting.Both (Both.Ans _) (Both.Ans _ c) := fun
    | .inl (.store ..) => pure () | .inl (.start ..) | .inl (.draw _) | .inl (.result ..) => pure none | .inr c => call (R := Both.Ans _) (.inr c)
  have e : below C C' X z.call s = (front C C' X.profile z.call s).via g := via_congr c (by rintro (_ | _) e; exacts [absurd e nofun, rfl])
  show Prog.serve _ (_ <$> port _) _ = _
  rw [serve_map, serve_port, relay, serve_quiet (g' := fun c => port (g c)) (by rintro ((_ | _ | _ | _) | _) h <;> first | rfl | exact serve_call ..),
    Functor.map_map]
  exact congrArg _ ((congrArg _ ((serve_call ..).trans e)).trans (via_via ..))
theorem turn_start (key : KeyOnly.Key) (j x) (h : F.Home) (s : F.setting.Sim) :
    (hosting C C' N F.mailPorts dealer ν key (.inr (.start j x)) h).serve (lift (lift (lift (below C C' X)))) s =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (relay C C' X (.inr (.start j x)) s).serve (hosting C C' N (cleanPorts F X) dealer ν key) h := by
  let up (next : F.Stage) (c : Bool) : F.Home := if c then { h.at j next with runs := put (G := F.setting) h.runs j (h.salts j) (some x.1) } else h
  let K (r : Option (F.Dg × ℕ) × F.Home) := (fun o => ((o.1.1, o.2), o.1.2)) <$> ((after C C' X.profile j (.inl x) r.1 s).via fun
    | .inl (.start ..) => ask (.inr (.start j x)) | .inl (.store ..) => pure () | .inl (.draw _) | .inl (.result ..) => pure none
    | .inr c => ask (.inr (.engine c))).serve (hosting C C' N (cleanPorts F X) dealer ν key) r.2
  have none' (h') : K (none, h') = pure ((none, h'), s) := rfl
  have one (next : F.Stage) (a : F.setting.Priv) : (port (F.mailPorts.start j x a) >>= fun b => (pure (b, up next b.isSome) : F.Code _ _ _)).serve
        (lift (lift (lift (below C C' X)))) s = (port ((cleanPorts F X).start j x a) >>= fun b => pure (b, up next b.isSome)) >>= K := by
    rw [serve_seq, serve_port]
    simp only [mailPorts, cleanPorts, serve_call, below, front_start, via_bind, via_call, port_bind, LawfulMonad.bind_assoc, pure_bind, clean]
    split
    · rfl
    · rename_i e
      refine congrArg _ (funext fun b => ?_)
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 e
      obtain _ | ⟨rid, n⟩ := b
      · rfl
      · simp only [K, after, e]; rfl
  rw [relay, front_start, via_bind, via_call, serve_seq, map_bind]
  refine Eq.trans ?_ (congrArg (· >>= K) (serve_call (hosting C C' N (cleanPorts F X) dealer ν key) (.inr (.start j x)) h).symm)
  simp only [hosting, turn]
  generalize (if dealer then some key else none : Option KeyOnly.Key) = dl
  split
  · split
    · rfl
    · split
      · rw [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
        exact congrArg _ (funext fun a => one _ a)
      · exact one _ 0
  · rfl

theorem play_below (P : F.Forger) (s : F.setting.Sim) : Prod.fst <$> (closed (play C C' N F.mailPorts dealer ν P)).serve (below C C' X) s =
    closed (play C C' N (cleanPorts F X) dealer ν (Prod.fst <$> P.serve (relay C C' X) s)) := by
  refine play_serve N ν s dealer ?_ P
  have W := mail_bridge C C' X
  rintro key (z | _ | ⟨y, r⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, a, y⟩ | g | _ | x | z) h s
  · simp only [hosting, relay, ask, serve_map, serve_hashed, serve_call, Functor.map_map]
  · rfl
  · exact (turn_share (C := C) (C' := C') N W (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s y r).trans (by simp only [relay, ask, serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_draw (C := C) (C' := C') N W (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s j).trans (by simp only [relay, ask, serve_map, serve_call, Functor.map_map]; rfl)
  · exact turn_start ..
  · exact (turn_collect (C := C) (C' := C') N W (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s j n).trans (by simp only [relay, ask, serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_take (C := C) (C' := C') N (E := F.mailPorts) (E' := cleanPorts F X) (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s j a y).trans (by simp only [relay, ask, serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_weights (C := C) (C' := C') N (E := F.mailPorts) (E' := cleanPorts F X) (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s g).trans (by simp only [relay, ask, serve_map, serve_call, Functor.map_map]; rfl)
  · rfl
  · exact (turn_move (C := C) (C' := C') N (E := F.mailPorts) (E' := cleanPorts F X) (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s x).trans (by simp only [relay, ask, serve_map, serve_call, Functor.map_map]; rfl)
  · exact turn_engine ..
theorem play_clean (P : F.Runner) : (closed (play C C' N F.runPorts dealer ν P)).via (clean X.profile) = closed (play C C' N (cleanPorts F X) dealer ν P) := by
  have W : Bridge (fun c (s : Unit) => (·, s) <$> clean X.profile c) F.runPorts (cleanPorts F X) :=
    ⟨fun _ _ _ => serve_call .., fun _ _ => serve_call .., fun _ _ _ => serve_call ..⟩
  have := play_serve (C := C) (C' := C') N (b := fun c (s : Unit) => (·, s) <$> clean X.profile c) (E := F.runPorts) (E' := cleanPorts F X) ν () dealer
    (t := fun c s => (·, s) <$> call c) ?_ P
  · simp only [serve_still call, via_self, Functor.map_map, id_map'] at this
    rwa [serve_still, Functor.map_map, id_map'] at this
  intro key c h s
  simp only [serve_map, serve_call, Functor.map_map]
  rcases c with z | _ | ⟨y, r⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, a, y⟩ | g | _ | x | z
  · simp only [hosting, serve_map, serve_hashed, Functor.map_map]
  · rfl
  · exact turn_share (C := C) (C' := C') N W (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s y r
  · exact turn_draw (C := C) (C' := C') N W (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s j
  · have one (a : F.setting.Priv) {γ : Type} (k : Option (F.Dg × ℕ) → γ) : (port (F.runPorts.start j x a) >>= fun b => (pure (k b) : F.Code _ _ γ)).serve
        (lift (lift (lift fun c (s : Unit) => (·, s) <$> clean X.profile c))) s = (·, s) <$> (port ((cleanPorts F X).start j x a) >>= fun b => pure (k b)) := by
      rw [serve_seq, serve_port, map_bind]
      exact (congrArg (· >>= _) ((congrArg port (serve_call ..)).trans (port_map ..))).trans (bind_map_left ..)
    simp only [hosting, turn]
    generalize (if dealer then some key else none : Option KeyOnly.Key) = dl
    split
    · split
      · rfl
      · split
        · rw [serve_seq, serve_sample, bind_map_left, map_bind]
          exact congrArg _ (funext fun a => one a _)
        · exact one 0 _
    · rfl
  · exact turn_collect (C := C) (C' := C') N W (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s j n
  · exact turn_take (C := C) (C' := C') N (E := F.runPorts) (E' := cleanPorts F X) (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s j a y
  · exact turn_weights (C := C) (C' := C') N (E := F.runPorts) (E' := cleanPorts F X) (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s g
  · rfl
  · exact turn_move (C := C) (C' := C') N (E := F.runPorts) (E' := cleanPorts F X) (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν h s x
  · rfl

theorem play_same {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F Q A Z β B) {P P' : F.Player Z β B (Bytes × Sig)} (e : P.Same P') :
    (closed (play C C' N E dealer ν P)).Same (closed (play C C' N E dealer ν P')) := by
  rw [play_eq, play_eq]
  exact ((Prog.Same.right _ fun _ => ((((((e.serve _ _).serve _ _).map _).serve _ _).map _).left _)).serve _ _).map _
theorem same_aside_sample {Q Y ι γ : Type} {A : Q → Type} {U : Y → Type} (μ : (y : Y) → PMF (U y)) (l : PMF ι) (f : ι → Prog (Q ⊕ Y) (Two A U) γ) :
    aside μ (sample l >>= f) = sample l >>= fun i => aside μ (f i) := by
  simp only [aside, serve_seq, serve_sample, bind_map_left, map_bind]
theorem play_sample {Q Z β ι : Type} {A : Q → Type} {B : Z → Type} (E : Ports F Q A Z β B) (l : PMF ι) (P : ι → F.Player Z β B (Bytes × Sig)) :
    (closed (play C C' N E dealer ν (sample l >>= P))).Same (sample l >>= fun i => closed (play C C' N E dealer ν (P i))) := by
  simp only [play_eq, closed, serve_seq, serve_sample, bind_map_left, same_aside_sample, LawfulMonad.bind_assoc]
  exact Prog.Same.sample_swap _ _ _
/-- The ideal world of the engine is the game beside the functionality. -/
theorem ideal_eq (P : F.Forger) : (func C C' X.profile).law (simulated C C' X.profile (closed (play C C' N F.mailPorts dealer ν P))) =
    (func C C' X.profile).law (closed (play C C' N F.runPorts dealer ν (toRuns C C' X P))) := by
  rw [← law_clean, ← law_clean C C' X.profile (closed _), play_clean, toRuns_eq, (play_sample C C' N ν dealer _ _ _).env_law, simulated, via_bind, via_sample]
  refine congrArg _ (congrArg _ (funext fun t => ?_))
  rw [via_map, via_serve]
  exact play_below ..

end LargeTables.Run.Bridging
