import MoulinCores.Statement.Engine.SpecifiedFirst
import MoulinCores.Proof.Engine.Specified.Second
import MoulinCores.Proof.Engine.First.RunsJoined

/-! # First kind: the ideal world of the specified engine is the game on the functionality -/
noncomputable section
namespace MoulinCores.Run.First.Stack
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open Frame.Supply (Post Port moves)
open Run.Stack Enters First.Swap Supplied
open Run.Swap (lift same_aside)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C')
  {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z) (N : Counts)
  (ν : Vec 5 Short → PMF Pair) {Y : Type} {show' : Vec 5 ℤ → PMF Y}
/-- A move of the adversary of the functionality. -/
abbrev move (c : Bytes ⊕ Turn F (F.setting C C').Adv) :=
  call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) c
/-- A call goes down the stack. -/
def deeper (c : K.Port B) (s : K.Memory Z) : RunPlayer F C C' (c.Ans RB × K.Memory Z) := (K.stack X opens Z w c s).via
  (moves (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x))) fun c => move (.inr (.engine c)))
/-- The host of `relayed`. -/
def relay : (c : Bytes ⊕ Turn F (K.Post B)) → K.Memory Z →
    RunPlayer F C C' (Two (fun _ => Out) (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB) c × K.Memory Z)
  | .inl z, s => (·, s) <$> move (.inl z)
  | .inr (.hash z), s => (·, s) <$> move (.inr (.hash z))
  | .inr (.key d), s => (·, s) <$> move (.inr (.key d))
  | .inr (.collect j n m), s => (·, s) <$> move (.inr (.collect j n m))
  | .inr (.fail j n), s => (·, s) <$> move (.inr (.fail j n))
  | .inr (.late x m), s => (·, s) <$> move (.inr (.late x m))
  | .inr (.deposit j y m), s => (·, s) <$> move (.inr (.deposit j y m))
  | .inr (.answer a j e), s => (·, s) <$> move (.inr (.answer a j e))
  | .inr (.draw j), s => deeper K X opens Z w (.draw j) s
  | .inr (.start j x), s => deeper K X opens Z w (.top (.inr (.run (.start j x 0)))) s
  | .inr (.engine z), s => deeper K X opens Z w z.port s
theorem relayed_eq (P : Caller K B RB α) :
    relayed K X opens Z P = sample (K.lots Z) >>= fun w => Prod.fst <$> P.serve (relay K X opens Z w) (K.first Z w) := by
  refine congrArg (sample (K.lots Z) >>= ·) (funext fun w => ?_)
  show Prod.fst <$> P.serve _ _ = _
  congr

theorem bridge : Bridge' (Run.Stack.bare K X opens Z w) { ports K B RB with draw _ := pure none } { barePorts F C C' with draw _ := pure none }
    fun j x y s => (started K X Z w j x y s).via drop where
  toBridge := Run.Stack.bridge K X opens Z w
  low _ _ _ s := (serve_call ..).trans (bare_store K X opens Z w .low _ _ _ s)
  high _ _ _ s := (serve_call ..).trans (bare_store K X opens Z w .high _ _ _ s)
theorem serve_down (key : Key) {x : Prog (F.setting C C').Both (Both.Ans _) α} (hx : x.Calls isUser 0) (h : Home F C C') :
    (x.via (moves (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x))) fun c => move (.inr (.engine c)))).serve
      (hosting panel N ν (barePorts F C C') key) h = (·, h) <$> port (x.via drop) :=
  serve_moves (fun c h => by rw [serve_call]; rfl) hx h
theorem start_eq {Q Z' β : Type} {A : Q → Type} {B' : Z' → Type} (E : Ports F C C' Q A Z' β B') (d key j x h) :
    turn panel N ν { E with draw := d } key (.start j x) h = turn panel N ν E key (.start j x) h := by rcases x with _ | _ <;> rfl
theorem draw_eq {Q Z' β : Type} {A : Q → Type} {B' : Z' → Type} (E : Ports F C C' Q A Z' β B') (key j) (h : Home F C C') :
    hosting panel N ν E key (.inr (.draw j)) h = if h.base.desk.book.key = none then pure (none, h) else
      (fun g => (g, { h with base := if g.isSome then { h.base with salts := update h.base.salts j (h.base.salts j + 1) } else h.base })) <$> port (E.draw j) := by
  simp only [hosting, turn, common_eq, Frame.turnWith, Frame.turn]
  split
  · rfl
  · rw [conv_map, conv_port, Functor.map_map]

theorem play_bare (P : Y → Caller K B RB (Bytes × Sig)) (s₀) : Prod.fst <$> (play panel N ν (ports K B RB) show' P).serve (Run.Stack.bare K X opens Z w) s₀ =
    play panel N ν (barePorts F C C') show' fun y => Prod.fst <$> (P y).serve (relay K X opens Z w) s₀ := by
  refine play_serve panel N ν _ ?_ P
  have W := bridge K X opens Z w
  rintro key (z | z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z) h s
  · simp only [hosting, relay, serve_map, serve_call, Functor.map_map]
    erw [serve_hashed]
    rw [Functor.map_map]
  · exact (turn_hash panel N ν (E := ports K B RB) (E' := barePorts F C C') key h s z).trans
      (by simp only [relay, serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_key panel N ν W key h s d).trans (by simp only [relay, serve_map, serve_call, Functor.map_map]; rfl)
  · simp only [relay, deeper, stack_draw, draw_eq]
    by_cases g : (s.1.1.1.1.2.runs j).isSome <;> by_cases k : h.base.desk.book.key = none
    · simp only [if_pos g, if_pos k, via_map, via_call, moves, serve_map, serve_call, draw_eq]; rfl
    · simp only [if_pos g, if_neg k, via_map, via_call, moves, serve_map, serve_call, draw_eq, serve_port, Functor.map_map]
      erw [serve_call, bare_draw, if_pos g, port_map, Functor.map_map]
    · simp only [if_neg g, if_pos k]; rfl
    · simp only [if_neg g, if_neg k, serve_map, serve_port]
      erw [serve_call, bare_draw, if_neg g]; rfl
  · refine (congrArg (Prog.serve _ · s) (start_eq panel N ν (ports K B RB) _ key j x h).symm).trans ((turn_start panel N ν W key h s j x).trans ?_)
    simp only [relay, deeper, stack_start, via_bind, via_call, serve_seq, map_bind]
    erw [serve_call]
    refine congr (congrArg _ (start_eq panel N ν (barePorts F C C') _ key j x h)) (funext fun r => ?_)
    obtain ⟨_ | y, h'⟩ := r
    · rfl
    · simp only [Option.elim, via_map, serve_map, Functor.map_map]
      rw [serve_down panel N ν key (started_quiet K X Z w (fun _ _ => rfl) ..), Functor.map_map]
  · exact (turn_collect panel N ν W key h s j n m).trans (by simp only [relay, serve_map, serve_call, Functor.map_map]; rfl)
  · rfl
  · exact (turn_late panel N ν (E := ports K B RB) (E' := barePorts F C C') key h s x m).trans
      (by simp only [relay, serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_deposit panel N ν (E := ports K B RB) (E' := barePorts F C C') key h s j y m).trans
      (by simp only [relay, serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_answer panel N ν (E := ports K B RB) (E' := barePorts F C C') key h s a j e).trans
      (by simp only [relay, serve_map, serve_call, Functor.map_map]; rfl)
  · show Prog.serve _ (_ <$> port (call z.port)) _ = _
    rw [serve_map, serve_port, serve_call, relay, deeper, serve_down panel N ν key (post_user K X opens Z w z s), Functor.map_map]; rfl

/-- A draw of the adversary may come first. -/
theorem play_draw {Q Z' β γ : Type} {A : Q → Type} {B' : Z' → Type} (E : Ports F C C' Q A Z' β B') (l : PMF γ) (P : γ → Y → Player F Z' β B' (Bytes × Sig)) :
    (sample l >>= fun w => play panel N ν E show' (P w)).Same (play panel N ν E show' fun y => sample l >>= fun w => P w y) := by
  have out {U : Type} {V : U → Type} (ν : (y : U) → PMF (V y)) {Q : Type} {A : Q → Type} {δ : Type} (f : γ → Prog (Q ⊕ U) (Two A V) δ) :
      (sample l >>= fun w => aside ν (f w)) = aside ν (sample l >>= f) := rfl
  simp only [play_eq]
  rw [out, out]
  exact same_aside _ (same_aside _ ((Same.sample_swap l _ _).trans (.right _ fun key => Same.sample_swap l _ _)))

theorem ideal_runs (P : Y → Caller K B RB (Bytes × Sig)) :
    Specified.goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (play panel N ν (ports K B RB) show' P)) =
      onRuns panel N ν X show' fun y => relayed K X opens Z (P y) := by
  rw [goal_bare, onRuns, funext fun y => relayed_eq K X opens Z (P y)]
  refine Eq.trans (congrArg _ (congrArg (sample (K.lots Z) >>= ·) (funext fun w => ?_))) ((play_draw panel N ν _ _ _).pr _)
  rw [play_bare, play_passing]

end MoulinCores.Run.First.Stack
