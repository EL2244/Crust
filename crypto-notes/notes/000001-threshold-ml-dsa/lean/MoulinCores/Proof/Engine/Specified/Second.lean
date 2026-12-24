import MoulinCores.Statement.Engine.SpecifiedSecond
import MoulinCores.Proof.Engine.Specified.Stack

/-! # Second kind: the ideal world of the specified engine is the game on the functionality -/
noncomputable section
namespace MoulinCores.Run.Stack
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open Run.Frame Frame.Supply Enters Swap
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C') {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z) (N : Counts)
  {ν : Vec 5 Short → PMF Pair} {Y : Type} {μ : PMF (Key × Y)}
/-- A move of the adversary of the functionality. -/
abbrev move (c : Bytes ⊕ F.Turn (F.setting C C').Adv) :=
  call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) c
/-- A call goes down the stack. -/
def down (c : K.Port B) (s : K.Memory Z) : F.RunPlayer C C' (c.Ans RB × K.Memory Z) := (K.stack X opens Z w c s).via
  (moves (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x))) fun c => move (.inr (.engine c)))
/-- The host of `through`. -/
def relay : (c : Bytes ⊕ F.Turn (K.Post B)) → K.Memory Z →
    F.RunPlayer C C' (Two (fun _ => Out) (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB) c × K.Memory Z)
  | .inl z, s => (·, s) <$> move (.inl z)
  | .inr (.hash z), s => (·, s) <$> move (.inr (.hash z))
  | .inr (.key a b), s => (·, s) <$> move (.inr (.key a b))
  | .inr (.collect j n), s => (·, s) <$> move (.inr (.collect j n))
  | .inr (.fail j n), s => (·, s) <$> move (.inr (.fail j n))
  | .inr (.late x m), s => (·, s) <$> move (.inr (.late x m))
  | .inr (.draw j), s => down K X opens Z w (.draw j) s
  | .inr (.start j x), s => down K X opens Z w (.top (.inr (.run (.start j x 0)))) s
  | .inr (.engine z), s => down K X opens Z w z.port s
theorem through_eq (P : K.Player B RB α) :
    K.through X opens Z P = sample (K.lots Z) >>= fun w => Prod.fst <$> P.serve (relay K X opens Z w) (K.first Z w) := by
  refine congrArg (sample (K.lots Z) >>= ·) (funext fun w => ?_)
  show Prod.fst <$> P.serve _ _ = _
  congr

theorem bridge : Bridge (bare K X opens Z w) { K.ports B RB with draw _ := pure none } { barePorts F C C' with draw _ := pure none }
    fun j x y s => (started K X Z w j x y s).via drop where
  store _ _ _ s := (serve_call ..).trans (bare_store K X opens Z w (.short ⟨16, by omega⟩) _ _ _ s)
  draw _ _ := rfl
  result _ _ s := (serve_call ..).trans (bare_result K X opens Z w _ _ s)
  start j x v s := (serve_call ..).trans (bare_start K X opens Z w j x v s)
theorem serve_down (key : Key) {x : Prog (F.setting C C').Both (Both.Ans _) α} (hx : x.Calls isUser 0) (h : F.Home C C') :
    (x.via (moves (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x))) fun c => move (.inr (.engine c)))).serve
      (hosting ν N (barePorts F C C') key) h = (·, h) <$> port (x.via drop) :=
  serve_moves (fun c h => by rw [serve_call]; rfl) hx h

theorem play_bare (P : Y → K.Player B RB (Bytes × Sig)) (s₀) : Prod.fst <$> (playOn ν N μ (K.ports B RB) P).serve (bare K X opens Z w) s₀ =
    playOn ν N μ (barePorts F C C') fun y => Prod.fst <$> (P y).serve (relay K X opens Z w) s₀ := by
  refine play_serve N _ ?_ P
  have W := bridge K X opens Z w
  rintro key (z | z | ⟨a, b⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z) h s
  · simp only [hosting, relay, serve_map, serve_hashed, serve_call, Functor.map_map]
  · exact (turn_hash N (E := K.ports B RB) (E' := barePorts F C C') key h s z).trans (by simp only [relay, serve_map, serve_call, Functor.map_map]; rfl)
  · exact (turn_key N W key h s a b).trans (by simp only [relay, serve_map, serve_call, Functor.map_map]; rfl)
  · simp only [relay, down, stack_draw, hosting, turnWith, turn]
    by_cases g : (s.1.1.1.1.2.runs j).isSome <;> by_cases k : h.desk.book.key = none
    · simp only [if_pos g, if_pos k, via_map, via_call, moves, serve_map, serve_call, hosting, turnWith, turn]; rfl
    · simp only [if_pos g, if_neg k, via_map, via_call, moves, serve_map, serve_call, hosting, turnWith, turn, serve_port, Functor.map_map]
      erw [serve_call, bare_draw, if_pos g, port_map, Functor.map_map]
    · simp only [if_neg g, if_pos k]; rfl
    · simp only [if_neg g, if_neg k, serve_map, serve_port]
      erw [serve_call, bare_draw, if_neg g]; rfl
  · refine (show _ = _ from ?_ : (hosting ν N (K.ports B RB) key (.inr (.start j x)) h).serve _ s =
      (turnWith ν N { K.ports B RB with draw _ := pure none } key (.start j x) h).serve _ s).trans ((turn_start N W key h s ν j x).trans ?_)
    · rcases x with _ | _ <;> rfl
    simp only [relay, down, stack_start, via_bind, via_call, serve_seq, map_bind]
    erw [serve_call]
    refine congr (congrArg _ (by rcases x with _ | _ <;> rfl)) (funext fun r => ?_)
    obtain ⟨_ | y, h'⟩ := r
    · rfl
    · simp only [Option.elim, via_map, serve_map, Functor.map_map]
      rw [serve_down N key (started_quiet K X Z w (fun _ _ => rfl) ..), Functor.map_map]
  · exact (turn_collect N W key h s j n).trans (by simp only [relay, serve_map, serve_call, Functor.map_map]; rfl)
  · rfl
  · exact (turn_late N (E := K.ports B RB) (E' := barePorts F C C') key h s x m).trans (by simp only [relay, serve_map, serve_call, Functor.map_map]; rfl)
  · show Prog.serve _ (_ <$> port (call z.port)) _ = _
    rw [serve_map, serve_port, serve_call, relay, down, serve_down N key (post_user K X opens Z w z s), Functor.map_map]; rfl

/-- A draw of the adversary may come first. -/
theorem playOn_draw {Q Z' β γ : Type} {A : Q → Type} {B' : Z' → Type} (E : Ports F C C' Q A Z' β B') (l : PMF γ) (P : γ → Y → F.Player Z' β B' (Bytes × Sig)) :
    (sample l >>= fun w => playOn ν N μ E (P w)).Same (playOn ν N μ E fun y => sample l >>= fun w => P w y) := by
  have out {U : Type} {V : U → Type} (ν : (y : U) → PMF (V y)) {Q : Type} {A : Q → Type} {δ : Type} (f : γ → Prog (Q ⊕ U) (Two A V) δ) :
      (sample l >>= fun w => aside ν (f w)) = aside ν (sample l >>= f) := rfl
  simp only [playOn]
  rw [out, out]
  exact same_aside _ (same_aside _ (Same.sample_swap l μ _))

theorem ideal_runs (P : Y → K.Player B RB (Bytes × Sig)) :
    Specified.goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (playOn ν N μ (K.ports B RB) P)) =
      (func X.profile X.matching).Pr (playOn ν N μ (F.runPorts C C') fun y => K.through X opens Z (P y)) := by
  rw [goal_bare, funext fun y => through_eq K X opens Z (P y)]
  refine Eq.trans (congrArg _ (congrArg (sample (K.lots Z) >>= ·) (funext fun w => ?_))) ((playOn_draw N _ _ _).pr _)
  rw [play_bare, play_passing]

end MoulinCores.Run.Stack
