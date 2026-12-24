import MoulinCores.Proof.Engine.Specified.Second
import MoulinCores.Proof.Engine.Keyed.Memory

/-! # Moves before the message do not read marks, and pass below the stack one by one -/
noncomputable section
namespace MoulinCores.Run.Stack
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open Run.Frame Frame.Supply Enters Swap
open SeedEngine.Keyed.Proof

section General
variable {Q Q₁ σ τ α : Type} {A : Q → Type} {A₁ : Q₁ → Type}
theorem serve_abs_calls (abs : σ → τ) {o : Q → Bool} {h : (c : Q) → σ → Prog Q₁ A₁ (A c × σ)} {h' : (c : Q) → τ → Prog Q₁ A₁ (A c × τ)}
    (e : ∀ c s, o c = false → h' c (abs s) = (fun r => (r.1, abs r.2)) <$> h c s) {x : Prog Q A α} (hx : x.Calls o 0) (s : σ) :
    x.serve h' (abs s) = (fun r => (r.1, abs r.2)) <$> x.serve h s := by
  induction x generalizing s with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hx b) s)
  | ask c k ih =>
    rw [ask_eq, serve_seq, serve_seq, serve_call, serve_call, e c s (by simpa using hx.1), bind_map_left, map_bind]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hx.2 r.1) r.2)
/-- Notes beside the answers may go. -/
theorem drop_notes (g : (c : Q) → Prog Q₁ A₁ (A c)) (see : σ → (c : Q) → A c → σ) (x : Prog Q A α) (t : σ) :
    Prod.fst <$> x.serve (fun c t => (fun a => (a, see t c a)) <$> g c) t = x.via g := by
  induction x generalizing t with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b t)
  | ask c k ih => simp only [ask_eq, serve_seq, serve_call, via_bind, via_call, bind_map_left, map_bind, ih]
end General

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
/-- The memory with other marks. -/
def remark (m : Name → View → Option F.rings.Marks) (s : F.Home C C') : F.Home C C' := { s with desk := { s.desk with marks := m } }
/-- A step after the message. -/
def isLate {Z : Type} : Bytes ⊕ F.Turn Z → Bool | .inr (.late ..) => true | _ => false
theorem join_remark (N : Counts) (m) (s : F.Front) (j o) : ({ s with desk := { s.desk with marks := m } } : F.Front).join N C j o =
    (s.join N C j o).map fun s' => { s' with desk := { s'.desk with marks := m } } := by
  simp only [Front.join, Front.list, Front.number]
  by_cases e : o ∈ s.orders
  · simp only [if_pos e]
    rw [apply_ite (Option.map _)]; rfl
  · simp only [if_neg e]
    rw [apply_ite (Option.map _)]; rfl
theorem hosting_remark {Q Z β : Type} {A : Q → Type} {B : Z → Type} (ν N) (E : Ports F C C' Q A Z β B) (key : Key) (m) (c) (s : F.Home C C')
    (h : isLate c = false) : hosting ν N E key c (remark m s) = (fun r => (r.1, remark m r.2)) <$> hosting ν N E key c s := by
  rcases c with z | z | ⟨a, b⟩ | j | ⟨j, o | x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, y⟩ | z <;> simp only [hosting, turnWith, turn]
  · rw [Functor.map_map]
  · rw [apply_ite (Functor.map _), Functor.map_map]; rfl
  · rw [apply_ite (Functor.map _)]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    rw [apply_ite (Functor.map _)]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [map_bind]; rfl
  · rw [apply_ite (Functor.map _), Functor.map_map]
    refine ite_congr rfl (fun _ => rfl) fun _ => congrArg (· <$> _) (funext fun g => ?_)
    cases g <;> rfl
  · rw [apply_ite (Functor.map _), Functor.map_map]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [show (remark m s).join N C j o = _ from join_remark N m s.toFront j o]
    rcases s.join N C j o with _ | s'
    · rfl
    · simp only [Option.map_some, map_bind]
      refine congrArg _ (funext fun y => congrArg _ (funext fun a => ?_))
      cases a <;> rfl
  · rw [Functor.map_map]
  · rw [show ((remark m s).runs j n).bind (fun n => ((remark m s).desk.book.requests[n]?).map (n, ·)) =
      (s.runs j n).bind fun n => (s.desk.book.requests[n]?).map (n, ·) from rfl]
    rcases (s.runs j n).bind fun n => (s.desk.book.requests[n]?).map (n, ·) with _ | ⟨n', r⟩ <;> dsimp only
    swap
    · rw [apply_ite (Functor.map _), map_bind]
      refine ite_congr rfl (fun _ => congrArg _ (funext fun a => ?_)) fun _ => rfl
      cases a <;> rfl
    · rfl
  · show Prog.ret (_, (s.runs j n).elim _ _) = Prog.ret (_, remark m ((s.runs j n).elim _ _))
    cases s.runs j n <;> rfl
  · cases h
  · rw [Functor.map_map]

variable (K : F.Supply C C') (X : F.Rules C C') {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z) (N : Counts) {ν : Vec 5 Short → PMF Pair}
/-- One move of the game above the stack is the move through `relay`. -/
theorem host_bare (key : Key) (c h s) : (hosting ν N (K.ports B RB) key c h).serve (lift (lift (bare K X opens Z w))) s =
    (fun r => ((r.1.1, r.2), r.1.2)) <$> (relay K X opens Z w c s).serve (hosting ν N (barePorts F C C') key) h := by
  have W := bridge K X opens Z w
  rcases c with z | z | ⟨a, b⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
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

end MoulinCores.Run.Stack
