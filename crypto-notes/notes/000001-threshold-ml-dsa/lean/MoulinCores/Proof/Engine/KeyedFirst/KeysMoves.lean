import MoulinCores.Proof.Engine.Specified.First
import MoulinCores.Proof.Engine.Keyed.Marks
import MoulinCores.Proof.Engine.First.Owned

/-! # First kind: moves before the message read neither named points nor kept entries, keep releases, and pass below the stack one by one -/
noncomputable section
namespace MoulinCores.Run.First.Stack
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open Frame.Supply (Post Port moves)
open Run.Stack Enters First.Swap Supplied Client AfterMessage
open Run.Swap (lift)
open SeedEngine.Keyed.Proof
open MoulinCores.Wire.First (Named Tag)

section General
variable {Q Q₁ σ α : Type} {A : Q → Type} {A₁ : Q₁ → Type}
/-- A relation on states that each call outside a class keeps holds at the end of a run with no call of the class. -/
theorem leaves_calls {h : (c : Q) → σ → Prog Q₁ A₁ (A c × σ)} {Rel : σ → σ → Prop} (refl : ∀ s, Rel s s) (trans : ∀ s t u, Rel s t → Rel t u → Rel s u)
    {o : Q → Bool} (hh : ∀ c s, o c = false → Leaves (fun r => Rel s r.2) (h c s)) {P : α → Prop} {x : Prog Q A α} (hx : Leaves P x) (hc : x.Calls o 0) (s : σ) :
    Leaves (fun r => P r.1 ∧ Rel s r.2) (x.serve h s) := by
  induction x generalizing s with
  | ret a => exact ⟨hx, refl s⟩
  | draw l k ih => exact fun b => ih b (hx b) (hc b) s
  | ask c k ih =>
    exact Ends.bind (hh c s (by simpa using hc.1)) fun r e => Ends.mono (ih r.1 (hx r.1) (by simpa using hc.2 r.1) r.2) fun _ y => ⟨y.1, trans _ _ _ e y.2⟩
end General

/-- Some draws, for lemmas that name them and do not read them. -/
@[reducible] def anyDraws : Draws where
  law _ _ := pure 0
  tau _ := 0
  move := MoulinCores.Wire.moveWith fun _ => pure 0
  hash _ _ _ _ _ _ := rfl
  other C C' N key x a b s h := by
    rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
    cases x <;> first | rfl | exact h.elim
  enter _ _ _ _ _ _ _ _ _ _ _ := rfl
attribute [local instance] anyDraws

variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (ν : Vec 5 Short → PMF Pair)
/-- The memory with other named points and kept entries. -/
def dress (nm : ℕ → Option (ℕ → Named F.rings)) (kp : Name → p.Party → Tag F.rings) (h : Home F C C') : Home F C C' :=
  { h with more := { h.more with named := nm }, kept := kp }
/-- The memory with no named point. -/
def unname (h : Home F C C') : Home F C C' := dress (fun _ => none) h.kept h
/-- Steps after the message, answers and deposits. -/
def isAfter {Z : Type} : Bytes ⊕ Turn F Z → Bool | .inr (.late ..) | .inr (.answer ..) | .inr (.deposit ..) => true | _ => false
section Moves
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B) (key : Key)
theorem start_dress (nm kp) (h : Home F C C') (j x) : (dress nm kp h).more.start h.base.toFront j x = { h.more.start h.base.toFront j x with named := nm } := by
  rcases x with o | x
  · simp only [More.start]; split <;> rfl
  · rfl
theorem hosting_dress (c) (hc : isAfter c = false) (h : Home F C C') (nm kp) :
    (fun r => (r.1, unname r.2)) <$> hosting panel N ν E key c (dress nm kp h) = (fun r => (r.1, dress (fun _ => none) kp r.2)) <$> hosting panel N ν E key c h := by
  rcases c with z | z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z <;> try cases hc
  all_goals simp only [hosting, turn, common_eq]
  · rw [Functor.map_map, Functor.map_map]; rfl
  · rw [Functor.map_map, Functor.map_map]; rfl
  · rw [apply_ite (Functor.map _), apply_ite (Functor.map _)]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    simp only [map_bind, bind_map_left]
    refine congrArg _ (funext fun T => congrArg _ (funext fun r => ?_))
    rw [apply_ite (Functor.map _), apply_ite (Functor.map _)]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    simp only [map_bind]; rfl
  · rw [Functor.map_map, Functor.map_map]; rfl
  · rw [apply_ite (Functor.map _), apply_ite (Functor.map _)]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    simp only [Functor.map_map]
    refine congrArg (· <$> _) (funext fun r => ?_)
    split
    · erw [start_dress]; rfl
    · rfl
  · rw [show (dress nm kp h).more.helping (dress nm kp h).base.toFront j n = h.more.helping h.base.toFront j n from rfl]
    split
    · simp only [map_bind]
      refine congrArg _ (funext fun o => ?_)
      cases o <;> rfl
    · simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun r => ?_)
      split
      · rw [show (dress nm kp h).base.runs j n = h.base.runs j n from rfl]
        cases h.base.runs j n <;> rfl
      · rfl
  · rw [Functor.map_map, Functor.map_map]; rfl
  · rw [Functor.map_map, Functor.map_map]; rfl
theorem collect_named (h : Home F C C') (j m a b kp) : (fun r => (r.1, dress (fun _ => none) kp r.2)) <$> hosting panel N ν E key (.inr (.collect j m a)) h =
    (fun r => (r.1, dress (fun _ => none) kp r.2)) <$> hosting panel N ν E key (.inr (.collect j m b)) h := by
  simp only [hosting, turn]
  split
  · rfl
  · simp only [Functor.map_map]
    refine congrArg (· <$> _) (funext fun r => ?_)
    split
    · cases h.base.runs j m <;> rfl
    · rfl
/-- What a move before the message keeps. -/
def Keeps (h h' : Home F C C') : Prop :=
  ((Owned C h.base.toFront → Owned C h'.base.toFront) ∧ h'.base.desk.book.releases = h.base.desk.book.releases) ∧ h'.kept = h.kept
theorem base_keeps (x : F.Turn Z) (hx : ∀ y m, x ≠ .late y m) (s : F.Home C C') : Leaves (fun r => (Owned C s.toFront → Owned C r.2.toFront) ∧
    r.2.desk.book.releases = s.desk.book.releases) (Frame.turnWith ν N E.toPorts key x s) := by
  have same : (Owned C s.toFront → Owned C s.toFront) ∧ s.desk.book.releases = s.desk.book.releases := ⟨id, rfl⟩
  rcases x with z | ⟨a, b⟩ | j | ⟨j, o | x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, y⟩ | z <;> simp only [Frame.turnWith, Frame.turn]
  · split
    exacts [Ends.map _ fun _ => same, same]
  · split
    · exact same
    · split
      · exact Ends.seq _ fun _ => ⟨fun h => h.same rfl rfl rfl rfl rfl rfl, rfl⟩
      · exact ⟨fun h => h.same rfl rfl rfl rfl rfl rfl, rfl⟩
  · split
    · exact same
    · refine Ends.map _ fun g => ?_
      cases g
      exacts [same, ⟨fun h => h.same rfl rfl rfl rfl rfl rfl, rfl⟩]
  · split
    · split
      · exact same
      · next s' e =>
        refine Ends.seq _ fun y => Ends.seq _ fun a => ?_
        cases a
        · exact same
        refine ⟨fun h => h.join e, ?_⟩
        simp only [Frame.Front.join] at e
        split_ifs at e with z
        cases e
        obtain ⟨r, -, -, -, -, e⟩ := local_join _ _ j z.1
        refine (congrArg (·.releases) e).trans ?_
        show (s.list o).desk.book.releases = _
        unfold Frame.Front.list; split_ifs <;> rfl
    · exact Ends.map _ fun _ => same
  · exact Ends.map _ fun _ => same
  · split
    · next n' r e =>
      split
      · next hs =>
        refine Ends.seq _ fun a => ?_
        cases a
        · exact same
        obtain ⟨k, -, e⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨r', e', e⟩ := Option.map_eq_some_iff.1 e
        cases e
        exact ⟨fun h => h.pass _ e' hs, rfl⟩
      · exact same
    · exact same
  · rcases s.runs j n with _ | k
    · exact same
    refine ⟨fun h => h.fail k j, ?_⟩
    rcases local_fail (N := N) (C := C) s.toFront k j with e | ⟨-, e⟩ <;> exact congrArg (·.releases) e
  · exact absurd rfl (hx _ _)
  · exact Ends.map _ fun _ => same
theorem hosting_keeps (c) (h : Home F C C') (hc : isAfter c = false) : Leaves (fun r => Keeps h r.2) (hosting panel N ν E key c h) := by
  have same : Keeps h h := ⟨⟨id, rfl⟩, rfl⟩
  have com (x : F.Turn Z) (hx : ∀ y m, x ≠ .late y m) : Leaves (fun r => Keeps h r.2) (common N ν E key x h) :=
    Ends.map' (Ends.via (base_keeps N ν E key x hx h.base) _) fun _ y => ⟨y, rfl⟩
  rcases c with z | z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z <;> try cases hc
  all_goals simp only [hosting, turn]
  · exact Ends.map _ fun _ => same
  · exact Ends.map _ fun _ => same
  · split
    · exact same
    refine Ends.seq _ fun T => Ends.bind (com _ (by nofun)) fun r y => ?_
    split
    exacts [Ends.seq _ fun _ => Ends.seq _ fun _ => y, y]
  · exact com (.draw j) nofun
  · split
    · exact Ends.map' (com _ (by nofun)) fun r y => by split <;> exact y
    · exact same
  · split
    · exact Ends.seq _ fun o => by cases o <;> exact same
    · exact Ends.map' (com _ (by nofun)) fun r y => by split <;> exact y
  · exact com (.fail j n) nofun
  · exact com (.engine z) nofun
end Moves
/-- A new release comes from a call of Release by its signer. -/
theorem releases_sender (Bk : Book p) (c : Chal) (x : MoulinCores.Call p) {a j} (e : (effect C Bk c x).2.releases a j ≠ none) :
    Bk.releases a j ≠ none ∨ x = .act a.1 (.release a.2 j) := by
  cases x with
  | act n x =>
    simp only [effect] at e
    split at e
    · cases x with
      | release i l =>
        by_cases z : a = (n, i) ∧ j = l
        · obtain ⟨rfl, rfl⟩ := z; exact .inr rfl
        refine .inl ?_
        simp only [acted] at e
        split at e
        · split_ifs at e <;> first | exact e | skip
          all_goals
            by_cases y : a = (n, i)
            · subst y; simpa only [update_self, update_of_ne fun w => z ⟨rfl, w⟩] using e
            · simpa only [update_of_ne y] using e
        · exact e
      | top i l msg => simp only [acted] at e; split_ifs at e <;> exact .inl e
      | hear i l w => simp only [acted] at e; split at e <;> [split_ifs at e; skip] <;> exact .inl e
      | «open» i l kit => simp only [acted] at e; split at e <;> [split_ifs at e; skip] <;> exact .inl e
      | tell i l ψ D => simp only [acted] at e; split at e <;> [split_ifs at e; skip] <;> exact .inl e
      | _ => exact .inl e
    · exact .inl e
  | drop l y => simp only [effect] at e; split at e <;> exact .inl e
  | _ => exact .inl e

variable (K : F.Supply C C') (X : F.Rules C C') {B : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
/-- One move of the game above the stack is the move through `relay`. -/
theorem host_bare (key : Key) (c) (hc : isAfter c = false) (h s) : (hosting panel N ν (ports K B RB) key c h).serve (lift (lift (Run.Stack.bare K X opens Z w))) s =
    (fun r => ((r.1.1, r.2), r.1.2)) <$> (relay K X opens Z w c s).serve (hosting panel N ν (barePorts F C C') key) h := by
  have W := bridge K X opens Z w
  rcases c with z | z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z <;> try cases hc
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
  · show Prog.serve _ (_ <$> port (call z.port)) _ = _
    rw [serve_map, serve_port, serve_call, relay, deeper, serve_down panel N ν key (post_user K X opens Z w z s), Functor.map_map]; rfl

end MoulinCores.Run.First.Stack
