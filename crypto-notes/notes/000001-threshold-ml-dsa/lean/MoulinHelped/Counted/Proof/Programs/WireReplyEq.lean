import MoulinHelped.Counted.Proof.Programs.WireAudit
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {X Y : Type} {c c' c'' : _root_.Cost.Code} {a b i j m m' m'' β π : ℕ} {l : Link G} {s : Wires G}

theorem bind_same {p : W G X} {f g : X → W G Y} (h : ∀ a, f a = g a) : p >>= f = p >>= g := congrArg _ (funext h)
theorem ite_bind {P : Prop} {d d' : Decidable P} {p q : W G X} {f g : X → W G Y} (h : ∀ a, f a = g a) :
    @ite _ P d (p >>= f) (q >>= f) = @ite _ P d' p q >>= g := by split_ifs <;> exact bind_same h
theorem ite_unit {P : Prop} {d d' : Decidable P} {p p' : W G Unit} {f g : Unit → W G Y} (e : p = p') (h : ∀ a, f a = g a) :
    @ite _ P d (p >>= f) (f ()) = @ite _ P d' p' (pure ()) >>= g := by
  subst e; split_ifs
  exacts [bind_same h, h ()]
theorem bind_inner {Z : Type} {p : W G X} {q : X → W G Y} {f g : Y → W G Z} (h : ∀ a, q a >>= f = q a >>= g) : p >>= q >>= f = p >>= q >>= g :=
  (LawfulMonad.bind_assoc p q f).trans ((bind_same h).trans (LawfulMonad.bind_assoc p q g).symm)
theorem keyed_bind {P : Prop} {d d' : Decidable P} {x : Cut G} {f g : Link G → W G Y} (h : ∀ l', Same l l' → f l' = g l') :
    @ite _ P d (l.keyed k x s >>= f) (pure l >>= f) = @ite _ P d' (l.keyed k x s) (pure l) >>= g := by
  split_ifs
  · rw [keyed_eq]
    exact bind_inner fun _ => bind_inner fun _ => bind_inner fun _ => h _ ⟨_, _, _, rfl⟩
  · exact h _ ⟨_, _, _, rfl⟩
theorem owing_bind {r : Broadcast G} {f g : Link G → W G Y} (h : ∀ l' : Link G, l'.task = l.task → f l' = g l') : l.owing r >>= f = l.owing r >>= g := by
  unfold Link.owing; split_ifs
  · exact bind_inner fun _ => by rw [bind_map_left, bind_map_left]; exact bind_same fun _ => h _ rfl
  · exact h _ rfl
  · rw [bind_map_left, bind_map_left]; exact bind_same fun _ => h _ rfl
  · exact h _ rfl
theorem own_none {x : Cut G} {p : W G Y} {g : Unit → W G Y} (e : x.listed l.party = none) (h : p = g ()) : p = own l x >>= g := by
  unfold own; rw [e]; exact h
theorem own_some {x : Cut G} {f g : Unit → W G Y} {y} (e : x.listed l.party = some y) (h : ∀ a, f a = g a) :
    (l.entry l.last y.1 >>= fun e => need' (y.2 = e) >>= f) = own l x >>= g := by
  unfold own; rw [e]
  exact ((LawfulMonad.bind_assoc _ _ g).trans (bind_same fun _ => (LawfulMonad.bind_assoc _ _ g).trans (bind_same fun _ => (h _).symm))).symm
theorem turn_eq {P : Prop} {d : Decidable P} (a : ℕ ⊕ ℕ) (p q : ℕ) (y : Bytes) :
    { @ite _ P d { l with task := l.task.afterCommit, n := 17 } l with runBelow := a, live := p, taken := q, picks := y } = turned l P a p q y := by
  unfold turned; split_ifs <;> rfl
theorem turn_at {t : Task G} (e : l.task = t) (y z : Look G) {d : Decidable (y.1.length < z.1.length ∧ t.slots ≠ 0)} (a : ℕ ⊕ ℕ) (p : ℕ) (f) (x : Bytes) :
    { @ite _ _ d { l with task := t.afterCommit, n := 17 } l with
      runBelow := a, live := p, taken := (MoulinMajority.fit G.point t.parties t.f f).elim 0 fun y => (List.range p).countP fun n => (y 0 n).1 = 1, picks := x } =
    turned l (turns l y z) a p (takenOf l.task f p) x := by subst e; exact turn_eq ..
theorem reply_eq (y z : Bytes) : l.reply k i y z = MonadState.get >>= fun s => need' l.isOpen >>= fun _ =>
    modify (fun s => { s with links := s.links.set i { l with isOpen := false } }) >>= fun _ => (l.cut y z).elim failure fun x => taking k l i x s y := by
  refine bind_same fun s => bind_same fun _ => bind_same fun _ => ?_
  cases l.cut y z with
  | none => rfl
  | some x =>
    dsimp -zeta only
    cases e : x.listed l.party
    on_goal 1 => refine own_none e ?_
    on_goal 2 => refine own_some e fun _ => ?_
    all_goals
      refine bind_same fun bad => ite_bind fun rid => bind_same fun m => ?_
      cases m
      all_goals
      refine bind_same fun dg => keyed_bind ?_
      rintro _ ⟨a, b, c, rfl⟩
      refine ite_bind fun a => owing_bind fun l' e' => ?_
      refine bind_same fun before => bind_same fun said => bind_same fun now => ite_unit (congrArg modify (noted_eq now)) fun _ => ?_
      rw [← live_eq, ← picks_eq]; exact congrArg (Link.put · i _) (turn_at e' ..)
end MoulinHelped.Counted.Programs.Wire
