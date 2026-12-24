import Common.Threshold.Statement.Sessions
import Common.Threshold.Proof.Schnorr
/-! # Tools: the chance of a written play on the relay is the verdict on its log -/
noncomputable section
namespace Common.Threshold.Sessions
open Classical Finset Function Common Witness

/-- The events after one move. -/
def after (l : List (Event parrot)) : Move parrot → List (Event parrot)
  | .step i run x => if ¬ (Log.mk () l).Corrupt i ∧ (∀ y, x = .inr y → wire.Relays ⟨(), l⟩ i run y) ∧
      (x.isLeft → ∀ t, ¬ (Log.mk () l).Started i run t) then .step i run x () (x.elim (fun _ => []) (·.2)) :: l else l
  | .corrupt i => if ¬ (Log.mk () l).Corrupt i then .corrupt i :: l else l
  | _ => l
def at' (l : List (Event parrot)) : Config parrot := ⟨⟨(), l⟩, fun _ => (), ()⟩
theorem answer_log (x : Move parrot) (l) : Leaves (fun r => r.2 = at' (after l x)) (relay.answer x (at' l)) := by
  cases x with
  | oracle x => exact x.elim
  | ideal c x => exact x.elim
  | corrupt i => simp only [Model.answer, after, relay, Model.over, Model.adaptive, at', true_and]; split_ifs <;> rfl
  | step i run x =>
    simp only [Model.answer, after, relay, Model.over, Model.adaptive, Model.static, at', true_and]; split_ifs
    · exact fun _ => rfl
    · rfl
theorem serve_log {α : Type} (a : α) : ∀ (m : List (Move parrot)) (l),
    Leaves (fun r => r = (a, at' (m.foldl after l)))
      ((m.foldr (fun x k => Prog.ask x fun _ => k) (Prog.ret a : Prog (Move parrot) Move.Reply α)).serve relay.answer (at' l))
  | [], _ => rfl
  | x :: m, l => leaves_bind _ _ (leaves_mono _ (answer_log x l) fun r hr => by
      have := serve_log a m (after l x)
      rw [← hr] at this
      exact this)
theorem pr_zero {O : Type} {RO : O → Type} (E : Env O RO) (p : Prog O RO Prop) (h : Leaves (fun v => ¬ v) p) : E.Pr p = 0 := by
  have := pr_one E (Not <$> p) (leaves_map _ _ h)
  rw [Env.pr_not] at this
  linarith
theorem chance_of {α : Type} (win : Goal parrot α) (m : List (Move parrot)) (a : α) (P : Prop → Prop)
    (h : Leaves P (win a (at' (m.foldl after [.corrupt 3])))) :
    Leaves P (relay.game {3} win fun _ => m.foldr (fun x k => .ask x fun _ => k) (.ret a)) :=
  leaves_bind _ _ (leaves_mono _ (by simpa [Model.play, at'] using serve_log a m [.corrupt 3]) fun r hr => by
    show Leaves P (win r.1 r.2)
    rw [hr]; exact h)
theorem won {α : Type} {win : Goal parrot α} {m a} (h : Leaves id (win a (at' (m.foldl after [.corrupt 3])))) : chance win m a = 1 :=
  pr_one _ _ (chance_of win m a _ h)
theorem lost {α : Type} {win : Goal parrot α} {m a} (h : Leaves Not (win a (at' (m.foldl after [.corrupt 3])))) : chance win m a = 0 :=
  pr_zero _ _ (chance_of win m a _ h)
theorem ret_bind {Q α β : Type} {R : Q → Type} (a : α) (f : α → Prog Q R β) : (Prog.ret a >>= f) = f a := rfl
theorem leaves_pure {Q α : Type} {R : Q → Type} (a : α) (P) : Leaves P (pure a : Prog Q R α) ↔ P a := Iff.rfl
theorem pure_bind' {Q α β : Type} {R : Q → Type} (a : α) (f : α → Prog Q R β) : (pure a >>= f) = f a := rfl

section
variable {τ : Types} {Q : Type} {R : Q → Type} {S : Scheme τ Q R} (pub : τ.Pub) (l : List (Event S))
theorem first_cons (e : Event S) (P : Log S → Prop) :
    (Log.mk pub (e :: l)).first P = ((Log.mk pub l).first P).or (if P ⟨pub, e :: l⟩ then some ⟨pub, e :: l⟩ else none) := by
  simp only [Log.first, Log.moments, List.tails_cons, List.reverse_cons, List.map_append, List.find?_append, List.map_cons,
    List.map_nil, List.find?_cons, List.find?_nil]
  by_cases h : P ⟨pub, e :: l⟩ <;> simp [h]
theorem first_nil (P : Log S → Prop) :
    (Log.mk pub ([] : List (Event S))).first P = if P ⟨pub, []⟩ then some ⟨pub, []⟩ else none := by
  by_cases h : P ⟨pub, []⟩ <;> simp [Log.first, Log.moments, h]
theorem started_step (j : τ.Id) (k : ℕ) x o n (i : τ.Id) (run : ℕ) (t : Command τ) :
    (Log.mk pub (.step j k x o n :: l)).Started i run t ↔ (i = j ∧ run = k ∧ .inl t = x) ∨ (Log.mk pub l).Started i run t := by
  simp only [Log.Started, List.mem_cons, Event.step.injEq]
  constructor
  · rintro ⟨o', n', ⟨rfl, rfl, rfl, -⟩ | h⟩
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨o', n', h⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨o', n', h⟩)
    · exact ⟨o, n, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨o', n', .inr h⟩
theorem started_corrupt (j i : τ.Id) (run : ℕ) (t : Command τ) :
    (Log.mk pub (.corrupt j :: l)).Started i run t ↔ (Log.mk pub l).Started i run t := by simp [Log.Started]
theorem started_nil (i : τ.Id) (run : ℕ) (t : Command τ) : (Log.mk pub ([] : List (Event S))).Started i run t ↔ False := by
  simp [Log.Started]
theorem noted_step (j : τ.Id) (k : ℕ) x o n (i : τ.Id) (run : ℕ) (y : Note τ) :
    (Log.mk pub (.step j k x o n :: l)).Noted i run y ↔ (i = j ∧ run = k ∧ y ∈ n) ∨ (Log.mk pub l).Noted i run y := by
  simp only [Log.Noted, List.mem_cons, Event.step.injEq]
  constructor
  · rintro ⟨x', o', n', ⟨rfl, rfl, rfl, rfl, rfl⟩ | h, hy⟩
    · exact .inl ⟨rfl, rfl, hy⟩
    · exact .inr ⟨x', o', n', h, hy⟩
  · rintro (⟨rfl, rfl, hy⟩ | ⟨x', o', n', h, hy⟩)
    · exact ⟨x, o, n, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩, hy⟩
    · exact ⟨x', o', n', .inr h, hy⟩
theorem noted_corrupt (j i : τ.Id) (run : ℕ) (y : Note τ) :
    (Log.mk pub (.corrupt j :: l)).Noted i run y ↔ (Log.mk pub l).Noted i run y := by simp [Log.Noted]
theorem noted_nil (i : τ.Id) (run : ℕ) (y : Note τ) : (Log.mk pub ([] : List (Event S))).Noted i run y ↔ False := by
  simp [Log.Noted]
end
theorem party (w : Log parrot) (c : ℕ) (P : ℕ → Prop) : w.Party c P ↔ P c := ⟨fun ⟨_, a, b⟩ => by cases a; exact b, fun h => ⟨c, rfl, h⟩⟩
theorem signed_eq (w : Log parrot) (p r) : w.signed p r = .ret (.signature (r.share.key, r.msg) ∈ w.notes p.i p.run) := by
  have : ∀ f : Note toy → Prog Empty (fun _ => Unit) Prop, (∀ y, f y = pure (y = .signature (r.share.key, r.msg))) →
      ((w.notes p.i p.run).mapM f >>= fun ok => pure (∃ v ∈ ok, v)) = .ret (.signature (r.share.key, r.msg) ∈ w.notes p.i p.run) := fun f h => by
    rw [funext h, List.mapM_pure]; exact congrArg Prog.ret (propext ⟨fun ⟨_, a, b⟩ => by
      obtain ⟨y, c, rfl⟩ := List.mem_map.1 a; exact b ▸ c, fun c => ⟨_, List.mem_map.2 ⟨_, c, rfl⟩, rfl⟩⟩)
  exact this _ fun y => by cases y <;> simp
/-- With no command to move it, a key is protected if it was born and its committee is fit. -/
theorem protects_iff {w : Log parrot} {h : Holding toy} (hw : ∀ i run new aux, ¬ w.Started i run (.reshare h new aux)) :
    relay.Protects w false h ↔ w.Born h ∧ relay.Fit w h := ⟨fun p => ⟨p.1, p.2 _ .first⟩,
  fun p => protects_of relay w p.1 p.2 (not_agreed_of_fit relay w (fun _ _ h => h.1) p.2 hw _)⟩
theorem line_refl (w : Log parrot) (s h) : relay.Line w s h h := .first
theorem line_ne {w : Log parrot} {s} {h h' : Holding toy} (e : h'.key ≠ h.key) : ¬ relay.Line w s h h' := fun l => e (by
  clear e
  induction l with
  | first => rfl
  | next _ _ _ _ ih => exact ih)
theorem leaves_ret' {Q α : Type} {R : Q → Type} (a : α) (P) : Leaves P (.ret a : Prog Q R α) ↔ P a := Iff.rfl
theorem bears (c B) : relay.tolerates c B ↔ #B < c.T ∧ #B ≤ c.T - 1 := Iff.rfl
theorem fixedly : ¬ relay.mobile := id
end Common.Threshold.Sessions
