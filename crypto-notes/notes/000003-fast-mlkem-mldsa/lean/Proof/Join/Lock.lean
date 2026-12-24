import Proof.Join.Defs
/-! # Two runs with equal traces make the same calls -/
namespace PQ.Join
open NistP.Edge Top

variable {P Q : Program} {X X' : Outside} {Λ Λ' : Leak} {S : String → Bool}

theorem mono (h : ∀ f a m r, X f a m = some r → X' f a m = some r ∧ Λ' f a m = Λ f a m) {t v m e v' m' l}
    (D : Ev P X Λ t v m e v' m' l) : Ev P X' Λ' t v m e v' m' l := by
  induction D with
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | consJump _ a => exact .consJump a
  | op o _ e a => exact .op o a e
  | opJump o _ a => exact .opJump o a
  | seq _ _ a b => exact .seq a b
  | ite _ t _ a b => exact .ite a t b
  | scope _ x _ a b => exact .scope a x b
  | jump c _ a => exact .jump c a
  | leave _ j e a => exact .leave a j e
  | leaveNext _ g _ e a b => exact .leaveNext a g b e
  | again _ g _ _ a b c => exact .again a g b c
  | call _ c _ u _ a b d => exact .call a c b u d
  | callJump _ _ a b => exact .callJump a b
  | outside f x => exact (h _ _ _ _ x).2 ▸ .outside f (h _ _ _ _ x).1
  | inside f n k _ r a => exact .inside f n k a r

/-! ## Single operations -/

def number : Jump → Nat
  | .brk => 0
  | .cont => 1
  | .ret _ => 2

/-- How a task ends: 0 with values, 1 to 3 by a jump. -/
def sort {α : Type} : Except Jump α → Nat
  | .ok _ => 0
  | .error j => number j + 1

@[simp] theorem sort_map {α β : Type} (f : α → β) (e : Except Jump α) : sort (e.map f) = sort e := by cases e <;> rfl
@[simp] theorem sort_outlive (b : Nat) (e : End) : sort (e.outlive b) = sort e := by rcases e with (_ | _ | _) | _ <;> rfl
theorem sort_lt {α : Type} (e : Except Jump α) : sort e < 4 := by rcases e with (_ | _ | _) | _ <;> simp [sort, number]

theorem Keeps.refl (m : Mem) : Keeps m m := fun _ _ => rfl
theorem Keeps.size {m m' : Mem} (h : Keeps m m') : m.size ≤ m'.size := Nat.le_of_not_lt fun k => by
  have := h _ k
  simp [form, k] at this
theorem Keeps.trans {a b c : Mem} (h : Keeps a b) (k : Keeps b c) : Keeps a c :=
  fun x hx => (k x (Nat.lt_of_lt_of_le hx h.size)).trans (h x hx)
theorem Keeps.push (m : Mem) (x : Block) : Keeps m (m.push x) := fun _ h => form_push x h
theorem Keeps.shrink {m m' : Mem} (h : Keeps m m') : Keeps m (m'.shrink m.size) := fun b k => by rw [← h b k, form, form, shrink_get k]

/-- `x` keeps the blocks, adds n events, none of them a branch or call, and ends in the way k. -/
def Effect {α : Type} (n k : Nat) (x : M α) : Prop := ∀ s r, x s = some r →
  Keeps s.mem r.2.mem ∧ sort r.1 = k ∧ ∃ l, r.2.seen = l ++ s.seen ∧ l.length = n ∧ l.countP mark = 0

theorem Effect.bind {α β : Type} {x : M α} {f : α → M β} {n n' k} (hx : Effect n 0 x) (hf : ∀ a, Effect n' k (f a)) :
    Effect (n' + n) k (x >>= f) := fun s r e => by
  rcases bind_some e with ⟨j, e, -⟩ | ⟨a, v, m, t, e1, e2⟩
  · cases (hx _ _ e).2.1
  obtain ⟨k1, -, l1, s1, n1, c1⟩ := hx _ _ e1
  obtain ⟨k2, o, l2, s2, n2, c2⟩ := hf a _ _ e2
  exact ⟨k1.trans k2, o, l2 ++ l1, by rw [s2, List.append_assoc, ← s1], by simp [n1, n2], by simp [c1, c2]⟩

theorem Effect.first {α β : Type} {x : M α} {f : α → M β} {n k} (hx : Effect 0 0 x) (hf : ∀ a, Effect n k (f a)) : Effect n k (x >>= f) :=
  hx.bind hf
theorem Effect.last {α β : Type} {x : M α} {f : α → M β} {n} (hx : Effect n 0 x) (hf : ∀ a, Effect 0 0 (f a)) : Effect n 0 (x >>= f) :=
  Nat.zero_add n ▸ hx.bind hf

theorem Effect.act {α : Type} {f : State → Option (α × State)} (h : ∀ s r, f s = some r → Keeps s.mem r.2.mem ∧ r.2.seen = s.seen) :
    Effect 0 0 (act f) := fun s r e => by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨(h s x hx).1, rfl, [], (h s x hx).2, rfl, rfl⟩

theorem Effect.pure {α : Type} (a : α) : Effect 0 0 (pure a : M α) := fun _ _ e => by cases e; exact ⟨.refl _, rfl, [], rfl, rfl, rfl⟩
theorem Effect.throw {α : Type} (j : Jump) : Effect 0 (number j + 1) (throw j : M α) := fun _ _ e => by
  cases e; exact ⟨.refl _, rfl, [], rfl, rfl, rfl⟩
theorem Effect.stuck {α : Type} {n k} : Effect n k (stuck : M α) := fun _ _ e => by cases e
theorem Effect.must {α : Type} (o : Option α) : Effect 0 0 (must o) := .act fun _ _ e => by cases o <;> cases e; exact ⟨.refl _, rfl⟩
theorem Effect.look {α : Type} (f : Mem → α) : Effect 0 0 (look f) := .act fun _ _ e => by cases e; exact ⟨.refl _, rfl⟩
theorem Effect.need (c : Mem → Bool) : Effect 0 0 (need c) := .act fun _ _ e => by split at e <;> cases e; exact ⟨.refl _, rfl⟩
theorem Effect.assign (x w) : Effect 0 0 (assign x w) := .act fun _ _ e => by split at e <;> cases e; exact ⟨.refl _, rfl⟩
theorem Effect.birth (n a) : Effect 0 0 (birth n a) := .act fun _ _ e => by cases e; exact ⟨.push _ _, rfl⟩
theorem Effect.see {l : List Event} (h : l.countP mark = 0) : Effect l.length 0 (see l) := fun _ _ e => by
  cases e; exact ⟨.refl _, rfl, l.reverse, rfl, by simp, by simpa using h⟩
theorem Effect.fetch (p n al) : Effect 1 0 (fetch p n al) := .first (.need _) fun _ => .last (.see (l := [_]) rfl) fun _ => .look _
theorem Effect.put (p l al) : Effect 1 0 (put p l al) := .first (.need _) fun _ => .last (.see (l := [_]) rfl) fun _ =>
  .act fun _ _ e => by cases e; exact ⟨fun _ _ => Mem.shape_write .., rfl⟩

def own : Code → Nat × Nat
  | .brk => (0, 1)
  | .cont => (0, 2)
  | .ret _ => (0, 3)
  | .load .. | .alloca _ | .store .. | .fill .. => (1, 0)
  | .copy .. => (2, 0)
  | .bin o .. => ((o.shows 0 0 0).length, 0)
  | _ => (0, 0)

theorem effect (c : Code) (x : List Val) : Effect (own c).1 (own c).2 (action c x) := by
  unfold action
  split
  case h_4 => exact .first (.look _) fun _ => .first (.must _) fun _ => .pure _
  case h_5 => exact .act fun _ _ e => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨.refl _, rfl⟩
  case h_6 | h_7 | h_8 => exact .throw _
  case h_9 => exact .first (.assign _ _) fun _ => .pure _
  case h_11 => exact .last (.fetch _ _ _) fun _ => .must _
  case h_12 => exact .last (.see (l := [_]) rfl) fun _ => .birth _ _
  case h_13 o _ _ _ a b => exact .first (.must _) fun r => .last (by cases o <;> exact .see (l := Op.shows _ a b r) rfl) fun _ => .pure _
  case h_14 | h_15 | h_19 => dsimp -failIfUnchanged only; split <;> first | exact .pure _ | exact .stuck
  case h_16 => exact .first (.must _) fun _ => .last (.put _ _ _) fun _ => .pure _
  case h_17 =>
    split
    · exact .bind (n := 1) (n' := 1) (.fetch _ _ _) fun _ => .last (.put _ _ _) fun _ => .pure _
    · exact .stuck
  case h_18 => exact .last (.put _ _ _) fun _ => .pure _
  case h_20 => exact .stuck
  all_goals exact .pure _

theorem keeps (h : Shaped X) {t v m e v' m' l} (D : Ev P X Λ t v m e v' m' l) : Keeps m m' := by
  induction D with
  | nil => exact .refl _
  | consJump _ a | opJump _ _ a | jump _ _ a | leave _ _ _ a => exact a
  | cons _ _ a b | seq _ _ a b | ite _ _ _ a b | leaveNext _ _ _ _ a b | callJump _ _ a b => exact a.trans b
  | op _ _ e a => exact a.trans (effect _ _ _ _ e).1
  | scope _ _ _ a b => exact a.trans ((Keeps.push _ _).trans b).shrink
  | again _ _ _ _ a b c | call _ _ _ _ _ a b c => exact a.trans (b.trans c)
  | outside _ x => exact fun b _ => h _ _ _ _ x b
  | inside _ _ _ _ _ a => exact a.shrink

/-! ## The events before the first branch or call -/

def lead (l : List Event) : Nat := (l.reverse.takeWhile (!mark ·)).length

theorem lead_free {l : List Event} (h : l.countP mark = 0) (k : List Event) : lead (k ++ l) = l.length + lead k := by
  rw [lead, List.reverse_append, List.takeWhile_append_of_pos (by simpa using h)]; simp [lead]

theorem lead_mark {e : Event} (h : mark e = true) (k : List Event) : lead (k ++ [e]) = 0 := by simp [lead, h]

def next (a b : Nat × Nat) : Nat × Nat := if a.2 = 0 then (a.1 + b.1, b.2) else a

/-- The number of events before the first branch or call (4) or the end (0 to 3); 5 if there is neither. With `true`, for a list of arguments. -/
def head : Bool → Code → Nat × Nat
  | true, .arg a r => next (head false a) (head true r)
  | true, _ => (0, 0)
  | false, .seq a b => next (head false a) (head false b)
  | false, .ite c _ _ => next (head false c) (0, 4)
  | false, .scope _ n _ b => next (head false n) (next (1, 0) (head false b))
  | false, .call f a => next (head false f) (next (head true a) (0, 4))
  | false, .loop b n =>
    let x := next ((head false b).1, if (head false b).2 = 2 then 0 else (head false b).2) (head false n)
    (x.1, if x.2 = 0 then 5 else if x.2 = 1 then 0 else x.2)
  | false, c@(.set _ a) | false, c@(.cast _ _ a) | false, c@(.load _ a)
  | false, c@(.alloca a) | false, c@(.ret a) => next (next (head false a) (0, 0)) (own c)
  | false, c@(.bin _ _ a b) | false, c@(.step _ _ a b) | false, c@(.narrow a b) | false, c@(.store _ a b) =>
    next (next (head false a) (next (head false b) (0, 0))) (own c)
  | false, c@(.copy _ a b d) | false, c@(.fill a b d) => next (next (head false a) (next (head false b) (next (head false d) (0, 0)))) (own c)
  | false, c@(.apart a b d e) => next (next (head false a) (next (head false b) (next (head false d) (next (head false e) (0, 0))))) (own c)
  | false, c => next (0, 0) (own c)

def start : Task → Nat × Nat
  | .code c => head false c
  | .list l => l.foldr (fun c => next (head false c)) (0, 0)
  | .call .. => (0, 4)

theorem head_op {c a} (h : operands c = some a) : head false c = next (start (.list a)) (own c) := by cases c <;> cases h <;> rfl

theorem head_args (c : Code) : head true c = start (.list (arguments c)) := by
  induction c with
  | arg a r _ ih => exact congrArg (next _) ih
  | _ => rfl

def Says (h : Nat × Nat) (s : Nat) (l : List Event) : Prop :=
  h.2 = 4 ∧ (∀ k, lead (k ++ l) = h.1) ∨ h.2 = s ∧ s < 4 ∧ ∀ k, lead (k ++ l) = h.1 + lead k

theorem Says.next {a b s l₁ l₂} (h : Says a 0 l₁) (k : Says b s l₂) : Says (next a b) s (l₂ ++ l₁) := by
  unfold Says Join.next at *
  simp only [← List.append_assoc]
  rcases h with ⟨e, h⟩ | ⟨e, -, h⟩ <;> simp only [e, h, reduceCtorEq, ite_true, ite_false, true_and, implies_true, true_or]
  rcases k with ⟨e, k⟩ | ⟨e, t, k⟩ <;> simp [*, Nat.add_assoc]

theorem Says.stop {a b s l} (h : Says a (s + 1) l) : Says (Join.next a b) (s + 1) l := by
  have : a.2 ≠ 0 := by rcases h with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  simpa only [Join.next, this, ite_false] using h

theorem Says.mark {s e} (h : mark e = true) (l : List Event) : Says (0, 4) s (l ++ [e]) :=
  .inl ⟨rfl, fun k => by rw [← List.append_assoc, lead_mark h]⟩

theorem Says.free {s} {l : List Event} (t : s < 4) (h : l.countP Join.mark = 0) : Says (l.length, s) s l := .inr ⟨rfl, t, lead_free h⟩

theorem Says.to {a s s' l} {f : Nat → Nat} (h : Says a s l) (e : f s = s') (t : s' < 4) (k : f 4 = 4) : Says (a.1, f a.2) s' l :=
  h.imp (fun ⟨x, y⟩ => ⟨x ▸ k, y⟩) fun ⟨x, _, y⟩ => ⟨x ▸ e, t, y⟩

theorem Says.again {a s l l'} (h : Says a 0 l) (k : Says (a.1, if a.2 = 0 then 5 else if a.2 = 1 then 0 else a.2) s l') :
    Says (a.1, if a.2 = 0 then 5 else if a.2 = 1 then 0 else a.2) s (l' ++ l) := by
  rcases h with ⟨e, h⟩ | ⟨e, -⟩
  · exact .inl ⟨by simp [e], fun k => by rw [← List.append_assoc]; exact h _⟩
  · simp only [Says, e, ite_true] at k; omega

theorem goes {e : End} (h : e.isOk ∨ e = .error .cont) : (if sort e = 2 then 0 else sort e) = 0 := by
  rcases e with (_ | _ | _) | _ <;> simp_all [sort, number, Except.isOk, Except.toBool]

theorem leaves {e e' : End} (h : e.leaves = some e') : sort e ≠ 0 ∧ sort e' = if sort e = 1 then 0 else sort e := by
  rcases e with (_ | _ | _) | _ <;> cases h <;> exact ⟨nofun, rfl⟩

theorem says {t v m e v' m' l} (D : Ev P X Λ t v m e v' m' l) : Says (start t) (sort e) l := by
  have body {a s l} (h : Says a s l) {s'} (e : (if s = 2 then 0 else s) = s') (t : s' < 4) :=
    h.to (f := fun n => if n = 2 then 0 else n) e t rfl
  have out {a l} {e e' : End} (h : Says a (sort e) l) (k : e.leaves = some e') :=
    h.to (f := fun n => if n = 0 then 5 else if n = 1 then 0 else n) (s' := sort e') (by simp only [(leaves k).1, (leaves k).2, ite_false]) (sort_lt _) rfl
  induction D with
  | nil => exact .free (l := []) (by decide) rfl
  | cons _ _ a b => rw [sort_map]; exact a.next b
  | consJump _ a => exact a.stop
  | op o _ e a =>
    obtain ⟨-, s, l, rfl, n, c⟩ := effect _ _ _ _ e
    rw [start, head_op o, sort_map, List.append_nil]
    exact a.next (.inr ⟨s.symm, sort_lt _, n ▸ lead_free c⟩)
  | opJump o _ a => rw [start, head_op o]; exact a.stop
  | seq _ _ a b => exact a.next b
  | ite _ _ _ a => simpa [start, head] using a.next (.mark (e := .turn _) rfl _)
  | scope _ _ _ a b => simpa [start, head] using a.next ((Says.free (l := [.word _]) (by decide) rfl).next b)
  | jump c _ a => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact a.stop
  | @leave _ _ _ _ j _ _ _ _ _ c k a =>
    refine out (e := .error j) (Says.stop (body a ?_ (sort_lt (.error j : End)))) k
    cases j <;> simp_all [sort, number]
  | leaveNext _ g _ k a b => exact out ((body a (goes g) (by decide)).next b) k
  | again _ g _ _ a b c =>
    exact ((body a (goes g) (by decide)).next b).again c
  | call _ _ _ _ _ a b c =>
    rw [← List.append_assoc]
    exact a.next (Says.next (head_args _ ▸ b) c)
  | callJump _ _ a b => exact a.next (Says.stop (head_args _ ▸ b))
  | outside | inside => exact .mark rfl _

theorem lead_eq {t₁ t₂ v₁ m₁ e₁ v₁' m₁' l₁ v₂ m₂ e₂ v₂' m₂' l₂ k₁ k₂} (D₁ : Ev P X Λ t₁ v₁ m₁ e₁ v₁' m₁' l₁)
    (D₂ : Ev P X Λ t₂ v₂ m₂ e₂ v₂' m₂' l₂) (h : sort e₁ = sort e₂ → lead k₁ = lead k₂) (t : start t₁ = start t₂ := by rfl) :
    lead (k₁ ++ l₁) = lead (k₂ ++ l₂) := by
  rcases says D₁ with ⟨a, b⟩ | ⟨a, c, b⟩ <;> rcases t ▸ says D₂ with ⟨a', b'⟩ | ⟨a', c', b'⟩ <;> rw [b, b'] <;> omega

/-! ## Two runs -/

theorem mark_dim (e : Event) : mark (dim S e) = mark e := by cases e <;> rfl

theorem bare_of_dim {l₁ l₂ : List Event} (h : l₁.map (dim S) = l₂.map (dim S)) : l₁.map bare = l₂.map bare := by
  have e : bare ∘ dim S = bare := funext fun e => by cases e <;> rfl
  rw [← e, ← List.map_map, h, List.map_map]

theorem split {k₁ k₂ l₁ l₂ : List Event} (h : (k₁ ++ l₁).map (dim S) = (k₂ ++ l₂).map (dim S)) (n : l₁.length = l₂.length) :
    k₁.map (dim S) = k₂.map (dim S) ∧ l₁.map (dim S) = l₂.map (dim S) :=
  List.append_inj' (by simpa only [List.map_append] using h) (by simpa using n)

/-- What follows the leakage of a call begins where the counts of events say. -/
theorem parse {k₁ k₂ l₁ l₂ : List Event} (h : (k₁ ++ l₁).map (dim S) = (k₂ ++ l₂).map (dim S)) (c : l₁.countP mark = l₂.countP mark)
    (e : lead k₁ = lead k₂) : l₁.length = l₂.length := by
  have ld (k : List Event) : lead (k.map (dim S)) = lead k := by
    simp only [lead, ← List.map_reverse, List.takeWhile_map, List.length_map, Function.comp_def, mark_dim]
  have ct (k : List Event) : (k.map (dim S)).countP mark = k.countP mark := by simp only [List.countP_map, Function.comp_def, mark_dim]
  rw [← ld k₁, ← ld k₂] at e
  rw [← ct l₁, ← ct l₂] at c
  rw [← List.length_map (dim S), ← List.length_map (as := l₂) (dim S)]
  rw [List.map_append, List.map_append, List.append_eq_append_iff] at h
  rcases h with ⟨d, a, b⟩ | ⟨d, a, b⟩ <;> rw [b, List.countP_append] at c <;> rw [a, lead_free (by omega)] at e <;>
    rw [b, List.length_append] <;> omega

theorem call_last {f a v m e v' m' l} (D : Ev P X Λ (.call f a) v m e v' m' l) : ∃ l₀ b, l = l₀ ++ [.call f b] := by
  cases D <;> exact ⟨_, _, rfl⟩

theorem dim_call {k₁ k₂ : List Event} {f g a b} (h : (k₁ ++ [Event.call f a]).map (dim S) = (k₂ ++ [Event.call g b]).map (dim S)) :
    f = g ∧ (S f = false → a = b) := by
  have := (split h rfl).2
  simp only [List.map, dim, List.cons.injEq, Event.call.injEq, and_true] at this
  obtain ⟨rfl, e⟩ := this
  exact ⟨rfl, fun s => by simpa [s] using e⟩

theorem ok_error {α β : Type} {x : α} {j} {p : Prop} (h : sort (.ok x) = sort (.error j : Except Jump β)) : p := nomatch h
theorem error_ok {α β : Type} {x : α} {j} {p : Prop} (h : sort (.error j : Except Jump β) = sort (.ok x)) : p := nomatch h

theorem stays {j} {e : End} {p : Prop} (c : j ≠ .cont) (g : e.isOk ∨ e = .error .cont) (h : sort (.error j : End) = sort e) : p := by
  have := goes g
  rw [← h] at this
  cases j <;> first | exact (c rfl).elim | cases this

theorem middle (k l : List Event) (e r) : k ++ (l ++ e :: r) = k ++ l ++ [e] ++ r := by simp

theorem leaves_eq {a b x y : End} (h : a.leaves = some x) (k : b.leaves = some y) (e : sort a = sort b) : sort x = sort y := by
  rw [(leaves h).2, (leaves k).2, e]

def Task.with (a : List Val) : Task → Task
  | .call f _ => .call f a
  | t => t

theorem lockstep {J : Mem → Mem → Prop} {n : String → Nat} (hX : Shaped X)
    (hJ : ∀ m₁ m₂ m₁' m₂', J m₁ m₂ → Keeps m₁ m₁' → Keeps m₂ m₂' → J m₁' m₂')
    (hn : ∀ f a m r, X f a m = some r → (Λ f a m).countP mark = n f)
    (H : ∀ f a₁ m₁ r₁ a₂ m₂ r₂, X f a₁ m₁ = some r₁ → X f a₂ m₂ = some r₂ → J m₁ m₂ → (S f = false → a₁ = a₂) →
      (Λ f a₁ m₁).map (dim S) = (Λ f a₂ m₂).map (dim S) →
      X' f a₁ m₁ = some r₁ ∧ X' f a₂ m₂ = some r₂ ∧ (Λ' f a₁ m₁).map bare = (Λ' f a₂ m₂).map bare)
    {t v₁ m₁ e₁ v₁' m₁' l₁} (D : Ev P X Λ t v₁ m₁ e₁ v₁' m₁' l₁) : ∀ a₂ {v₂ m₂ e₂ v₂' m₂' l₂}, Ev P X Λ (Task.with a₂ t) v₂ m₂ e₂ v₂' m₂' l₂ →
      ∀ k₁ k₂, (k₁ ++ l₁).map (dim S) = (k₂ ++ l₂).map (dim S) → (sort e₁ = sort e₂ → lead k₁ = lead k₂) → J m₁ m₂ →
      sort e₁ = sort e₂ ∧ k₁.map (dim S) = k₂.map (dim S) ∧ ∃ c₁ c₂, Ev P X' Λ' t v₁ m₁ e₁ v₁' m₁' c₁ ∧
        Ev P X' Λ' (Task.with a₂ t) v₂ m₂ e₂ v₂' m₂' c₂ ∧ c₁.map bare = c₂.map bare := by
  have on {t t' v m e v' m' l w n d w' n' k} (j : J m n) (a : Ev P X Λ t v m e v' m' l) (b : Ev P X Λ t' w n d w' n' k) : J m' n' :=
    hJ _ _ _ _ j (keeps hX a) (keeps hX b)
  induction D with
  | nil => intro _ _ _ _ _ _ _ E k₁ k₂ h _ _; cases E; exact ⟨rfl, by simpa using h, _, _, .nil, .nil, rfl⟩
  | cons A B i1 i2 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; cases E with
    | cons a b =>
      simp only [sort_map, ← List.append_assoc] at h hl ⊢
      obtain ⟨-, h, _, _, x1, y1, z1⟩ := i1 [] a _ _ h (fun _ => lead_eq B b hl) j
      obtain ⟨s, h, _, _, x2, y2, z2⟩ := i2 [] b _ _ h hl (on j A a)
      exact ⟨s, h, _, _, .cons x1 x2, .cons y1 y2, by simp [z1, z2]⟩
    | consJump a => exact ok_error (i1 [] a _ _ (List.append_assoc .. ▸ h) ok_error j).1
  | consJump _ i1 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; cases E with
    | cons a b => exact error_ok (i1 [] a _ _ (List.append_assoc .. ▸ h) error_ok j).1
    | consJump a => obtain ⟨s, h, _, _, x, y, z⟩ := i1 [] a _ _ h hl j; exact ⟨s, h, _, _, .consJump x, .consJump y, z⟩
  | op o _ e i1 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; cases E with
    | op o' a e' =>
      cases o.symm.trans o'
      obtain ⟨-, s, l, rfl, n, c⟩ := effect _ _ _ _ e
      obtain ⟨-, s', l', rfl, n', c'⟩ := effect _ _ _ _ e'
      simp only [sort_map, ← List.append_assoc, List.append_nil] at h hl e e' ⊢
      obtain ⟨-, h, _, _, x, y, z⟩ := i1 [] a _ _ h (fun _ => by rw [lead_free c, lead_free c', n, n', hl (s.trans s'.symm)]) j
      obtain ⟨h, k⟩ := split h (n.trans n'.symm)
      exact ⟨s.trans s'.symm, h, _, _, .op o x e, .op o y e', by simp [z, bare_of_dim k]⟩
    | opJump o' a => cases o.symm.trans o'; exact ok_error (i1 [] a _ _ (List.append_assoc .. ▸ h) ok_error j).1
    | jump c => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases o
    | _ => cases o
  | opJump o _ i1 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; cases E with
    | op o' a e' => cases o.symm.trans o'; exact error_ok (i1 [] a _ _ (List.append_assoc .. ▸ h) error_ok j).1
    | opJump o' a =>
      cases o.symm.trans o'; obtain ⟨s, h, _, _, x, y, z⟩ := i1 [] a _ _ h hl j; exact ⟨s, h, _, _, .opJump o x, .opJump o y, z⟩
    | jump c => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases o
    | _ => cases o
  | seq A B i1 i2 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; cases E with
    | seq a b =>
      simp only [← List.append_assoc] at h
      obtain ⟨-, h, _, _, x1, y1, z1⟩ := i1 [] a _ _ h (fun _ => lead_eq B b hl) j
      obtain ⟨s, h, _, _, x2, y2, z2⟩ := i2 [] b _ _ h hl (on j A a)
      exact ⟨s, h, _, _, .seq x1 x2, .seq y1 y2, by simp [z1, z2]⟩
    | op o | opJump o => cases o
    | jump c a =>
      rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
      exact ok_error (i1 [] a _ _ (List.append_assoc .. ▸ h) ok_error j).1
  | ite A t B i1 i2 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; cases E with
    | ite a t' b =>
      rw [middle, middle] at h
      obtain ⟨-, h, _, _, x1, y1, z1⟩ := i1 [] a _ _ h (fun _ => by rw [lead_mark rfl, lead_mark rfl]) j
      cases (split h rfl).2
      replace h := (split h rfl).1
      obtain ⟨s, h, _, _, x2, y2, z2⟩ := i2 [] b _ _ h hl (on j A a)
      exact ⟨s, h, _, _, .ite x1 t x2, .ite y1 t' y2, by simp [z1, z2]⟩
    | op o | opJump o => cases o
    | jump c a =>
      rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
      rw [middle] at h
      exact ok_error (i1 [] a _ _ h ok_error j).1
  | scope A t B i1 i2 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; cases E with
    | scope a t' b =>
      rw [middle, middle] at h
      simp only [sort_outlive] at hl ⊢
      obtain ⟨-, h, _, _, x1, y1, z1⟩ := i1 [] a _ _ h (fun _ => by rw [lead_free (l := [.word _]) rfl, lead_free (l := [.word _]) rfl, lead_eq B b hl]; rfl) j
      cases (split h rfl).2
      replace h := (split h rfl).1
      obtain ⟨s, h, _, _, x2, y2, z2⟩ := i2 [] b _ _ h hl (hJ _ _ _ _ (on j A a) (.push _ _) (.push _ _))
      exact ⟨s, h, _, _, .scope x1 t x2, .scope y1 t' y2, by simp [z1, z2]⟩
    | op o | opJump o => cases o
    | jump c a =>
      rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
      rw [middle] at h
      exact ok_error (i1 [] a _ _ h ok_error j).1
  | jump c _ i1 =>
    intro _ _ _ _ _ _ _ E k₁ k₂ h hl j
    have c' := c
    cases E with
    | op o | opJump o => rcases c' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases o
    | jump d a =>
      rcases c' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases d with ⟨_, d⟩ | ⟨_, _, d⟩ | ⟨_, _, _, d⟩ | ⟨_, d⟩ <;> cases d <;>
        exact let ⟨s, h, _, _, x, y, z⟩ := i1 [] a _ _ h hl j; ⟨s, h, _, _, .jump c x, .jump c y, z⟩
    | leave | leaveNext | again => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
    | seq a | callJump a | ite a | scope a | call a =>
      first | rw [middle] at h | simp only [← List.append_assoc] at h
      rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
      exact error_ok (i1 [] a _ _ h error_ok j).1
  | leave _ c e i1 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; cases E with
    | leave a c' e' =>
      obtain ⟨s, h, _, _, x, y, z⟩ := i1 [] a _ _ h (fun s => hl (leaves_eq e e' s)) j
      exact ⟨leaves_eq e e' s, h, _, _, .leave x c e, .leave y c' e', z⟩
    | leaveNext a g | again a g => simp only [← List.append_assoc] at h; exact stays c g (i1 [] a _ _ h (stays c g) j).1
    | op o | opJump o => cases o
    | jump c => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | leaveNext A g B e i1 i2 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; cases E with
    | leave a c => exact stays c g (i1 [] a _ _ (List.append_assoc .. ▸ h) (fun s => stays c g s.symm) j).1.symm
    | leaveNext a g' b e' =>
      simp only [← List.append_assoc] at h
      have hl' s := hl (leaves_eq e e' s)
      obtain ⟨-, h, _, _, x1, y1, z1⟩ := i1 [] a _ _ h (fun _ => lead_eq B b hl') j
      obtain ⟨s, h, _, _, x2, y2, z2⟩ := i2 [] b _ _ h hl' (on j A a)
      exact ⟨leaves_eq e e' s, h, _, _, .leaveNext x1 g x2 e, .leaveNext y1 g' y2 e', by simp [z1, z2]⟩
    | again a _ b =>
      simp only [← List.append_assoc] at h
      obtain ⟨-, h, -⟩ := i1 [] a _ _ h (fun _ => lead_eq B b fun s => ((leaves e).1 s).elim) j
      exact ((leaves e).1 (i2 [] b _ _ h (fun s => ((leaves e).1 s).elim) (on j A a)).1).elim
    | op o | opJump o => cases o
    | jump c => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | again A g B C i1 i2 i3 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; simp only [← List.append_assoc] at h; cases E with
    | leave a c => exact stays c g (i1 [] a _ _ h (fun s => stays c g s.symm) j).1.symm
    | leaveNext a _ b e =>
      simp only [← List.append_assoc] at h
      obtain ⟨-, h, -⟩ := i1 [] a _ _ h (fun _ => lead_eq B b fun s => ((leaves e).1 s.symm).elim) j
      exact ((leaves e).1 (i2 [] b _ _ h (fun s => ((leaves e).1 s.symm).elim) (on j A a)).1.symm).elim
    | again a g' b c =>
      simp only [← List.append_assoc] at h
      obtain ⟨-, h, _, _, x1, y1, z1⟩ := i1 [] a _ _ h (fun _ => lead_eq B b fun _ => lead_eq C c hl) j
      obtain ⟨-, h, _, _, x2, y2, z2⟩ := i2 [] b _ _ h (fun _ => lead_eq C c hl) (on j A a)
      obtain ⟨s, h, _, _, x3, y3, z3⟩ := i3 [] c _ _ h hl (on (on j A a) B b)
      exact ⟨s, h, _, _, .again x1 g x2 x3, .again y1 g' y2 y3, by simp [z1, z2, z3]⟩
    | op o | opJump o => cases o
    | jump c => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | call A w B u C i1 i2 i3 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; simp only [← List.append_assoc] at h; cases E with
    | call a _ b u' c =>
      simp only [← List.append_assoc] at h
      obtain ⟨-, h, _, _, x1, y1, z1⟩ := i1 [] a _ _ h (fun _ => lead_eq B b fun _ => lead_eq C c hl) j
      obtain ⟨-, h, _, _, x2, y2, z2⟩ := i2 [] b _ _ h (fun _ => lead_eq C c hl) (on j A a)
      obtain ⟨_, _, e⟩ := call_last C
      obtain ⟨_, _, e'⟩ := call_last c
      cases (dim_call (S := S) (by simpa only [e, e', ← List.append_assoc] using h)).1
      obtain ⟨s, h, _, _, x3, y3, z3⟩ := i3 _ c _ _ h hl (on (on j A a) B b)
      exact ⟨s, h, _, _, .call x1 w x2 u x3, .call y1 w y2 u' y3, by simp [z1, z2, z3]⟩
    | callJump a b =>
      simp only [← List.append_assoc] at h
      obtain ⟨-, h, -⟩ := i1 [] a _ _ h (fun _ => lead_eq B b ok_error) j
      exact ok_error (i2 [] b _ _ h ok_error (on j A a)).1
    | op o | opJump o => cases o
    | jump c a =>
      rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
      exact ok_error (i1 [] a _ _ h ok_error j).1
  | callJump A B i1 i2 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; simp only [← List.append_assoc] at h; cases E with
    | call a _ b =>
      simp only [← List.append_assoc] at h
      obtain ⟨-, h, -⟩ := i1 [] a _ _ h (fun _ => lead_eq B b error_ok) j
      exact error_ok (i2 [] b _ _ h error_ok (on j A a)).1
    | callJump a b =>
      simp only [← List.append_assoc] at h
      obtain ⟨-, h, _, _, x1, y1, z1⟩ := i1 [] a _ _ h (fun _ => lead_eq B b hl) j
      obtain ⟨s, h, _, _, x2, y2, z2⟩ := i2 [] b _ _ h hl (on j A a)
      exact ⟨s, h, _, _, .callJump x1 x2, .callJump y1 y2, by simp [z1, z2]⟩
    | op o | opJump o => cases o
    | jump c a =>
      rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
      exact ok_error (i1 [] a _ _ h ok_error j).1
  | outside f x => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; cases E with
    | outside _ x' =>
      simp only [← List.append_assoc] at h
      have e := (split h rfl).1
      obtain ⟨e, k⟩ := split e (parse e ((hn _ _ _ _ x).trans (hn _ _ _ _ x').symm) (hl rfl))
      obtain ⟨y, y', z⟩ := H _ _ _ _ _ _ _ x x' j (dim_call h).2 k
      exact ⟨rfl, e, _, _, .outside f y, .outside f y', by simp [z, bare]⟩
    | inside f' => cases f.symm.trans f'
  | inside f n k _ r i1 => intro _ _ _ _ _ _ _ E k₁ k₂ h hl j; cases E with
    | outside f' => cases f.symm.trans f'
    | inside f' n' _ a r' =>
      cases f.symm.trans f'
      simp only [← List.append_assoc] at h
      obtain ⟨-, h, _, _, x, y, z⟩ := i1 [] a _ _ (split h rfl).1 (fun _ => hl rfl) j
      exact ⟨rfl, h, _, _, .inside f n k x r, .inside f n' k y r', by simp [z]⟩

theorem lock {J : Mem → Mem → Prop} {n : String → Nat} (hX : Shaped X)
    (hJ : ∀ m₁ m₂ m₁' m₂', J m₁ m₂ → Keeps m₁ m₁' → Keeps m₂ m₂' → J m₁' m₂')
    (hn : ∀ f a m r, X f a m = some r → (Λ f a m).countP mark = n f)
    (H : ∀ f a₁ m₁ r₁ a₂ m₂ r₂, X f a₁ m₁ = some r₁ → X f a₂ m₂ = some r₂ → J m₁ m₂ → (S f = false → a₁ = a₂) →
      (Λ f a₁ m₁).map (dim S) = (Λ f a₂ m₂).map (dim S) →
      X' f a₁ m₁ = some r₁ ∧ X' f a₂ m₂ = some r₂ ∧ (Λ' f a₁ m₁).map bare = (Λ' f a₂ m₂).map bare)
    {f a₁ v₁ m₁ e₁ v₁' m₁' l₁ a₂ v₂ m₂ e₂ v₂' m₂' l₂}
    (D₁ : Ev P X Λ (.call f a₁) v₁ m₁ e₁ v₁' m₁' l₁) (D₂ : Ev P X Λ (.call f a₂) v₂ m₂ e₂ v₂' m₂' l₂)
    (j : J m₁ m₂) (h : l₁.map (dim S) = l₂.map (dim S)) :
    ∃ k₁ k₂, Ev P X' Λ' (.call f a₁) v₁ m₁ e₁ v₁' m₁' k₁ ∧ Ev P X' Λ' (.call f a₂) v₂ m₂ e₂ v₂' m₂' k₂ ∧ k₁.map bare = k₂.map bare :=
  (lockstep hX hJ hn H D₁ a₂ D₂ [] [] h (fun _ => rfl) j).2.2

/-! ## Functions of a program as external functions -/

theorem lookup_mem {α : Type} {l : List (String × α)} {f x} (h : l.lookup f = some x) : (f, x) ∈ l := by
  obtain ⟨a, b, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

def Named (N : String → Prop) (c : Code) : Prop := direct c = true ∧ ∀ f, names f c = true → N f

def Task.Named (N : String → Prop) : Task → Prop
  | .code c => Join.Named N c
  | .list l => ∀ c ∈ l, Join.Named N c
  | .call f _ => N f

variable {N : String → Prop}

theorem Named.operands {c a} (h : Named N c) (o : operands c = some a) : ∀ x ∈ a, Named N x := by
  cases c <;> cases o <;> simp only [Named, direct, names, Bool.and_eq_true, Bool.or_eq_true] at h <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Named] <;> grind

theorem Named.two {a b : Code} (d : (direct a && direct b) = true) (n : ∀ f, (names f a || names f b) = true → N f) : Named N a ∧ Named N b := by
  simp only [Named, Bool.and_eq_true, Bool.or_eq_true] at *; grind

theorem Named.arguments {c} (h : Named N c) : ∀ x ∈ arguments c, Named N x := by
  induction c with
  | arg a r _ ih => exact List.forall_mem_cons.2 ((Named.two h.1 h.2).imp_right ih)
  | _ => nofun

theorem Named.ite {c a b} (h : Named N (.ite c a b)) (t : Bool) : Named N c ∧ Named N (if t then a else b) := by
  simp only [Named, direct, names, Bool.and_eq_true, Bool.or_eq_true] at *; cases t <;> grind

theorem Named.call {f a : Code} (h : Named N (.call f a)) : chosen f = true ∧ Named N f ∧ Named N a := by
  simp only [Named, direct, names, Bool.and_eq_true, Bool.or_eq_true] at h ⊢; grind

theorem chosen_named {g} : ∀ {c v m v' m' l}, chosen c = true → Ev P X Λ (.code c) v m (.ok [.fn g]) v' m' l → names g c = true
  | .fn _, _, _, _, _, _, _, D => by cases (D.det (.op rfl .nil rfl)).1; simp [names]
  | .ite _ a b, _, _, _, _, _, h, D => by
    simp only [chosen, names, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    generalize e : Except.ok [Val.fn g] = r at D
    cases D with
    | op o | opJump o => cases o
    | jump => cases e
    | @ite _ _ _ _ _ _ t _ _ _ _ _ _ _ _ _ D =>
      subst e
      cases t
      · exact .inr (chosen_named h.2 D)
      · exact .inl (.inr (chosen_named h.1 D))

theorem unlinked (hP : ∀ F ∈ P.funcs, direct F.2.body = true ∧ ∀ f, names f F.2.body = true → N f)
    (hf : ∀ f, if S f then P.funcs.lookup f = none else Q.funcs.lookup f = P.funcs.lookup f)
    (hx : ∀ f a m r, N f → S f = false → X f a m = some r → X' f a m = some r ∧ Λ' f a m = Λ f a m)
    (hs : ∀ f a v m e v' m' l, N f → S f = true → Ev Q X Λ (.call f a) v m e v' m' l →
      ∃ r, e = .ok [r] ∧ v' = v ∧ X' f a m = some (r, m') ∧ l = Λ' f a m ++ [.call f []])
    {t v m e v' m' l} (D : Ev Q X Λ t v m e v' m' l) (n : Task.Named N t) :
    ∃ k, Ev P X' Λ' t v m e v' m' k ∧ k.map (dim S) = l.map (dim S) := by
  have out {f a v m e v' m' l} (n : N f) (s : S f = true) (D : Ev Q X Λ (.call f a) v m e v' m' l) :
      ∃ k, Ev P X' Λ' (.call f a) v m e v' m' k ∧ k.map (dim S) = l.map (dim S) := by
    obtain ⟨r, rfl, rfl, x, rfl⟩ := hs _ _ _ _ _ _ _ _ n s D
    exact ⟨_, .outside (by simpa [s] using hf f) x, by simp [dim, s]⟩
  induction D with
  | nil => exact ⟨_, .nil, rfl⟩
  | cons _ _ a b =>
    obtain ⟨_, a, x⟩ := a (n _ (.head _)); obtain ⟨_, b, y⟩ := b fun _ h => n _ (.tail _ h)
    exact ⟨_, .cons a b, by simp [x, y]⟩
  | consJump _ a => obtain ⟨_, a, x⟩ := a (n _ (.head _)); exact ⟨_, .consJump a, x⟩
  | op o _ e a => obtain ⟨_, a, x⟩ := a (Named.operands n o); exact ⟨_, .op o a e, by simp [x]⟩
  | opJump o _ a => obtain ⟨_, a, x⟩ := a (Named.operands n o); exact ⟨_, .opJump o a, x⟩
  | seq _ _ a b =>
    obtain ⟨_, a, x⟩ := a (Named.two n.1 n.2).1; obtain ⟨_, b, y⟩ := b (Named.two n.1 n.2).2
    exact ⟨_, .seq a b, by simp [x, y]⟩
  | ite _ t _ a b =>
    obtain ⟨_, a, x⟩ := a (Named.ite n true).1; obtain ⟨_, b, y⟩ := b (Named.ite n _).2
    exact ⟨_, .ite a t b, by simp [x, y]⟩
  | scope _ t _ a b =>
    obtain ⟨_, a, x⟩ := a (Named.two n.1 n.2).1; obtain ⟨_, b, y⟩ := b (Named.two n.1 n.2).2
    exact ⟨_, .scope a t b, by simp [x, y]⟩
  | jump c _ a =>
    obtain ⟨_, a, x⟩ := a (by
      rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
      · exact (Named.two n.1 n.2).1
      · exact (Named.ite n true).1
      · exact (Named.two n.1 n.2).1
      · exact (Named.call n).2.1)
    exact ⟨_, .jump c a, x⟩
  | leave _ j e a => obtain ⟨_, a, x⟩ := a (Named.two n.1 n.2).1; exact ⟨_, .leave a j e, x⟩
  | leaveNext _ g _ e a b =>
    obtain ⟨_, a, x⟩ := a (Named.two n.1 n.2).1; obtain ⟨_, b, y⟩ := b (Named.two n.1 n.2).2
    exact ⟨_, .leaveNext a g b e, by simp [x, y]⟩
  | again _ g _ _ a b c =>
    obtain ⟨_, a, x⟩ := a (Named.two n.1 n.2).1; obtain ⟨_, b, y⟩ := b (Named.two n.1 n.2).2; obtain ⟨_, c, z⟩ := c n
    exact ⟨_, .again a g b c, by simp [x, y, z]⟩
  | call A w _ u _ a b c =>
    obtain ⟨ch, nf, na⟩ := Named.call n
    obtain ⟨_, a, x⟩ := a nf; obtain ⟨_, b, y⟩ := b na.arguments; obtain ⟨_, c, z⟩ := c (nf.2 _ (chosen_named ch A))
    exact ⟨_, .call a w b u c, by simp [x, y, z]⟩
  | callJump _ _ a b =>
    obtain ⟨_, a, x⟩ := a (Named.call n).2.1; obtain ⟨_, b, y⟩ := b (Named.call n).2.2.arguments
    exact ⟨_, .callJump a b, by simp [x, y]⟩
  | @outside f _ _ _ _ _ e x =>
    cases s : S f
    · exact ⟨_, (hx _ _ _ _ n s x).2 ▸ .outside ((by simpa [s] using hf f : Q.funcs.lookup f = _).symm.trans e) (hx _ _ _ _ n s x).1, rfl⟩
    · exact out n s (.outside e x)
  | @inside f _ _ _ _ _ _ _ _ _ e k w A r a =>
    cases s : S f
    · replace e : P.funcs.lookup f = _ := (by simpa [s] using hf f : Q.funcs.lookup f = _).symm.trans e
      obtain ⟨_, a, x⟩ := a (hP _ (lookup_mem e))
      exact ⟨_, .inside e k w a r, by simp [x]⟩
    · exact out n s (.inside e k w A r)

/-- The functions `S` of `Q` are external to `P`. `N` holds of the functions that `P` names. -/
theorem unlink (hP : ∀ F ∈ P.funcs, direct F.2.body = true ∧ ∀ f, names f F.2.body = true → N f)
    (hf : ∀ f, if S f then P.funcs.lookup f = none else Q.funcs.lookup f = P.funcs.lookup f)
    (hx : ∀ f a m r, N f → S f = false → X f a m = some r → X' f a m = some r ∧ Λ' f a m = Λ f a m)
    (hs : ∀ f a v m e v' m' l, N f → S f = true → Ev Q X Λ (.call f a) v m e v' m' l →
      ∃ r, e = .ok [r] ∧ v' = v ∧ X' f a m = some (r, m') ∧ l = Λ' f a m ++ [.call f []])
    {f a v m e v' m' l} (n : N f) (D : Ev Q X Λ (.call f a) v m e v' m' l) :
    ∃ k, Ev P X' Λ' (.call f a) v m e v' m' k ∧ k.map (dim S) = l.map (dim S) :=
  unlinked hP hf hx hs D n

end PQ.Join
