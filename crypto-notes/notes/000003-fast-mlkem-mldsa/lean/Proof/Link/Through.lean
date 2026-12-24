import Proof.Top.Past
import Proof.Top.SoundCall
import NistP.Edge.Layers
/-! # External calls replaced by calls inside a larger program -/
namespace PQ.Port
open NistP.Edge

def kind {α : Type} : Except Jump α → Nat
  | .ok _ => 0
  | .error .brk => 1
  | .error .cont => 2
  | .error (.ret _) => 3

/-- The number of events of an operation, the number of blocks that it adds, and how it ends. -/
def effect : Code → Nat × Nat × Nat
  | .brk => (0, 0, 1)
  | .cont => (0, 0, 2)
  | .ret _ => (0, 0, 3)
  | .load .. | .store .. | .fill .. => (1, 0, 0)
  | .copy .. => (2, 0, 0)
  | .alloca _ => (1, 1, 0)
  | .bin o .. => ((o.shows 0 0 0).length, 0, 0)
  | _ => (0, 0, 0)

theorem loaded_size {L : Program} {m : Mem} (h : L.Loaded m) {g d} (e : L.data[g]? = some d) : g < m.size := (Array.getElem?_eq_some_iff.1 (h g d e)).1
theorem loaded_write {L : Program} {m : Mem} {p k a} (h : L.Loaded m) (r : m.room p k a = true) (l) : L.Loaded (m.write p l) := fun g d e => by
  have o := ((Mem.room_iff ..).1 r).2
  rw [Mem.getElem?_write, h g d e, Option.map_some, ite_eq_right]
  rintro rfl
  simp [Mem.opened, h _ d e] at o
theorem loaded_push {L : Program} {m : Mem} (h : L.Loaded m) (x) : L.Loaded (m.push x) := fun g d e => by
  rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (loaded_size h e)), h g d e]
theorem loaded_shrink {L : Program} {m n : Mem} (h : L.Loaded m) (k : L.Loaded n) : L.Loaded (n.shrink m.size) := fun g d e => by
  have := loaded_size h e
  have := loaded_size k e
  simp only [Array.shrink_eq_take, Array.take_eq_extract, Array.getElem?_extract]
  rw [ite_eq_left (by omega), Nat.zero_add, k g d e]

/-- The step has the effect `x` and keeps constant data. -/
def Has {α : Type} (x : Nat × Nat × Nat) (a : M α) : Prop := ∀ v m s r t, a ⟨v, m, s⟩ = some (r, t) →
  t.seen.length = s.length + x.1 ∧ t.mem.size = m.size + x.2.1 ∧ kind r = x.2.2 ∧ ∀ L : Program, L.Loaded m → L.Loaded t.mem

section
variable {α β : Type}
theorem Has.pure (a : α) : Has (0, 0, 0) (pure a : M α) := fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, fun _ => id⟩
theorem Has.stuck {x} : Has x (stuck : M α) := fun _ _ _ _ _ h => by cases h
theorem Has.must (o : Option α) : Has (0, 0, 0) (must o) := by cases o <;> first | exact .stuck | exact .pure _
theorem Has.look (f : Mem → α) : Has (0, 0, 0) (look f) := fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, fun _ => id⟩
theorem Has.see {l k} (e : l.length = k) : Has (k, 0, 0) (see l) := fun _ _ _ _ _ h => by cases h; exact ⟨by simp [e, Nat.add_comm], rfl, rfl, fun _ => id⟩
theorem Has.bind {x : M α} {f : α → M β} {i j k} (hx : Has (i, 0, 0) x) (hf : ∀ a, Has (j, k, 0) (f a)) : Has (i + j, k, 0) (x >>= f) := fun _ _ _ _ _ h => by
  rcases bind_inv h with ⟨e, a, -⟩ | ⟨a, ⟨_, _, _⟩, b, c⟩
  · have := (hx _ _ _ _ _ a).2.2.1; cases e <;> cases this
  · obtain ⟨a1, a2, -, a4⟩ := hx _ _ _ _ _ b
    obtain ⟨b1, b2, b3, b4⟩ := hf a _ _ _ _ _ c
    exact ⟨by dsimp only at *; omega, by dsimp only at *; omega, b3, fun L x => b4 L (a4 L x)⟩
theorem Has.ite {c : Prop} [Decidable c] {x} {a : M α} (h : Has x a) : Has x (if c then a else NistP.Edge.stuck) := by split <;> first | exact h | exact .stuck
theorem Has.fetch (p k a) : Has (1, 0, 0) (fetch p k a) := fun v m s r t h => by
  simp only [NistP.Edge.fetch, need, NistP.Edge.see, NistP.Edge.look, bind_run, act_run] at h
  by_cases o : m.ok p k a = true <;> simp only [o, ite_true, ite_false, Bool.false_eq_true] at h <;> cases h
  exact ⟨rfl, rfl, rfl, fun _ => id⟩
theorem Has.put (p l a) : Has (1, 0, 0) (put p l a) := fun v m s r t h => by
  simp only [NistP.Edge.put, need, NistP.Edge.see, change, bind_run, act_run] at h
  by_cases o : (m.room p l.length a && l.all (·.before (p.blk + 1))) = true <;> simp only [o, ite_true, ite_false, Bool.false_eq_true] at h <;> cases h
  exact ⟨rfl, by simp, rfl, fun _ k => loaded_write k (Bool.and_eq_true _ _ ▸ o : _ ∧ _).1 _⟩
end

theorem has_action (c : Code) (xs : List Val) : Has (effect c) (action c xs) := by
  unfold action
  split <;> try first | exact .pure _ | exact .ite (.pure _) | exact .stuck | exact fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, fun _ => id⟩
  · exact .bind (.look _) fun _ => .bind (.must _) fun _ => .pure _
  · intro v _ _ _ _ h
    simp only [act_run, Option.map_map, Option.map_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h; cases h; exact ⟨rfl, rfl, rfl, fun _ => id⟩
  · refine .bind (i := 0) (fun v _ _ _ _ h => ?_) fun _ => .pure _
    simp only [assign, act_run] at h
    split at h <;> cases h
    exact ⟨rfl, rfl, rfl, fun _ => id⟩
  · exact .bind (.fetch _ _ _) fun _ => .must _
  · exact .bind (j := 0) (.see rfl) fun _ _ _ _ _ _ h => by cases h; exact ⟨rfl, by simp, rfl, fun _ k => loaded_push k _⟩
  · rename_i o _ _ _ _ _
    simpa [effect] using Has.bind (.must _) fun _ => .bind (.see (k := (o.shows 0 0 0).length) (by cases o <;> rfl)) fun _ => .pure _
  · exact .bind (.must _) fun _ => .bind (.put _ _ _) fun _ => .pure _
  · exact .ite (.bind (.fetch _ _ _) fun _ => .bind (.put _ _ _) fun _ => .pure _)
  · exact .bind (.put _ _ _) fun _ => .pure _

/-- An external call leaves a mark with the number of blocks. -/
def marking : Leak := fun f a m => [.call "" (.int m.size :: .fn f :: a)]

def expand (G : Nat → String → List Val → List Event) (far : String → List Val → List Event) (P : Program) (l : List Event) : List Event :=
  l.flatMap fun e => match e with
    | .call f a => if f = "" then (match a with | .int z :: .fn g :: a => G z g a | _ => []) else if P.funcs.lookup f = none then far f a else [e]
    | _ => [e]

variable {P L : Program} {X X' : Outside} {Λ : Leak} {H : String → List Val → List Event} {G : Nat → String → List Val → List Event}

theorem expand_append {far} (a b) : expand G far P (a ++ b) = expand G far P a ++ expand G far P b := List.flatMap_append
theorem expand_plain {far} : ∀ {l : List Event}, (∀ f a, .call f a ∉ l) → expand G far P l = l
  | [], _ => rfl
  | e :: l, h => by
    have := expand_plain (far := far) (l := l) fun f a k => h f a (List.mem_cons_of_mem _ k)
    cases e <;> first | exact congrArg (_ :: ·) this | exact absurd (List.mem_cons_self ..) (h _ _)
theorem action_plain {c xs v m e v' m' l far} (h : action c xs ⟨v, m, []⟩ = some (e, ⟨v', m', l⟩)) : expand G far P l = l := by
  obtain ⟨k, q, n, -⟩ := adds_action _ _ _ _ _ _ _ h
  exact expand_plain (by simpa [show l = k by simpa using q] using n)

/-- The trace when external calls leak `H`. -/
local notation "unmark" H:max P:max l:max => expand (fun _ => H) (fun f a => [Event.call f a]) P l

section
variable (p0 : P.funcs.lookup "" = none) (x0 : ∀ a m, X' "" a m = none)
include p0 x0

omit p0 in
theorem ends {far f a m r} (h : P.funcs.lookup f = none) (k : X' f a m = some r) :
    expand G far P (marking f a m ++ [.call f a]) = G m.size f a ++ far f a := by
  have : f ≠ "" := fun e => by rw [e, x0] at k; cases k
  simp [expand, marking, this, h]
omit x0 in
theorem enters {far f F l} (h : P.funcs.lookup f = some F) : expand G far P (l ++ [.call f []]) = expand G far P l ++ [.call f []] := by
  have : f ≠ "" := fun e => by rw [e, p0] at h; cases h
  simp [expand, this, h]

theorem Ev.marked {t v m e v' m' l} (h : Ev P X' (fun f a _ => H f a) t v m e v' m' l) : ∃ k, Ev P X' marking t v m e v' m' k ∧ unmark H P k = l := by
  induction h with
  | nil => exact ⟨_, .nil, rfl⟩
  | cons _ _ a b => exact let ⟨_, a, x⟩ := a; let ⟨_, b, y⟩ := b; ⟨_, .cons a b, by rw [expand_append, x, y]⟩
  | consJump _ a => exact let ⟨_, a, x⟩ := a; ⟨_, .consJump a, x⟩
  | op h _ c a => exact let ⟨_, a, x⟩ := a; ⟨_, .op h a c, by rw [expand_append, x, action_plain c]⟩
  | opJump h _ a => exact let ⟨_, a, x⟩ := a; ⟨_, .opJump h a, x⟩
  | seq _ _ a b => exact let ⟨_, a, x⟩ := a; let ⟨_, b, y⟩ := b; ⟨_, .seq a b, by rw [expand_append, x, y]⟩
  | ite _ h _ a b => exact let ⟨_, a, x⟩ := a; let ⟨_, b, y⟩ := b; ⟨_, .ite a h b, by rw [expand_append, y, ← x]; rfl⟩
  | scope _ h _ a b => exact let ⟨_, a, x⟩ := a; let ⟨_, b, y⟩ := b; ⟨_, .scope a h b, by rw [expand_append, y, ← x]; rfl⟩
  | jump h _ a => exact let ⟨_, a, x⟩ := a; ⟨_, .jump h a, x⟩
  | leave _ h j a => exact let ⟨_, a, x⟩ := a; ⟨_, .leave a h j, x⟩
  | leaveNext _ h _ j a b => exact let ⟨_, a, x⟩ := a; let ⟨_, b, y⟩ := b; ⟨_, .leaveNext a h b j, by rw [expand_append, x, y]⟩
  | again _ h _ _ a b c =>
    exact let ⟨_, a, x⟩ := a; let ⟨_, b, y⟩ := b; let ⟨_, c, z⟩ := c; ⟨_, .again a h b c, by rw [expand_append, expand_append, x, y, z]⟩
  | call _ h _ j _ a b c =>
    exact let ⟨_, a, x⟩ := a; let ⟨_, b, y⟩ := b; let ⟨_, c, z⟩ := c; ⟨_, .call a h b j c, by rw [expand_append, expand_append, x, y, z]⟩
  | callJump _ _ a b => exact let ⟨_, a, x⟩ := a; let ⟨_, b, y⟩ := b; ⟨_, .callJump a b, by rw [expand_append, x, y]⟩
  | outside h j => exact ⟨_, .outside h j, ends x0 h j⟩
  | inside h a b _ c d => exact let ⟨_, d, x⟩ := d; ⟨_, .inside h a b d c, by rw [enters p0 h, x]⟩

theorem Ev.into (hP : ∀ f F, P.funcs.lookup f = some F → L.funcs.lookup f = some F)
    (hX : ∀ f a m r n, X' f a m = some r → Alike m n → L.Loaded n →
      ∃ n', Alike r.2 n' ∧ L.Loaded n' ∧ Ev L X Λ (.call f a) #[] n (.ok [r.1]) #[] n' (G m.size f a))
    {t v m e v' m' l} (h : Ev P X' marking t v m e v' m' l) : ∀ n, Alike m n → L.Loaded n →
      ∃ n', (Alike m' n' ∧ L.Loaded n') ∧ Ev L X Λ t v n e v' n' (expand G (fun _ _ => []) P l) := by
  induction h with
  | nil => exact fun n a b => ⟨n, ⟨a, b⟩, .nil⟩
  | cons _ _ a b => exact fun n k j => let ⟨_, k, a⟩ := a n k j; let ⟨_, k, b⟩ := b _ k.1 k.2; ⟨_, k, expand_append .. ▸ .cons a b⟩
  | consJump _ a => exact fun n k j => let ⟨_, k, a⟩ := a n k j; ⟨_, k, .consJump a⟩
  | op h _ c a =>
    intro n k j
    obtain ⟨_, k, a⟩ := a n k j
    obtain ⟨_, i, d⟩ := even_action _ _ _ _ _ _ _ _ k.1 c
    exact ⟨_, ⟨i, (has_action _ _ _ _ _ _ _ d).2.2.2 L k.2⟩, by rw [expand_append, action_plain c]; exact .op h a d⟩
  | opJump h _ a => exact fun n k j => let ⟨_, k, a⟩ := a n k j; ⟨_, k, .opJump h a⟩
  | seq _ _ a b => exact fun n k j => let ⟨_, k, a⟩ := a n k j; let ⟨_, k, b⟩ := b _ k.1 k.2; ⟨_, k, expand_append .. ▸ .seq a b⟩
  | ite _ h _ a b => exact fun n k j => let ⟨_, k, a⟩ := a n k j; let ⟨_, k, b⟩ := b _ k.1 k.2; ⟨_, k, expand_append .. ▸ .ite a h b⟩
  | scope _ h _ a b =>
    intro n k j
    obtain ⟨_, k, a⟩ := a n k j
    obtain ⟨_, i, b⟩ := b _ (k.1.push _) (loaded_push k.2 _)
    rw [k.1.size] at b ⊢
    exact ⟨_, ⟨i.1.shrink _, loaded_shrink k.2 i.2⟩, expand_append .. ▸ .scope a h b⟩
  | jump h _ a => exact fun n k j => let ⟨_, k, a⟩ := a n k j; ⟨_, k, .jump h a⟩
  | leave _ h i a => exact fun n k j => let ⟨_, k, a⟩ := a n k j; ⟨_, k, .leave a h i⟩
  | leaveNext _ h _ i a b => exact fun n k j => let ⟨_, k, a⟩ := a n k j; let ⟨_, k, b⟩ := b _ k.1 k.2; ⟨_, k, expand_append .. ▸ .leaveNext a h b i⟩
  | again _ h _ _ a b c =>
    exact fun n k j => let ⟨_, k, a⟩ := a n k j; let ⟨_, k, b⟩ := b _ k.1 k.2; let ⟨_, k, c⟩ := c _ k.1 k.2
      ⟨_, k, by rw [expand_append, expand_append]; exact .again a h b c⟩
  | call _ h _ i _ a b c =>
    exact fun n k j => let ⟨_, k, a⟩ := a n k j; let ⟨_, k, b⟩ := b _ k.1 k.2; let ⟨_, k, c⟩ := c _ k.1 k.2
      ⟨_, k, by rw [expand_append, expand_append]; exact .call a h b i c⟩
  | callJump _ _ a b => exact fun n k j => let ⟨_, k, a⟩ := a n k j; let ⟨_, k, b⟩ := b _ k.1 k.2; ⟨_, k, expand_append .. ▸ .callJump a b⟩
  | outside h i =>
    intro n k j
    obtain ⟨n', a, b, c⟩ := hX _ _ _ _ n i k j
    exact ⟨n', ⟨a, b⟩, by rw [ends x0 h i, List.append_nil]; exact Top.ev_vars c⟩
  | inside h a b _ c d =>
    intro n k j
    obtain ⟨_, i, d⟩ := d n k j
    rw [k.size, enters p0 h]
    exact ⟨_, ⟨i.1.shrink _, loaded_shrink j i.2⟩, .inside (hP _ _ h) a b d c⟩

def Alongside : Task → Task → Prop
  | .call .., .call .. => True
  | t, u => t = u

/-- One trace continues the other. -/
def Along (H : String → List Val → List Event) (P : Program) (l k : List Event) : Prop := ∃ r s, r ++ unmark H P l = s ++ unmark H P k

omit p0 x0 in
theorem Along.first {a b c d} (h : Along H P (a ++ b) (c ++ d)) : Along H P b d :=
  let ⟨r, s, e⟩ := h; ⟨r ++ unmark H P a, s ++ unmark H P c, by simpa only [expand_append, List.append_assoc] using e⟩
omit p0 x0 in
theorem Along.left {a b d} (h : Along H P (a ++ b) d) : Along H P b d := Along.first (c := []) h
omit p0 x0 in
theorem Along.right {b c d} (h : Along H P b (c ++ d)) : Along H P b d := Along.first (a := []) h
omit p0 x0 in
theorem Along.rest {a b c} (h : Along H P (a ++ b) (c ++ b)) : Along H P a c :=
  let ⟨r, s, e⟩ := h; ⟨r, s, List.append_cancel_right (bs := unmark H P b) (by simpa only [expand_append, List.append_assoc] using e)⟩
omit p0 x0 in
theorem Along.one {a c b} {x y : Event} (h : Along H P (a ++ x :: b) (c ++ y :: b)) (hx : ∀ f a, x ≠ .call f a) (hy : ∀ f a, y ≠ .call f a) :
    x = y ∧ Along H P a c := by
  obtain ⟨r, s, e⟩ := Along.rest (a := a ++ [x]) (c := c ++ [y]) (b := b) (by simpa using h)
  rw [expand_append, expand_append, expand_plain (l := [x]) (by simpa using fun f a => (hx f a).symm),
    expand_plain (l := [y]) (by simpa using fun f a => (hy f a).symm), ← List.append_assoc, ← List.append_assoc] at e
  have := List.append_inj' e rfl
  exact ⟨by simpa using this.2, r, s, this.1⟩

omit p0 x0 in
theorem kinds {a b : End} (h : kind a = kind b) : (a.isOk ∨ a = .error .cont ↔ b.isOk ∨ b = .error .cont) ∧ (a.leaves.map kind = b.leaves.map kind) := by
  rcases a with (_ | _ | _) | _ <;> rcases b with (_ | _ | _) | _ <;> first | cases h | skip
  all_goals simp [End.leaves, kind, Except.isOk, Except.toBool]

/-- The marks are determined by the rest of the trace and the number of blocks at the start. -/
theorem Ev.marks (size : ∀ f a m r, X' f a m = some r → r.2.size = m.size) {t v m e v' m' l} (h : Ev P X' marking t v m e v' m' l) :
    ∀ {u w n e' w' n' k}, Ev P X' marking u w n e' w' n' k → Alongside t u → m.size = n.size → Along H P l k →
      l = k ∧ kind e = kind e' ∧ m'.size = n'.size := by
  have no {x : List Val} {j} : kind (.ok x : End) ≠ kind (.error j : End) := by cases j <;> nofun
  have mp {α β : Type} (f : α → β) (x : Except Jump α) : kind (x.map f) = kind x := by rcases x with (_ | _ | _) | _ <;> rfl
  have ol (b) (x : End) : kind (x.outlive b) = kind x := by rcases x with (_ | _ | _) | _ <;> rfl
  induction h with
  | nil => intro _ _ _ _ _ _ _ k s z _; cases s; cases k; exact ⟨rfl, rfl, z⟩
  | cons _ _ i1 i2 =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | cons b c => obtain ⟨rfl, -, z⟩ := i1 b rfl z a.first; obtain ⟨rfl, q, z⟩ := i2 c rfl z a.rest; exact ⟨rfl, by rw [mp, mp, q], z⟩
    | consJump b => exact (no (i1 b rfl z a.left).2.1).elim
  | consJump _ i =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | cons b c => exact (no (i b rfl z a.right).2.1.symm).elim
    | consJump b => exact i b rfl z a
  | op o _ x i =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | op o' b y =>
      cases o.symm.trans o'
      obtain ⟨rfl, -, z⟩ := i b rfl z a.first
      obtain ⟨x1, x2, x3, -⟩ := has_action _ _ _ _ _ _ _ x
      obtain ⟨y1, y2, y3, -⟩ := has_action _ _ _ _ _ _ _ y
      obtain ⟨r, s, e⟩ := a.rest
      rw [action_plain x, action_plain y] at e
      exact ⟨by rw [(List.append_inj' e (x1.trans y1.symm)).2], by rw [mp, mp, x3, y3], by dsimp only at x2 y2; omega⟩
    | opJump o' b => cases o.symm.trans o'; exact (no (i b rfl z a.left).2.1).elim
    | jump j => rcases j with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases o
    | _ => cases o
  | opJump o _ i =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | op o' b => cases o.symm.trans o'; exact (no (i b rfl z a.right).2.1.symm).elim
    | opJump o' b => cases o.symm.trans o'; exact i b rfl z a
    | jump j => rcases j with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases o
    | _ => cases o
  | seq _ _ i1 i2 =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | op o | opJump o => cases o
    | seq b c => obtain ⟨rfl, -, z⟩ := i1 b rfl z a.first; obtain ⟨rfl, q⟩ := i2 c rfl z a.rest; exact ⟨rfl, q⟩
    | jump j b => rcases j with ⟨_, j⟩ | ⟨_, _, j⟩ | ⟨_, _, _, j⟩ | ⟨_, j⟩ <;> cases j; exact (no (i1 b rfl z a.left).2.1).elim
  | ite _ _ _ i1 i2 =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | op o | opJump o => cases o
    | ite b _ c =>
      obtain ⟨rfl, -, z⟩ := i1 b rfl z (Along.first (a := [_]) (c := [_]) a.first)
      obtain ⟨e, a'⟩ := a.one nofun nofun
      cases e
      obtain ⟨rfl, q⟩ := i2 c rfl z a'; exact ⟨rfl, q⟩
    | jump j b => rcases j with ⟨_, j⟩ | ⟨_, _, j⟩ | ⟨_, _, _, j⟩ | ⟨_, j⟩ <;> cases j; exact (no (i1 b rfl z (Along.left (a := [_]) a.left)).2.1).elim
  | scope _ _ _ i1 i2 =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | op o | opJump o => cases o
    | scope b _ c =>
      obtain ⟨rfl, -, z⟩ := i1 b rfl z (Along.first (a := [_]) (c := [_]) a.first)
      obtain ⟨e, a'⟩ := a.one nofun nofun
      cases e
      obtain ⟨rfl, q, y⟩ := i2 c rfl (by simp [z]) a'; exact ⟨rfl, by rw [ol, ol, q], by simp [z, y]⟩
    | jump j b => rcases j with ⟨_, j⟩ | ⟨_, _, j⟩ | ⟨_, _, _, j⟩ | ⟨_, j⟩ <;> cases j; exact (no (i1 b rfl z (Along.left (a := [_]) a.left)).2.1).elim
  | jump j _ i =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    rcases j with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases k
    any_goals first | (cases ‹operands _ = _›; done) | (rename_i j b; rcases j with ⟨_, j⟩ | ⟨_, _, j⟩ | ⟨_, _, _, j⟩ | ⟨_, j⟩ <;> cases j; exact i b rfl z a)
    · exact (no (i ‹_› rfl z a.right).2.1.symm).elim
    · exact (no (i ‹_› rfl z (Along.right (c := [_]) a.right)).2.1.symm).elim
    · exact (no (i ‹_› rfl z (Along.right (c := [_]) a.right)).2.1.symm).elim
    · exact (no (i ‹_› rfl z a.right.right).2.1.symm).elim
    · exact (no (i ‹_› rfl z a.right).2.1.symm).elim
  | leave _ c q i =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | op o | opJump o => cases o
    | jump j => rcases j with ⟨_, j⟩ | ⟨_, _, j⟩ | ⟨_, _, _, j⟩ | ⟨_, j⟩ <;> cases j
    | leave b _ q' => obtain ⟨rfl, y, z⟩ := i b rfl z a; exact ⟨rfl, by simpa [q, q'] using (kinds y).2, z⟩
    | leaveNext b g => exact (c (by simpa [Except.isOk, Except.toBool] using (kinds (i b rfl z a.right).2.1).1.2 g)).elim
    | again b g => exact (c (by simpa [Except.isOk, Except.toBool] using (kinds (i b rfl z a.right.right).2.1).1.2 g)).elim
  | leaveNext _ g _ q i1 i2 =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | op o | opJump o => cases o
    | jump j => rcases j with ⟨_, j⟩ | ⟨_, _, j⟩ | ⟨_, _, _, j⟩ | ⟨_, j⟩ <;> cases j
    | leave b c => exact (c (by simpa [Except.isOk, Except.toBool] using (kinds (i1 b rfl z a.left).2.1).1.1 g)).elim
    | leaveNext b _ c q' =>
      obtain ⟨rfl, -, z⟩ := i1 b rfl z a.first
      obtain ⟨rfl, y, z⟩ := i2 c rfl z a.rest
      exact ⟨rfl, by simpa [q, q'] using (kinds y).2, z⟩
    | again b _ c =>
      obtain ⟨rfl, -, z⟩ := i1 b rfl z a.right.first
      have := (kinds (i2 c rfl z a.right.rest).2.1).2
      rw [q] at this; cases this
  | again _ g _ _ i1 i2 i3 =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | op o | opJump o => cases o
    | jump j => rcases j with ⟨_, j⟩ | ⟨_, _, j⟩ | ⟨_, _, _, j⟩ | ⟨_, j⟩ <;> cases j
    | leave b c => exact (c (by simpa [Except.isOk, Except.toBool] using (kinds (i1 b rfl z a.left.left).2.1).1.1 g)).elim
    | leaveNext b _ c q =>
      obtain ⟨rfl, -, z⟩ := i1 b rfl z a.left.first
      have := (kinds (i2 c rfl z a.left.rest).2.1).2
      rw [q] at this; cases this
    | again b _ c d =>
      obtain ⟨rfl, -, z⟩ := i1 b rfl z a.first.first
      obtain ⟨rfl, -, z⟩ := i2 c rfl z a.first.rest
      obtain ⟨rfl, q⟩ := i3 d rfl z a.rest
      exact ⟨rfl, q⟩
  | call _ _ _ _ _ i1 i2 i3 =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | op o | opJump o => cases o
    | jump j b => rcases j with ⟨_, j⟩ | ⟨_, _, j⟩ | ⟨_, _, _, j⟩ | ⟨_, j⟩ <;> cases j; exact (no (i1 b rfl z a.left.left).2.1).elim
    | call b _ c _ d =>
      obtain ⟨rfl, -, z⟩ := i1 b rfl z a.first.first
      obtain ⟨rfl, -, z⟩ := i2 c rfl z a.first.rest
      obtain ⟨rfl, q⟩ := i3 d trivial z a.rest
      exact ⟨rfl, q⟩
    | callJump b c =>
      obtain ⟨rfl, -, z⟩ := i1 b rfl z a.left.first
      exact (no (i2 c rfl z a.left.rest).2.1).elim
  | callJump _ _ i1 i2 =>
    intro _ _ _ _ _ _ _ k s z a; cases s
    cases k with
    | op o | opJump o => cases o
    | jump j b => rcases j with ⟨_, j⟩ | ⟨_, _, j⟩ | ⟨_, _, _, j⟩ | ⟨_, j⟩ <;> cases j; exact (no (i1 b rfl z a.left).2.1).elim
    | call b _ c =>
      obtain ⟨rfl, -, z⟩ := i1 b rfl z a.right.first
      exact (no (i2 c rfl z a.right.rest).2.1.symm).elim
    | callJump b c =>
      obtain ⟨rfl, -, z⟩ := i1 b rfl z a.first
      obtain ⟨rfl, q⟩ := i2 c rfl z a.rest
      exact ⟨rfl, q⟩
  | outside f x =>
    intro u _ _ _ _ _ _ k s z ⟨_, _, a⟩
    cases u <;> try cases s
    cases k with
    | outside g y =>
      rw [ends x0 f x, ends x0 g y, ← List.append_assoc, ← List.append_assoc] at a
      cases (List.append_inj' a rfl).2
      exact ⟨by rw [marking, marking, z], rfl, (size _ _ _ _ x).trans (z.trans (size _ _ _ _ y).symm)⟩
    | inside g =>
      rw [ends x0 f x, enters p0 g, ← List.append_assoc, ← List.append_assoc] at a
      cases (List.append_inj' a rfl).2
      cases f.symm.trans g
  | inside f _ _ _ _ i =>
    intro u _ _ _ _ _ _ k s z ⟨_, _, a⟩
    cases u <;> try cases s
    cases k with
    | outside g y =>
      rw [enters p0 f, ends x0 g y, ← List.append_assoc, ← List.append_assoc] at a
      cases (List.append_inj' a rfl).2
      cases f.symm.trans g
    | inside g _ _ b =>
      rw [enters p0 f, enters p0 g, ← List.append_assoc, ← List.append_assoc] at a
      obtain ⟨a', e⟩ := List.append_inj' a rfl
      cases e
      cases f.symm.trans g
      obtain ⟨rfl, -, y⟩ := i b rfl z ⟨_, _, a'⟩
      exact ⟨rfl, rfl, by simp [z, y]⟩

theorem Steady.into (size : ∀ f a m r, X' f a m = some r → r.2.size = m.size) (hP : L.Extends P)
    (hX : ∀ f a m r n, X' f a m = some r → Alike m n → L.Loaded n →
      ∃ n', Alike r.2 n' ∧ L.Loaded n' ∧ Ev L X Λ (.call f a) #[] n (.ok [r.1]) #[] n' (G m.size f a))
    {f μ} (h : Steady P X' (fun f a _ => H f a) f μ) : Steady L X Λ f μ := by
  obtain ⟨shown, h⟩ := h
  let Is (z : Nat) (a : List Val) (l k : List Event) := ∃ m e m', m.size = z ∧ Ev P X' marking (.call f a) #[] m e #[] m' k ∧ unmark H P k = l
  classical
  refine ⟨fun z a s => expand G (fun _ _ => []) P (if e : ∃ k, Is z a (shown z a s) k then e.choose else []), fun m args ins a b c d e => ?_⟩
  obtain ⟨v, m', l, ev, rfl, r, sz, fm, fr⟩ := h m args ins (fun g x y => a g x (hP.2 g x y)) b c d e
  obtain ⟨k, ev, u⟩ := Ev.marked p0 x0 ev
  obtain ⟨n, ⟨j, -⟩, ev'⟩ := Ev.into p0 x0 hP.1 hX ev m (.refl m) a
  have ex : ∃ k, Is m.size args (shown m.size args (μ.seen ins)) k := ⟨k, m, _, m', rfl, ev, u⟩
  obtain ⟨_, _, _, z, ev2, u2⟩ := ex.choose_spec
  have out : μ.sig.outCells n args v = μ.sig.outCells m' args v := by
    rw [Sig.outCells, Sig.outCells, show spanCells n = spanCells m' from funext fun _ => funext fun _ => (j.read ..).symm]
  refine ⟨v, n, _, ev', ?_, ?_, j.size ▸ sz, fun b => (j.form b).symm.trans (fm b), fun b o => j.cell b o ▸ fr b o⟩
  · dsimp only
    rw [dite_eq_left ex, ← (Ev.marks p0 x0 size ev ev2 trivial z.symm ⟨[], [], congrArg _ (u.trans u2.symm)⟩).1]
  · simpa only [out, Sig.Spared, ← j.cell] using r
end

end PQ.Port
