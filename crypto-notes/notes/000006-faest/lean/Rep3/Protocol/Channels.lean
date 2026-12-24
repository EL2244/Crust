import Rep3.Protocol.Lengths
/-! Two networks under one schedule: if each process turns related messages into related messages, the views agree. -/
namespace Faest.Rep3.Three.Nw
open Len (p11 p12 p21 p22)

/-- How message number `n` of a channel is related in the two networks. -/
abbrev Chan := Nat → Bits → Bits → Prop

inductive Rel (c : Chan) : Nat → List Bits → List Bits → Prop where
  | nil {k} : Rel c k [] []
  | cons {k a a' l l'} : c k a a' → Rel c (k + 1) l l' → Rel c k (a :: l) (a' :: l')

namespace Rel
variable {c d : Chan} {k : Nat} {l l' : List Bits}
theorem length (h : Rel c k l l') : l'.length = l.length := by induction h <;> simp [*]
theorem snoc (h : Rel c k l l') {a a'} (e : c (k + l.length) a a') : Rel c k (l ++ [a]) (l' ++ [a']) := by
  induction h with
  | nil => exact .cons e .nil
  | cons x _ ih => exact .cons x (ih (by rwa [Nat.add_assoc, Nat.add_comm 1]))
theorem get (h : Rel c k l l') (n : Nat) : l[n]? = none ∧ l'[n]? = none ∨ ∃ a a', l[n]? = some a ∧ l'[n]? = some a' ∧ c (k + n) a a' := by
  induction h generalizing n with
  | nil => simp
  | cons x _ ih =>
    cases n with
    | zero => exact .inr ⟨_, _, rfl, rfl, x⟩
    | succ n => have := ih n; rwa [Nat.add_assoc, Nat.add_comm 1] at this
theorem move (h : Rel c k l l') {k'} (e : ∀ n a a', c (n + k) a a' → d (n + k') a a') : Rel d k' l l' := by
  induction h generalizing k' with
  | nil => exact .nil
  | cons x _ ih =>
    refine .cons (by simpa using e 0 _ _ (by simpa using x)) (ih fun n a a' => ?_)
    have := e (n + 1) a a'
    simpa only [Nat.add_assoc, Nat.add_comm 1] using this
theorem map (h : Rel c k l l') (f : Bits → Bits) (e : ∀ n a a', c n a a' → f a = f a') : l.map f = l'.map f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih, e _ _ _ x]
theorem eq (h : Rel c k l l') (e : ∀ n a a', c n a a' → a = a') : l = l' := by simpa using h.map id e
theorem refl (e : ∀ n a, c n a a) : Rel c k l l := by
  induction l generalizing k with
  | nil => exact .nil
  | cons a l ih => exact .cons (e ..) ih
theorem receive (h : Rel c k l l') (w : Bool) : receive w l = none ∧ receive w l' = none ∨ ∃ a a' m m',
    receive w l = some (a, m) ∧ receive w l' = some (a', m') ∧ Rel c (k + w.toNat) m m' ∧ if w then c k a a' else a = [] ∧ a' = [] := by
  cases w
  · exact .inr ⟨_, _, _, _, rfl, rfl, h, by simp⟩
  · cases h with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons x y => exact .inr ⟨_, _, _, _, rfl, rfl, y, by simpa⟩
theorem send {o : Option Nat} {a a'} (e : o.isSome → c k a a') (h : Rel c (k + o.isSome.toNat) l l') :
    Rel c k ((o.map fun _ => a).toList ++ l) ((o.map fun _ => a').toList ++ l') := by
  cases o
  · exact h
  · exact .cons (e rfl) h
end Rel

inductive Ends (R : Result → Result → Prop) : Status Result → Status Result → Prop where
  | waiting : Ends R .waiting .waiting
  | stopped : Ends R .stopped .stopped
  | output {a a'} : R a a' → Ends R (.output a) (.output a')

variable {R : Party → Result → Result → Prop} {Ch : Party → Party → Chan} {i : Party} {k : Party → Party → Nat}

/-- `k` counts the earlier messages of each channel. -/
def Match (R : Party → Result → Result → Prop) (Ch : Party → Party → Chan) (i : Party) (k : Party → Party → Nat) (p p' : Proc Result) : Prop :=
  ∀ a a' b b', Rel (Ch (i + 2) i) (k (i + 2) i) a a' → Rel (Ch (i + 1) i) (k (i + 1) i) b b' →
    Rel (Ch i (i + 2)) (k i (i + 2)) (p.run a b).toPrev (p'.run a' b').toPrev ∧
    Rel (Ch i (i + 1)) (k i (i + 1)) (p.run a b).toNext (p'.run a' b').toNext ∧ Ends (R i) (p.run a b).status (p'.run a' b').status

theorem Match.stop : Match R Ch i k .stop .stop := fun _ _ _ _ _ _ => ⟨.nil, .nil, .stopped⟩
theorem Match.done {a a'} (h : R i a a') : Match R Ch i k (.done a) (.done a') := fun _ _ _ _ _ _ => ⟨.nil, .nil, .output h⟩

theorem Match.round (z : Party → Party → Option Nat) {x x' y y' f f'}
    (hx : (z i (i + 2)).isSome → Ch i (i + 2) (k i (i + 2)) x x') (hy : (z i (i + 1)).isSome → Ch i (i + 1) (k i (i + 1)) y y')
    (h : ∀ a a' b b', (if (z (i + 2) i).isSome then Ch (i + 2) i (k (i + 2) i) a a' else a = [] ∧ a' = []) →
      (if (z (i + 1) i).isSome then Ch (i + 1) i (k (i + 1) i) b b' else b = [] ∧ b' = []) →
      Match R Ch i (fun s t => k s t + (z s t).isSome.toNat) (f a b) (f' a' b')) :
    Match R Ch i k (.round ((z i (i + 2)).map fun _ => x) ((z i (i + 1)).map fun _ => y) (z (i + 2) i).isSome (z (i + 1) i).isSome f)
      (.round ((z i (i + 2)).map fun _ => x') ((z i (i + 1)).map fun _ => y') (z (i + 2) i).isSome (z (i + 1) i).isSome f') := by
  intro p p' n n' hp hn
  simp only [Proc.run]
  rcases hp.receive (z (i + 2) i).isSome with ⟨e, e'⟩ | ⟨a, a', p, p', e, e', hp, ha⟩ <;> rw [e, e']
  · exact ⟨.send hx .nil, .send hy .nil, .waiting⟩
  rcases hn.receive (z (i + 1) i).isSome with ⟨e, e'⟩ | ⟨b, b', n, n', e, e', hn, hb⟩ <;> rw [e, e']
  · exact ⟨.send hx .nil, .send hy .nil, .waiting⟩
  have := h a a' b b' ha hb _ _ _ _ hp hn
  exact ⟨.send hx this.1, .send hy this.2.1, this.2.2⟩

/-! ## The network -/

theorem snoc_induction {α : Type} {P : List α → Prop} (nil : P []) (snoc : ∀ l a, P l → P (l ++ [a])) (l) : P l := by
  rw [← l.reverse_reverse]
  induction l.reverse with
  | nil => exact nil
  | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih

variable {corrupt : Option Party} {code code' : Party → Bits → Bits → Proc Result} {h : List Action}

theorem after_join (i a b) : netAfter corrupt code (h ++ [.join i a b]) = (netAfter corrupt code h).join corrupt i (code i a b) := by
  simp [netAfter]
theorem after_send (j m) : netAfter corrupt code (h ++ [.send j m]) = (netAfter corrupt code h).send corrupt j m := by simp [netAfter]
theorem after_deliver (i j) : netAfter corrupt code (h ++ [.deliver i j]) = (netAfter corrupt code h).deliver i j := by simp [netAfter]
theorem joined_append (h g i) : joined (h ++ g) i = (joined h i).or (joined g i) := List.findSome?_append
theorem queue_append (h g j) : queue (h ++ g) j = queue h j ++ queue g j := List.filterMap_append

theorem proc_after (i) : (netAfter corrupt code h).proc i = if corrupt = some i then none else (joined h i).map fun x => code i x.1 x.2 := by
  induction h using snoc_induction with
  | nil => simp [netAfter, joined]
  | snoc h a ih =>
    rw [joined_append]
    cases a with
    | join j a b =>
      rw [after_join]
      have : joined [.join j a b] i = if j = i then some (a, b) else none := by simp [joined]
      rw [this]
      by_cases e : j = i
      · subst e; simp only [Net.join, ih]; by_cases c : corrupt = some j <;> cases joined h j <;> simp [c]
      · simp [Net.join, ih, e, Ne.symm e]
    | send j m => rw [after_send, show joined [.send j m] i = none from rfl, Option.or_none, ← ih]; cases corrupt <;> rfl
    | deliver s t =>
      rw [after_deliver, show joined [.deliver s t] i = none from rfl, Option.or_none, ← ih, Net.deliver]
      cases ((netAfter corrupt code h).sent s t)[((netAfter corrupt code h).arrived s t).length]? <;> rfl

theorem sent_corrupt (c j) : (netAfter (some c) code h).sent c j = [] := by simp [Net.sent, Net.trace, proc_after]

theorem arrived_corrupt (c j) : (netAfter (some c) code h).arrived c j = queue h j := by
  induction h using snoc_induction with
  | nil => rfl
  | snoc h a ih =>
    rw [queue_append, ← ih]
    cases a with
    | join => rw [after_join]; simp [Net.join, queue]
    | send t m => rw [after_send]; by_cases e : t = j <;> simp [Net.send, Net.push, queue, e, Ne.symm]
    | deliver s t =>
      rw [after_deliver, Net.deliver]
      by_cases e : c = s
      · subst e; simp [sent_corrupt, queue]
      · cases ((netAfter (some c) code h).sent s t)[((netAfter (some c) code h).arrived s t).length]? <;> simp [Net.push, queue, e]

theorem sent_rel (hm : ∀ i x, corrupt ≠ some i → joined h i = some x → Match R Ch i (fun _ _ => 0) (code i x.1 x.2) (code' i x.1 x.2))
    (ha : ∀ i j, Rel (Ch i j) 0 ((netAfter corrupt code h).arrived i j) ((netAfter corrupt code' h).arrived i j)) (i) :
    (∀ j, Rel (Ch i j) 0 ((netAfter corrupt code h).sent i j) ((netAfter corrupt code' h).sent i j)) ∧
      Ends (R i) ((netAfter corrupt code h).trace i).status ((netAfter corrupt code' h).trace i).status := by
  simp only [Net.sent, Net.trace, proc_after]
  by_cases c : corrupt = some i
  · simp [c, Rel.nil, Ends.waiting]
  simp only [ite_eq_right c]
  cases e : joined h i with
  | none => simp [Rel.nil, Ends.waiting]
  | some x =>
    have := hm i x c e _ _ _ _ (ha ..) (ha ..)
    refine ⟨fun j => ?_, this.2.2⟩
    split
    · subst j; exact this.1
    split
    · subst j; exact this.2.1
    · exact .nil

theorem arrived_rel (hc : ∀ c j n m, corrupt = some c → (queue h j)[n]? = some m → Ch c j n m m)
    (hm : ∀ i x, corrupt ≠ some i → joined h i = some x → Match R Ch i (fun _ _ => 0) (code i x.1 x.2) (code' i x.1 x.2)) :
    ∀ i j, Rel (Ch i j) 0 ((netAfter corrupt code h).arrived i j) ((netAfter corrupt code' h).arrived i j) := by
  induction h using snoc_induction with
  | nil => exact fun _ _ => .nil
  | snoc h a ih =>
    have hm' := fun i x c (e : joined h i = some x) => hm i x c (by rw [joined_append, e]; rfl)
    have ih := ih (fun c j n m e q => hc c j n m e (by
      rwa [queue_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1])) hm'
    have push (s t m m') (e : Ch s t (0 + ((netAfter corrupt code h).arrived s t).length) m m') (i j) :
        Rel (Ch i j) 0 (((netAfter corrupt code h).push s t m).arrived i j) (((netAfter corrupt code' h).push s t m').arrived i j) := by
      simp only [Net.push]
      split
      · rename_i x; rw [x.1, x.2]; exact (ih ..).snoc e
      · exact ih ..
    cases a with
    | join => rw [after_join, after_join]; exact ih
    | send t m =>
      rw [after_send, after_send]
      cases corrupt with
      | none => exact ih
      | some c => exact push _ _ _ _ (hc _ _ _ _ rfl (by rw [arrived_corrupt, queue_append]; simp [queue]))
    | deliver s t =>
      rw [after_deliver, after_deliver, Net.deliver, Net.deliver, (ih s t).length]
      rcases ((sent_rel hm' ih s).1 t).get ((netAfter corrupt code h).arrived s t).length with ⟨e, e'⟩ | ⟨m, m', e, e', x⟩ <;> rw [e, e']
      · exact ih
      · exact push _ _ _ _ x

/-- The views have the same messages and related outputs. -/
def Like (R : Party → Result → Result → Prop) (v v' : View Result) : Prop :=
  v.messages = v'.messages ∧ ∀ i, Ends (R i) (v.status i) (v'.status i)

/-- The adversary cannot tell the two messages to `j` apart. -/
def Looks (corrupt : Option Party) (j : Party) (m m' : Bits) : Prop := m.length = m'.length ∧ (corrupt = some j → m = m')

theorem Looks.refl {j m} : Looks corrupt j m m := ⟨rfl, fun _ => rfl⟩

theorem view_like (hl : ∀ i j n m m', Ch i j n m m' → Looks corrupt j m m')
    (hc : ∀ c j n m, corrupt = some c → (queue h j)[n]? = some m → Ch c j n m m)
    (hm : ∀ i x, corrupt ≠ some i → joined h i = some x → Match R Ch i (fun _ _ => 0) (code i x.1 x.2) (code' i x.1 x.2)) :
    Like R ((netAfter corrupt code h).view corrupt) ((netAfter corrupt code' h).view corrupt) := by
  have s := sent_rel hm (arrived_rel hc hm)
  refine ⟨funext fun i => funext fun j => ?_, fun i => (s i).2⟩
  simp only [Net.view]
  split
  · exact ((s i).1 j).eq fun _ _ _ e => (hl _ _ _ _ _ e).2 ‹_›
  · exact ((s i).1 j).map _ fun _ _ _ e => by rw [(hl _ _ _ _ _ e).1]

namespace Like
variable {v v' : View Result}

theorem eq (l : Like R v v') (e : ∀ i a a', R i a a' → a = a') : v = v' := by
  obtain ⟨m, s⟩ := v; obtain ⟨m', s'⟩ := v'
  refine (View.mk.injEq ..).mpr ⟨l.1, funext fun i => ?_⟩
  have : Ends _ (s i) (s' i) := l.2 i
  generalize s i = x, s' i = y at this
  cases this <;> first | rfl | exact congrArg _ (e _ _ _ ‹_›)

theorem output (l : Like R v v') {a} (e : v.status i = .output a) : ∃ a', R i a a' := by
  have := l.2 i
  rw [e] at this
  generalize v'.status i = y at this
  cases this; exact ⟨_, ‹_›⟩

theorem withOutput {o : Output} (l : Like (fun i a _ => a = o.to i) v v') : v = withOutput o v' := by
  obtain ⟨m, s⟩ := v
  refine (View.mk.injEq ..).mpr ⟨l.1, funext fun i => ?_⟩
  have : Ends _ (s i) _ := l.2 i
  generalize s i = x, v'.status i = y at this
  cases this <;> first | rfl | exact congrArg _ ‹_›

end Like
end Faest.Rep3.Three.Nw
