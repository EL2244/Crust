import Rep3.EndToEnd.Defs
import Faest.Proof.Bits
/-! The set-up: the strings between honest parties matter only through the seeds, and nobody passes it until all have joined. -/
namespace Faest.Rep3.E2E.SetUp
variable {α : Type}

def act (c : Option Party) (code : Party → Bits → Bits → Proc α) (N : Net α) : Action → Net α
  | .join i ident input => N.join c i (code i ident input)
  | .send j m => N.send c j m
  | .deliver i j => N.deliver i j

theorem netAfter_snoc (c) (code : Party → Bits → Bits → Proc α) (h a) :
    netAfter c code (h ++ [a]) = act c code (netAfter c code h) a := by
  simp only [netAfter, List.foldl_append]; cases a <;> rfl

theorem snoc_induction {β : Type} {P : List β → Prop} (nil : P []) (snoc : ∀ l a, P l → P (l ++ [a])) (l) : P l := by
  rw [← l.reverse_reverse]
  induction l.reverse with
  | nil => exact nil
  | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem joined_append (h h' i) : joined (h ++ h') i = (joined h i).or (joined h' i) := List.findSome?_append
@[simp] theorem joined_join (h j a b i) : joined (h ++ [.join j a b]) i = (joined h i).or (if j = i then some (a, b) else none) := by
  rw [joined_append]; simp only [joined, List.findSome?_singleton]
@[simp] theorem joined_send (h j m i) : joined (h ++ [.send j m]) i = joined h i := by rw [joined_append]; exact Option.or_none
@[simp] theorem joined_deliver (h j k i) : joined (h ++ [.deliver j k]) i = joined h i := by rw [joined_append]; exact Option.or_none
theorem joined_mono {h i} (h') (e : (joined h i).isSome = true) : (joined (h ++ h') i).isSome = true := by
  simp [joined_append, e]
theorem allJoined_iff {c h} : allJoined c h = true ↔ ∀ i, c ≠ some i → (joined h i).isSome = true := decide_eq_true_iff

theorem send_proc (N : Net α) (c j m) : (N.send c j m).proc = N.proc := by cases c <;> rfl
theorem deliver_proc (N : Net α) (i j) : (N.deliver i j).proc = N.proc := by
  unfold Net.deliver; cases (N.sent i j)[(N.arrived i j).length]? <;> rfl

theorem proc_eq (c) (code : Party → Bits → Bits → Proc α) (h i) :
    (netAfter c code h).proc i = if c = some i then none else (joined h i).map fun x => code i x.1 x.2 := by
  induction h using snoc_induction with
  | nil => split <;> rfl
  | snoc l a ih =>
    rw [netAfter_snoc]
    cases a with
    | send j m => rw [act, send_proc, ih, joined_send]
    | deliver j k => rw [act, deliver_proc, ih, joined_deliver]
    | join j a b =>
      simp only [act, Net.join, joined_join]
      by_cases e : i = j
      · subst e; rw [ih]; by_cases hc : c = some i <;> cases joined l i <;> simp [hc]
      · simp [e, Ne.symm e, ih]

/-- A corrupt party cannot join, and a second `join` has no effect. -/
theorem join_idle {c} (code : Party → Bits → Bits → Proc α) {h i} (e : c = some i ∨ (joined h i).isSome = true) (p) :
    (netAfter c code h).join c i p = netAfter c code h := by
  refine congrArg (Net.mk · _) (funext fun j => ?_)
  split
  next x =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (e.resolve_left x.2)
    show _ = (netAfter c code h).proc j
    rw [x.1, proc_eq, ite_eq_right x.2, hy]; rfl
  next => rfl

theorem netAfter_congr {c} {code code' : Party → Bits → Bits → Proc α} {h}
    (e : ∀ i, c ≠ some i → (joined h i).isSome = true → code i = code' i) : netAfter c code h = netAfter c code' h := by
  induction h using snoc_induction with
  | nil => rfl
  | snoc l a ih =>
    rw [netAfter_snoc, netAfter_snoc, ih fun i x y => e i x (joined_mono _ y)]
    cases a with
    | join j a b =>
      by_cases hc : c = some j
      · simp only [act, join_idle _ (.inl hc)]
      · simp only [act, e j hc (by simp)]
    | _ => rfl

/-! ## Two runs that differ in the first message of a channel -/

def Twin (R : Bits → Bits → Prop) (l l' : List Bits) : Prop := (l = [] ∧ l' = []) ∨ ∃ m m' t, l = m :: t ∧ l' = m' :: t ∧ R m m'

def string (f : Party → Seed × Seed) (i j : Party) : Seed := if j = i + 2 then (f i).1 else (f i).2

def Heads (c : Option Party) (f f' : Party → Seed × Seed) (J : Party → Prop) (i j : Party) (m m' : Bits) : Prop :=
  if c = some i then m = m' else J i ∧ m = toBits (string f i j) ∧ m' = toBits (string f' i j)

/-- What `j` may receive from `i` in the two runs. -/
def Received (c : Option Party) (f f' : Party → Seed × Seed) (i j : Party) (a a' : Seed) : Prop :=
  if c = some i then a = a' else a = string f i j ∧ a' = string f' i j

variable {c : Option Party} {f f' : Party → Seed × Seed} {J : Party → Prop} {π π' : Protocol} {X X' : Party → Seed → Stream}

theorem Heads.spec {i j m m'} (h : Heads c f f' J i j m m') :
    m'.length = m.length ∧ (c ≠ some i → J i) ∧ Received c f f' i j (ofBits 256 m) (ofBits 256 m') := by
  unfold Heads at h; unfold Received
  split at h
  next e => subst h; simp [e]
  next e => obtain ⟨x, rfl, rfl⟩ := h; simp [e, x]

def Bodies (c : Option Party) (f f' : Party → Seed × Seed) (π π' : Protocol) (X X' : Party → Seed → Stream) : Prop :=
  ∀ i ident input a a' b b', c ≠ some i → Received c f f' (i + 2) i a a' → Received c f f' (i + 1) i b b' →
    π i ident input (X i ((f i).1 ^^^ a)) (X (i + 1) ((f i).2 ^^^ b)) =
      π' i ident input (X' i ((f' i).1 ^^^ a')) (X' (i + 1) ((f' i).2 ^^^ b'))

theorem run_twin (hb : (∀ i, c ≠ some i → J i) → Bodies c f f' π π' X X') {i} (hi : c ≠ some i) (ji : J i) (ident input) {p p' n n'}
    (hp : Twin (Heads c f f' J (i + 2) i) p p') (hn : Twin (Heads c f f' J (i + 1) i) n n') : ∃ t : Trace Result,
    (π.start X (f i) i ident input).run p n = ⟨toBits (f i).1 :: t.toPrev, toBits (f i).2 :: t.toNext, t.status⟩ ∧
    (π'.start X' (f' i) i ident input).run p' n' = ⟨toBits (f' i).1 :: t.toPrev, toBits (f' i).2 :: t.toNext, t.status⟩ := by
  obtain ⟨rfl, rfl⟩ | ⟨a, a', p, rfl, rfl, ha⟩ := hp
  · exact ⟨⟨[], [], .waiting⟩, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ | ⟨b, b', n, rfl, rfl, hb'⟩ := hn
  · exact ⟨⟨[], [], .waiting⟩, rfl, rfl⟩
  have all (j) (hj : c ≠ some j) : J j := by
    obtain rfl | rfl | rfl := (by decide : ∀ i j : Party, j = i ∨ j = i + 2 ∨ j = i + 1) i j
    · exact ji
    · exact ha.spec.2.1 hj
    · exact hb'.spec.2.1 hj
  simp only [Protocol.start, Proc.run, receive, ha.spec.1, hb'.spec.1, hb all i ident input _ _ _ _ hi ha.spec.2.2 hb'.spec.2.2]
  exact ⟨_, rfl, rfl⟩

abbrev net (c : Option Party) (π : Protocol) (X : Party → Seed → Stream) (f : Party → Seed × Seed) (h : List Action) : Net Result :=
  netAfter c (fun i => π.start X (f i) i) h

theorem sent_twin (hb : (∀ i, c ≠ some i → J i) → Bodies c f f' π π' X X') {h} (hJ : ∀ i, (joined h i).isSome = true → J i)
    (ha : ∀ i j, Twin (Heads c f f' J i j) ((net c π X f h).arrived i j) ((net c π' X' f' h).arrived i j)) (i) :
    ((net c π X f h).trace i).status = ((net c π' X' f' h).trace i).status ∧
    ∀ j, Twin (Heads c f f' J i j) ((net c π X f h).sent i j) ((net c π' X' f' h).sent i j) := by
  simp only [Net.sent, Net.trace, proc_eq]
  by_cases hi : c = some i
  · simp [hi, Twin]
  cases e : joined h i with
  | none => simp [Twin]
  | some x =>
    have ji := hJ i (by rw [e]; rfl)
    obtain ⟨t, e1, e2⟩ := run_twin hb hi ji x.1 x.2 (ha _ _) (ha _ _)
    simp only [ite_eq_right hi, Option.map_some, Option.elim_some, e1, e2, true_and]
    intro j
    split
    next x => exact .inr ⟨_, _, _, rfl, rfl, by simp [Heads, string, hi, ji, x]⟩
    next x =>
      split
      · exact .inr ⟨_, _, _, rfl, rfl, by simp [Heads, string, hi, ji, x]⟩
      · exact .inl ⟨rfl, rfl⟩

theorem arrived_twin (hb : (∀ i, c ≠ some i → J i) → Bodies c f f' π π' X X') {h} (hJ : ∀ i, (joined h i).isSome = true → J i) :
    ∀ i j, Twin (Heads c f f' J i j) ((net c π X f h).arrived i j) ((net c π' X' f' h).arrived i j) := by
  induction h using snoc_induction with
  | nil => exact fun _ _ => .inl ⟨rfl, rfl⟩
  | snoc l a ih =>
    have hJ' (i) (e) := hJ i (joined_mono (h := l) [a] e)
    have ha := ih hJ'
    have hs := fun i => (sent_twin hb hJ' ha i).2
    simp only [net, netAfter_snoc] at ha hs ⊢
    generalize netAfter c (fun i => π.start X (f i) i) l = N at ha hs
    generalize netAfter c (fun i => π'.start X' (f' i) i) l = N' at ha hs
    have push {i j m m'} (x : Twin (Heads c f f' J i j) (N.arrived i j ++ [m]) (N'.arrived i j ++ [m'])) (i' j') :
        Twin (Heads c f f' J i' j') ((N.push i j m).arrived i' j') ((N'.push i j m').arrived i' j') := by
      simp only [Net.push]; split
      next e => rw [e.1, e.2]; exact x
      next => exact ha _ _
    cases a with
    | join => exact ha
    | send j m =>
      cases c with
      | none => exact ha
      | some i =>
        refine push ?_
        obtain ⟨e, e'⟩ | ⟨_, _, _, e, e', r⟩ := ha i j <;> rw [e, e']
        · exact .inr ⟨_, _, _, rfl, rfl, by simp [Heads]⟩
        · exact .inr ⟨_, _, _, rfl, rfl, r⟩
    | deliver i j =>
      simp only [act, Net.deliver]
      obtain ⟨e, e'⟩ | ⟨m, m', t, e, e', r⟩ := hs i j <;> rw [e, e']
      · exact ha
      obtain ⟨e, e'⟩ | ⟨_, _, u, e, e', r'⟩ := ha i j <;> rw [e, e']
      · exact push (m := m) (m' := m') (by rw [e, e']; exact .inr ⟨_, _, _, rfl, rfl, r⟩)
      simp only [List.length_cons, List.getElem?_cons_succ]
      cases t[u.length]? with
      | none => exact ha
      | some x => exact push (by rw [e, e']; exact .inr ⟨_, _, _, rfl, rfl, r'⟩)

theorem view_congr {h} (hf : ∀ i j, c = some j → string f i j = string f' i j) (hb : allJoined c h = true → Bodies c f f' π π' X X') :
    (net c π X f h).view c = (net c π' X' f' h).view c := by
  have hb' := hb ∘ allJoined_iff.2
  have hs := sent_twin (h := h) hb' (fun _ => id) (arrived_twin hb' fun _ => id)
  simp only [Net.view, View.mk.injEq]
  refine ⟨funext fun i => funext fun j => ?_, funext fun i => (hs i).1⟩
  obtain ⟨e, e'⟩ | ⟨m, m', t, e, e', r⟩ := (hs i).2 j <;> rw [e, e']
  split
  next x =>
    unfold Heads at r; split at r
    · rw [r]
    · rw [r.2.1, r.2.2, hf i j x]
  next => simp only [List.map_cons, r.spec.1]

end Faest.Rep3.E2E.SetUp
