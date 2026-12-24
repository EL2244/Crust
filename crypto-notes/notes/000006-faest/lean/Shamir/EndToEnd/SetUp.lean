import Shamir.EndToEnd.Defs
import Rep3.EndToEnd.SetUp
/-! The set-up: the strings between honest members matter only through the seeds, and nobody passes it until all have joined. -/
namespace Faest.Shamir.E2E.SetUp
open Rep3 (K Output)
open Rep3.E2E.SetUp (snoc_induction Twin)
open List (finRange)
variable {n : Nat} {α : Type}

def netAfter (c : Members n) (code : Fin n → Bits → Input → Proc n α) (h : List (Action n)) : Net n α :=
  h.foldl (fun (N : Net n α) a => N.act c code a) {}

theorem netAfter_snoc (c) (code : Fin n → Bits → Input → Proc n α) (h a) :
    netAfter c code (h ++ [a]) = (netAfter c code h).act c code a := by
  simp only [netAfter, List.foldl_append]; rfl

theorem joined_append (h h' : List (Action n)) (i) : joined (h ++ h') i = (joined h i).or (joined h' i) := List.findSome?_append
@[simp] theorem joined_join (h : List (Action n)) (j a b i) :
    joined (h ++ [.join j a b]) i = (joined h i).or (if j = i then some (a, b) else none) := by
  rw [joined_append]; simp only [joined, List.findSome?_singleton]
@[simp] theorem joined_send (h : List (Action n)) (c j m i) : joined (h ++ [.send c j m]) i = joined h i := by
  rw [joined_append]; exact Option.or_none
@[simp] theorem joined_deliver (h : List (Action n)) (j k i) : joined (h ++ [.deliver j k]) i = joined h i := by
  rw [joined_append]; exact Option.or_none
theorem joined_mono {h : List (Action n)} {i} (h') (e : (joined h i).isSome = true) : (joined (h ++ h') i).isSome = true := by
  simp [joined_append, e]
theorem allJoined_iff {c : Members n} {h} : allJoined c h = true ↔ ∀ i, c i = false → (joined h i).isSome = true := by
  simp only [allJoined, List.all_eq_true, List.mem_finRange, true_imp_iff]
  exact forall_congr' fun i => by cases c i <;> simp

theorem proc_eq (c) (code : Fin n → Bits → Input → Proc n α) (h i) :
    (netAfter c code h).proc i = if c i then none else (joined h i).map fun x => code i x.1 x.2 := by
  induction h using snoc_induction with
  | nil => split <;> rfl
  | snoc l a ih =>
    rw [netAfter_snoc]
    cases a with
    | send c' j m => rw [joined_send, ← ih]; simp only [Net.act]; split <;> rfl
    | deliver j k =>
      rw [joined_deliver, ← ih]; simp only [Net.act]
      cases (((netAfter c code l).trace j).sent k)[((netAfter c code l).arrived j k).length]? <;> rfl
    | join j a b =>
      simp only [Net.act, joined_join]
      by_cases e : i = j
      · subst e; rw [ih]; cases hc : c i <;> cases joined l i <;> simp
      · simp [e, Ne.symm e, ih]

/-- A corrupt member cannot join, and a second join has no effect. -/
theorem join_idle {c} (code code' : Fin n → Bits → Input → Proc n α) {h i} (e : c i = true ∨ (joined h i).isSome = true) (a b) :
    (netAfter c code h).act c code' (.join i a b) = netAfter c code h := by
  refine congrArg (Net.mk · _) (funext fun j => ?_)
  split
  next x =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (e.resolve_left (by simp [x.2]))
    show _ = (netAfter c code h).proc j
    rw [x.1, proc_eq, x.2, hy]; rfl
  next => rfl

theorem netAfter_congr {c} {code code' : Fin n → Bits → Input → Proc n α} {h}
    (e : ∀ i, c i = false → (joined h i).isSome = true → code i = code' i) : netAfter c code h = netAfter c code' h := by
  induction h using snoc_induction with
  | nil => rfl
  | snoc l a ih =>
    rw [netAfter_snoc, netAfter_snoc, ih fun i x y => e i x (joined_mono _ y)]
    cases a with
    | join j a b =>
      cases hc : c j
      · simp only [Net.act, e j hc (by simp)]
      · rw [join_idle _ _ (.inl hc), join_idle _ _ (.inl hc)]
    | _ => rfl

/-! ## Two runs that differ in the first message of a channel -/

variable {c : Members n} {ids : List (StreamId n)} {f f' : Fin n → StreamId n → Seed} {J : Fin n → Prop} {π π' : Protocol n}
  {X X' : StreamId n → Seed → Rep3.Stream}

def Pair (c : Members n) (ids : List (StreamId n)) (f f' : Fin n → StreamId n → Seed) (J : Fin n → Prop) (i j : Fin n)
    (l l' : List Msg) : Prop :=
  if i = j ∨ c i = true then l = l' else
    (l = [] ∧ l' = []) ∨ ∃ t, l = strings ids (f i) i j :: t ∧ l' = strings ids (f' i) i j :: t ∧ J i

def Received (c : Members n) (ids : List (StreamId n)) (f f' : Fin n → StreamId n → Seed) (i : Fin n) (a a' : Fin n → Msg) : Prop :=
  ∀ j, j ≠ i → if c j then a j = a' j else a j = strings ids (f j) j i ∧ a' j = strings ids (f' j) j i

def Bodies (c : Members n) (ids : List (StreamId n)) (f f' : Fin n → StreamId n → Seed) (π π' : Protocol n)
    (X X' : StreamId n → Seed → Rep3.Stream) : Prop :=
  ∀ i ident input a a', c i = false → Received c ids f f' i a a' →
    π i ident input (fun s => X s (seedOf ids (f i) i a s)) = π' i ident input fun s => X' s (seedOf ids (f' i) i a' s)

theorem run_round (send wait) (k : (Fin n → Msg) → Proc n α) (q) : (Proc.round send wait k).run q =
    let t : Trace n α :=
      if (finRange n).all fun j => !wait j || !(q j).isEmpty then
        (k fun j => if wait j then (q j).headD [] else []).run fun j => if wait j then (q j).tail else q j
      else ⟨fun _ => [], .waiting⟩
    ⟨fun j => (send j).toList ++ t.sent j, t.status⟩ := rfl

theorem run_twin (hb : (∀ i, c i = false → J i) → Bodies c ids f f' π π' X X') {i} (hi : c i = false) (ji : J i) (ident input)
    {q q' : Fin n → List Msg} (hq : ∀ j, Pair c ids f f' J j i (q j) (q' j)) : ∃ t : Trace n Output,
    (π.start ids X (f i) i ident input).run q = ⟨fun j => (if j = i then none else some (strings ids (f i) i j)).toList ++ t.sent j, t.status⟩ ∧
    (π'.start ids X' (f' i) i ident input).run q' =
      ⟨fun j => (if j = i then none else some (strings ids (f' i) i j)).toList ++ t.sent j, t.status⟩ := by
  have emp (j) : (q' j).isEmpty = (q j).isEmpty := by
    have := hq j; unfold Pair at this; split at this
    · rw [this]
    · obtain ⟨a, b⟩ | ⟨t, a, b, -⟩ := this <;> rw [a, b] <;> rfl
  simp only [Protocol.start]
  rw [run_round _ _ _ q, run_round _ _ _ q']
  simp only [emp]
  split
  case isFalse => exact ⟨⟨fun _ => [], .waiting⟩, rfl, rfl⟩
  next full =>
  have ne (j) (hj : j ≠ i) : q j ≠ [] := by
    have := List.all_eq_true.1 full j (List.mem_finRange j)
    simpa [hj] using this
  have shape (j) (hj : j ≠ i) (hc : c j = false) : ∃ t, q j = strings ids (f j) j i :: t ∧ q' j = strings ids (f' j) j i :: t ∧ J j := by
    have := hq j; unfold Pair at this
    rw [ite_eq_right (by simp [hj, hc])] at this
    exact this.resolve_left fun x => ne j hj x.1
  have same (j) (hj : j = i ∨ c j = true) : q j = q' j := by have := hq j; unfold Pair at this; rwa [ite_eq_left hj] at this
  have all (j) (hj : c j = false) : J j := by
    by_cases e : j = i
    · exact e ▸ ji
    · obtain ⟨_, _, _, x⟩ := shape j e hj; exact x
  have tails : (fun j => if decide (j ≠ i) = true then (q' j).tail else q' j) = fun j => if decide (j ≠ i) = true then (q j).tail else q j := by
    funext j
    by_cases e : j = i
    · rw [same j (.inl e)]
    cases hc : c j
    · obtain ⟨t, a, b, -⟩ := shape j e hc; simp [a, b, e]
    · rw [same j (.inr hc)]
  have body := hb all i ident input (fun j => if decide (j ≠ i) = true then (q j).headD [] else [])
    (fun j => if decide (j ≠ i) = true then (q' j).headD [] else []) hi fun j e => by
      cases hc : c j
      · obtain ⟨t, a, b, -⟩ := shape j e hc; simp [a, b, e]
      · simp [same j (.inr hc)]
  rw [tails, ← body]
  exact ⟨_, rfl, rfl⟩

abbrev net (c : Members n) (ids : List (StreamId n)) (π : Protocol n) (X : StreamId n → Seed → Rep3.Stream) (f : Fin n → StreamId n → Seed)
    (h : List (Action n)) : Net n Output :=
  netAfter c (fun i => π.start ids X (f i) i) h

theorem sent_twin (hb : (∀ i, c i = false → J i) → Bodies c ids f f' π π' X X') {h} (hJ : ∀ i, (joined h i).isSome = true → J i)
    (ha : ∀ i j, Pair c ids f f' J i j ((net c ids π X f h).arrived i j) ((net c ids π' X' f' h).arrived i j)) (i) :
    ((net c ids π X f h).trace i).status = ((net c ids π' X' f' h).trace i).status ∧
    ∀ j, Pair c ids f f' J i j (((net c ids π X f h).trace i).sent j) (((net c ids π' X' f' h).trace i).sent j) := by
  simp only [Net.trace, proc_eq]
  cases hi : c i
  case true => simp [Pair, hi]
  cases e : joined h i with
  | none => simp [Pair]
  | some x =>
    have ji := hJ i (by rw [e]; rfl)
    obtain ⟨t, e1, e2⟩ := run_twin hb hi ji x.1 x.2 (q := fun j => (net c ids π X f h).arrived j i)
      (q' := fun j => (net c ids π' X' f' h).arrived j i) fun j => ha j i
    simp only [Bool.false_eq_true, ite_false, Option.map_some, Option.elim_some, e1, e2, true_and]
    intro j
    unfold Pair
    by_cases x : i = j
    · subst x; simp
    · rw [ite_eq_right (by simp [x, hi])]
      exact .inr ⟨t.sent j, by simp [Ne.symm x], by simp [Ne.symm x], ji⟩

theorem arrived_twin (hb : (∀ i, c i = false → J i) → Bodies c ids f f' π π' X X') {h} (hJ : ∀ i, (joined h i).isSome = true → J i) :
    ∀ i j, Pair c ids f f' J i j ((net c ids π X f h).arrived i j) ((net c ids π' X' f' h).arrived i j) := by
  induction h using snoc_induction with
  | nil => intro i j; unfold Pair; split; rfl; exact .inl ⟨rfl, rfl⟩
  | snoc l a ih =>
    have hJ' (i) (e) := hJ i (joined_mono (h := l) [a] e)
    have ha := ih hJ'
    have hs := fun i => (sent_twin hb hJ' ha i).2
    simp only [net, netAfter_snoc] at ha hs ⊢
    generalize netAfter c (fun i => π.start ids X (f i) i) l = N at ha hs
    generalize netAfter c (fun i => π'.start ids X' (f' i) i) l = N' at ha hs
    have push {i j m m'} (x : Pair c ids f f' J i j (N.arrived i j ++ [m]) (N'.arrived i j ++ [m'])) (i' j') :
        Pair c ids f f' J i' j' ((N.push i j m).arrived i' j') ((N'.push i j m').arrived i' j') := by
      simp only [Net.push]; split
      next e => rw [e.1, e.2]; exact x
      next => exact ha _ _
    cases a with
    | join => exact ha
    | send i j m =>
      simp only [Net.act]; split
      next hc =>
        refine push ?_
        have := ha i j; unfold Pair at this ⊢
        rw [ite_eq_left (.inr hc)] at this ⊢; rw [this]
      next => exact ha
    | deliver i j =>
      simp only [Net.act]
      have s := hs i j; have r := ha i j
      unfold Pair at s r
      by_cases e : i = j ∨ c i = true
      · rw [ite_eq_left e] at s r
        rw [← s, ← r]
        cases ((N.trace i).sent j)[(N.arrived i j).length]? with
        | none => exact ha
        | some x => exact push (by unfold Pair; rw [ite_eq_left e, r])
      rw [ite_eq_right e] at s r
      obtain ⟨e1, e2⟩ | ⟨t, e1, e2, ji⟩ := s <;> rw [e1, e2]
      · exact ha
      obtain ⟨e3, e4⟩ | ⟨u, e3, e4, -⟩ := r <;> rw [e3, e4]
      · exact push (by unfold Pair; rw [ite_eq_right e, e3, e4]; exact .inr ⟨_, rfl, rfl, ji⟩)
      simp only [List.length_cons, List.getElem?_cons_succ]
      cases t[u.length]? with
      | none => exact ha
      | some x => exact push (by unfold Pair; rw [ite_eq_right e, e3, e4]; exact .inr ⟨_, rfl, rfl, ji⟩)

theorem strings_length (g g' : StreamId n → Seed) (i j) : (strings ids g i j).length = (strings ids g' i j).length := by
  simp [strings, List.length_flatMap]

theorem view_congr {h} (hf : ∀ i j, c j = true → strings ids (f i) i j = strings ids (f' i) i j)
    (hb : allJoined c h = true → Bodies c ids f f' π π' X X') :
    (net c ids π X f h).view c = (net c ids π' X' f' h).view c := by
  have hb' := hb ∘ allJoined_iff.2
  have hs := sent_twin (h := h) hb' (fun _ => id) (arrived_twin hb' fun _ => id)
  simp only [Net.view, View.mk.injEq]
  refine ⟨funext fun i => funext fun j => ?_, funext fun i => (hs i).1⟩
  have s := (hs i).2 j
  unfold Pair at s; split at s
  · rw [s]
  obtain ⟨e, e'⟩ | ⟨t, e, e', -⟩ := s <;> rw [e, e']
  split
  next x => rw [hf i j x]
  next => simp only [List.map_cons, List.map_const', strings_length (f i) (f' i)]

end Faest.Shamir.E2E.SetUp
