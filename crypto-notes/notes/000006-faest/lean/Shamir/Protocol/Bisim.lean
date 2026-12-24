import Shamir.Protocol.Defs
/-! Two networks whose messages are related one by one. -/
namespace Faest.Shamir.Lock
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat} {α : Type}

def Rel (P : Nat → Msg → Msg → Prop) (q q' : List Msg) : Prop :=
  q.length = q'.length ∧ ∀ k m m', q[k]? = some m → q'[k]? = some m' → P k m m'

theorem Rel.nil {P} : Rel P [] [] := ⟨rfl, by simp⟩

theorem Rel.snoc {P q q' m m'} (h : Rel P q q') (p : P q.length m m') : Rel P (q ++ [m]) (q' ++ [m']) := by
  refine ⟨by simp [h.1], fun k x y hx hy => ?_⟩
  by_cases l : k < q.length
  · rw [List.getElem?_append_left l] at hx
    rw [List.getElem?_append_left (h.1 ▸ l)] at hy
    exact h.2 k x y hx hy
  · have b := (List.getElem?_eq_some_iff.1 hx).1
    have e : k = q.length := by simp at b; omega
    subst e
    rw [List.getElem?_concat_length] at hx
    rw [h.1, List.getElem?_concat_length] at hy
    cases hx; cases hy; exact p

theorem Rel.cons {P q q' m m'} (p : P 0 m m') (h : Rel (fun k => P (k + 1)) q q') : Rel P (m :: q) (m' :: q') := by
  refine ⟨by simp [h.1], fun k x y hx hy => ?_⟩
  cases k with
  | zero => simp at hx hy; subst hx hy; exact p
  | succ k => exact h.2 k x y (by simpa using hx) (by simpa using hy)

theorem Rel.tail {P q q'} (h : Rel P q q') : Rel (fun k => P (k + 1)) q.tail q'.tail :=
  ⟨by simp [h.1], fun k x y hx hy => h.2 (k + 1) x y (by simpa using hx) (by simpa using hy)⟩

theorem Rel.mono {P Q : Nat → Msg → Msg → Prop} {q q'} (h : Rel P q q') (f : ∀ k m m', P k m m' → Q k m m') : Rel Q q q' :=
  ⟨h.1, fun k m m' a b => f k m m' (h.2 k m m' a b)⟩

theorem Rel.head {P q q'} (h : Rel P q q') (ne : q.isEmpty = false) : P 0 (q.headD []) (q'.headD []) := by
  cases q with
  | nil => cases ne
  | cons m q => cases q' with
    | nil => cases h.1
    | cons m' q' => exact h.2 0 m m' rfl rfl

theorem Rel.isEmpty {P q q'} (h : Rel P q q') : q'.isEmpty = q.isEmpty := by
  have := h.1; cases q <;> cases q' <;> simp_all

theorem Rel.map_eq {P q q'} {β : Type} (h : Rel P q q') (f : Msg → β) (e : ∀ k m m', P k m m' → f m = f m') : q.map f = q'.map f := by
  refine List.ext_getElem (by simp [h.1]) fun k a b => ?_
  simp only [List.length_map] at a b
  simp only [List.getElem_map]
  exact e k _ _ (h.2 k _ _ (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem b))

theorem Rel.eq {P q q'} (h : Rel P q q') (e : ∀ k m m', P k m m' → m = m') : q = q' := by simpa using h.map_eq id e

theorem Rel.refl (q : List Msg) : Rel (fun _ m m' => m = m') q q := ⟨rfl, fun _ _ _ a b => Option.some.inj (a.symm.trans b)⟩

def netAfter (corrupt : Members n) (code : Fin n → Bits → Input → Proc n α) (h : List (Action n)) : Net n α :=
  h.foldl (fun (N : Net n α) a => N.act corrupt code a) {}

theorem queue_append (h g : List (Action n)) (c j) : queue (h ++ g) c j = queue h c j ++ queue g c j := by simp [queue]

theorem joined_append (h g : List (Action n)) (i) : joined (h ++ g) i = (joined h i).or (joined g i) := by
  simp [joined, List.findSome?_append]

theorem snoc_ind {β : Type} {Q : List β → Prop} (nil : Q []) (snoc : ∀ l a, Q l → Q (l ++ [a])) (l) : Q l := by
  have (l : List β) : Q l.reverse := by
    induction l with
    | nil => exact nil
    | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih
  simpa using this l.reverse

theorem netAfter_snoc (corrupt : Members n) (code : Fin n → Bits → Input → Proc n α) (h a) :
    netAfter corrupt code (h ++ [a]) = (netAfter corrupt code h).act corrupt code a := by simp [netAfter]

theorem proc_eq (corrupt : Members n) (code : Fin n → Bits → Input → Proc n α) (h i) :
    (netAfter corrupt code h).proc i = if corrupt i then none else (joined h i).map fun x => code i x.1 x.2 := by
  induction h using snoc_ind with
  | nil => simp [netAfter, joined]
  | snoc h a ih =>
    rw [netAfter_snoc, joined_append]
    cases a with
    | join j ident input =>
      simp only [Net.act]
      by_cases e : i = j
      · subst e
        have : joined [Action.join i ident input] i = some (ident, input) := by simp [joined]
        rw [this, ih]
        cases corrupt i <;> cases joined h i <;> simp
      · have : joined [Action.join j ident input] i = none := by simp [joined, Ne.symm e]
        simp [e, ih, this]
    | send c j m =>
      have : joined [Action.send c j m] i = none := by simp [joined]
      simp only [Net.act, this, Option.or_none]; split <;> exact ih
    | deliver c j =>
      have : joined [Action.deliver c j] i = none := by simp [joined]
      simp only [Net.act, this, Option.or_none]
      cases (((netAfter corrupt code h).trace c).sent j)[((netAfter corrupt code h).arrived c j).length]? <;> exact ih

section
variable (corrupt : Members n) (code code' : Fin n → Bits → Input → Proc n α) (H : List (Action n))
  (P : Fin n → Fin n → Nat → Msg → Msg → Prop) (St : Fin n → Status α → Status α → Prop)

theorem bisim (wait : ∀ i, St i .waiting .waiting)
    (bad : ∀ c j k m, corrupt c = true → (queue H c j)[k]? = some m → P c j k m m)
    (step : ∀ i x, corrupt i = false → joined H i = some x → ∀ q q' : Fin n → List Msg, (∀ j, Rel (P j i) (q j) (q' j)) →
      (∀ j, Rel (P i j) (((code i x.1 x.2).run q).sent j) (((code' i x.1 x.2).run q').sent j)) ∧
      St i ((code i x.1 x.2).run q).status ((code' i x.1 x.2).run q').status) (i) :
    (∀ j, Rel (P i j) (((netAfter corrupt code H).trace i).sent j) (((netAfter corrupt code' H).trace i).sent j)) ∧
      St i ((netAfter corrupt code H).trace i).status ((netAfter corrupt code' H).trace i).status := by
  have tr (h) (s : h <+: H) (r : ∀ i j, Rel (P i j) ((netAfter corrupt code h).arrived i j) ((netAfter corrupt code' h).arrived i j)) (i) :
      (∀ j, Rel (P i j) (((netAfter corrupt code h).trace i).sent j) (((netAfter corrupt code' h).trace i).sent j)) ∧
      St i ((netAfter corrupt code h).trace i).status ((netAfter corrupt code' h).trace i).status := by
    simp only [Net.trace, proc_eq]
    cases c : corrupt i
    · cases e : joined h i with
      | none => exact ⟨fun _ => .nil, wait i⟩
      | some x =>
        obtain ⟨g, rfl⟩ := s
        exact step i x c (by rw [joined_append, e]; rfl) _ _ fun j => r j i
    · exact ⟨fun _ => .nil, wait i⟩
  have inv (h) : h <+: H → (∀ i j, Rel (P i j) ((netAfter corrupt code h).arrived i j) ((netAfter corrupt code' h).arrived i j)) ∧
      ∀ c j, corrupt c = true → (netAfter corrupt code h).arrived c j = queue h c j := by
    induction h using snoc_ind with
    | nil => exact fun _ => ⟨fun _ _ => .nil, fun _ _ _ => rfl⟩
    | snoc h a ih =>
      intro s
      have s' := (List.prefix_append h [a]).trans s
      obtain ⟨r, cq⟩ := ih s'
      have t := tr h s' r
      rw [netAfter_snoc, netAfter_snoc]
      cases a with
      | join j ident input => exact ⟨r, fun c j hc => by rw [queue_append]; simpa [queue, Net.act] using cq c j hc⟩
      | send c j m =>
        simp only [Net.act]
        cases hc : corrupt c
        · refine ⟨r, fun c' j' hc' => ?_⟩
          have : c ≠ c' := fun e => by simp_all
          rw [queue_append]; simpa [queue, this] using cq c' j' hc'
        · simp only [ite_true, Net.push]
          refine ⟨fun i' j' => ?_, fun c' j' hc' => ?_⟩
          · split
            · rename_i e
              obtain ⟨rfl, rfl⟩ := e
              refine (r _ _).snoc (bad _ _ _ _ hc ?_)
              obtain ⟨g, rfl⟩ := s
              rw [cq _ _ hc, queue_append, queue_append]
              simp [queue]
            · exact r _ _
          · rw [queue_append]
            split
            · rename_i e
              obtain ⟨rfl, rfl⟩ := e
              simp [queue, cq _ _ hc]
            · rename_i e
              have : ¬ (c = c' ∧ j = j') := fun x => e ⟨x.1.symm, x.2.symm⟩
              simpa [queue, this] using cq c' j' hc'
      | deliver i j =>
        simp only [Net.act]
        have q0 (c' j') : queue (h ++ [.deliver i j]) c' j' = queue h c' j' := by rw [queue_append]; simp [queue]
        simp only [q0]
        have l := (r i j).1
        have tl := ((t i).1 j)
        cases e : (((netAfter corrupt code h).trace i).sent j)[((netAfter corrupt code h).arrived i j).length]? with
        | none =>
          have : (((netAfter corrupt code' h).trace i).sent j)[((netAfter corrupt code' h).arrived i j).length]? = none := by
            rw [List.getElem?_eq_none_iff] at e ⊢; have := tl.1; omega
          rw [this]; exact ⟨r, cq⟩
        | some m =>
          have b := (List.getElem?_eq_some_iff.1 e).1
          have e' := List.getElem?_eq_getElem (l := ((netAfter corrupt code' h).trace i).sent j)
            (i := ((netAfter corrupt code' h).arrived i j).length) (by have := tl.1; omega)
          rw [e']
          simp only [Option.elim, Net.push]
          refine ⟨fun i' j' => ?_, fun c' j' hc' => ?_⟩
          · split
            · rename_i x
              obtain ⟨rfl, rfl⟩ := x
              exact (r _ _).snoc (tl.2 _ _ _ e (by rw [l]; exact e'))
            · exact r _ _
          · split
            · rename_i x
              obtain ⟨rfl, rfl⟩ := x
              simp [Net.trace, proc_eq, hc'] at e
            · exact cq _ _ hc'
  exact tr H List.prefix_rfl (inv H List.prefix_rfl).1 i
end

theorem seedOf_congr (ids : List (StreamId n)) (fresh i) {a b : Fin n → Msg} (h : ∀ j, j ≠ i → a j = b j) :
    seedOf ids fresh i a = seedOf ids fresh i b := by
  funext s
  simp only [seedOf]
  congr 2 <;> funext j <;> split <;> simp_all

theorem name_inj {a b : Bits} (h : a.map (GF.ofBool : Bool → K) = b.map GF.ofBool) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih => cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq] at h
      have : x = y := by
        have := h.1
        revert this; cases x <;> cases y <;> decide
      rw [this, ih h.2]

theorem identOf_eq {corrupt : Members n} {H : List (Action n)} {i ident} (hi : corrupt i = false)
    (h : ∀ j, corrupt j = false → (joined H j).map (·.1) = some ident) : identOf corrupt H = ident := by
  unfold identOf
  cases e : (finRange n).findSome? fun i => if corrupt i then none else (joined H i).map (·.1) with
  | none =>
    have := List.findSome?_eq_none_iff.1 e i (List.mem_finRange i)
    simp [hi, h i hi] at this
  | some x =>
    obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some e
    cases c : corrupt j
    · simp [c, h j c] at hj; simp [hj]
    · simp [c] at hj

def first (E : Setting n) (ids : List (StreamId n)) (H : List (Action n)) (i j : Fin n) : Msg :=
  if E.corrupt j then (queue H j i).headD [] else strings ids (E.fresh j) j i

def Early (E : Setting n) (ids : List (StreamId n)) (H : List (Action n)) (Q : Fin n → Fin n → Nat → Msg → Msg → Prop) (i j : Fin n) :
    Nat → Msg → Msg → Prop
  | 0, m, m' => m = m' ∧ m = first E ids H j i ∧ (E.corrupt i = true → queue H i j ≠ [])
  | 1, m, m' => m = m' ∧ (E.corrupt i = false →
      ∃ x, joined H i = some x ∧ m = x.1.map GF.ofBool ∧ ∀ c, E.corrupt c = true → queue H c i ≠ [])
  | k + 2, m, m' => Q i j k m m'

theorem start_bisim (E : Setting n) (ids : List (StreamId n)) (H : List (Action n)) (π π' : Protocol n) (ex ex' : StreamId n → Seed → Stream)
    (Q : Fin n → Fin n → Nat → Msg → Msg → Prop) (St : Fin n → Status Output → Status Output → Prop)
    (wait : ∀ i, St i .waiting .waiting) (stop : ∀ i, St i .stopped .stopped)
    (bad : ∀ c j k m, E.corrupt c = true → (sentOf H c j)[k]? = some m → Q c j k m m)
    (see : ∀ i j k m m', Q i j k m m' → if E.corrupt j then m = m' else m.length = m'.length)
    (step : Ready E H → ∀ i, E.corrupt i = false → ∀ q q' : Fin n → List Msg, (∀ j, Rel (Q j i) (q j) (q' j)) →
      let t := (π i (identOf E.corrupt H) (inputOf H i) fun s => ex s (seedOf ids (E.fresh i) i (first E ids H i) s)).run q
      let t' := (π' i (identOf E.corrupt H) (inputOf H i) fun s => ex' s (seedOf ids (E.fresh i) i (first E ids H i) s)).run q'
      (∀ j, Rel (Q i j) (t.sent j) (t'.sent j)) ∧ St i t.status t'.status) :
    let v := viewAfter E.corrupt (fun i => π.start ids ex (E.fresh i) i) H
    let v' := viewAfter E.corrupt (fun i => π'.start ids ex' (E.fresh i) i) H
    v.messages = v'.messages ∧ ∀ i, St i (v.status i) (v'.status i) := by
  have main := bisim E.corrupt (fun i => π.start ids ex (E.fresh i) i) (fun i => π'.start ids ex' (E.fresh i) i) H
    (fun i j k m m' => if i = j then (E.corrupt i = true ∧ m = m') ∨ Q i j k m m' else Early E ids H Q i j k m m') St wait
    (fun c j k m hc e => by
      split
      · exact .inl ⟨hc, rfl⟩
      match k with
      | 0 =>
        refine ⟨rfl, ?_, fun _ x => by simp [x] at e⟩
        cases x : queue H c j <;> simp_all [first]
      | 1 => exact ⟨rfl, fun x => by simp [x] at hc⟩
      | k + 2 => exact bad c j k m hc (by rw [sentOf, List.getElem?_drop, Nat.add_comm]; exact e))
    (fun i x hi hx q q' r => by
      have em (j) : (q' j).isEmpty = (q j).isEmpty := (r j).isEmpty
      have one (j) (t t' : List Msg) (k : j ≠ i → Rel (fun k => Early E ids H Q i j (k + 1)) t t') (s : j = i → Rel (Q i i) t t') :
          Rel (fun k m m' => if i = j then (E.corrupt i = true ∧ m = m') ∨ Q i j k m m' else Early E ids H Q i j k m m')
            ((if j = i then none else some (strings ids (E.fresh i) i j)).toList ++ t)
            ((if j = i then none else some (strings ids (E.fresh i) i j)).toList ++ t') := by
        by_cases e : j = i
        · subst e; simpa using (s rfl).mono fun _ _ _ => .inr
        · simp only [e, Ne.symm e, ite_false, Option.toList, List.singleton_append]
          exact .cons ⟨rfl, by simp [first, hi], by simp [hi]⟩ (k e)
      simp only [Protocol.start, Proc.run, em]
      split
      case isFalse => exact ⟨fun j => one j _ _ (fun _ => .nil) fun _ => .nil, wait i⟩
      rename_i full
      have ne (j) (e : j ≠ i) : (q j).isEmpty = false := by
        simpa [e] using List.all_eq_true.1 full j (List.mem_finRange j)
      have r0 (j) (e : j ≠ i) : Rel (Early E ids H Q j i) (q j) (q' j) := by simpa [e] using r j
      have hd (j) (e : j ≠ i) := (r0 j e).head (ne j e)
      have strs (c) (hc : E.corrupt c = true) : queue H c i ≠ [] := (hd c (fun e => by simp_all)).2.2 hc
      have two (j) (t t' : List Msg) (k : Rel (Q i j) t t') :
          (j ≠ i → Rel (fun k => Early E ids H Q i j (k + 1)) ((if j = i then none else some (x.1.map GF.ofBool)).toList ++ t)
            ((if j = i then none else some (x.1.map GF.ofBool)).toList ++ t')) ∧
          (j = i → Rel (Q i i) ((if j = i then none else some (x.1.map GF.ofBool)).toList ++ t)
            ((if j = i then none else some (x.1.map GF.ofBool)).toList ++ t')) := by
        refine ⟨fun e => ?_, fun e => by subst e; simpa using k⟩
        simp only [e, ite_false, Option.toList, List.singleton_append]
        exact .cons ⟨rfl, fun _ => ⟨x, hx, rfl, strs⟩⟩ k
      have em2 (j) : (if decide (j ≠ i) = true then (q' j).tail else q' j).isEmpty = (if decide (j ≠ i) = true then (q j).tail else q j).isEmpty := by
        split
        · exact (r j).tail.isEmpty
        · exact em j
      simp only [em2]
      split
      case isFalse => exact ⟨fun j => one j _ _ (two j _ _ .nil).1 (two j _ _ .nil).2, wait i⟩
      rename_i full2
      have ne2 (j) (e : j ≠ i) : (q j).tail.isEmpty = false := by
        simpa [e] using List.all_eq_true.1 full2 j (List.mem_finRange j)
      have hd2 (j) (e : j ≠ i) := (r0 j e).tail.head (ne2 j e)
      have same : ((finRange n).all fun j => decide (j = i ∨ (if decide (j ≠ i) = true then
            (if decide (j ≠ i) = true then (q' j).tail else q' j).headD [] else []) = x.1.map GF.ofBool)) =
          (finRange n).all fun j => decide (j = i ∨ (if decide (j ≠ i) = true then
            (if decide (j ≠ i) = true then (q j).tail else q j).headD [] else []) = x.1.map GF.ofBool) := by
        congr 1; funext j
        by_cases e : j = i
        · simp [e]
        · simp only [e, ne_eq, not_false_eq_true, decide_true, ite_true, (hd2 j e).1]
      rw [same]
      split
      case isFalse => exact ⟨fun j => one j _ _ (two j _ _ .nil).1 (two j _ _ .nil).2, stop i⟩
      rename_i names
      have all (j) (hj : E.corrupt j = false) : ∃ y, joined H j = some y ∧ y.1 = x.1 ∧ ∀ c, E.corrupt c = true → queue H c j ≠ [] := by
        by_cases e : j = i
        · subst e; exact ⟨x, hx, rfl, strs⟩
        obtain ⟨y, a, b, c⟩ := (hd2 j e).2 hj
        have := List.all_eq_true.1 names j (List.mem_finRange j)
        simp only [e, ne_eq, not_false_eq_true, decide_true, ite_true, false_or, decide_eq_true_eq] at this
        exact ⟨y, a, name_inj (b.symm.trans this), c⟩
      have id : identOf E.corrupt H = x.1 := identOf_eq hi fun j hj => by obtain ⟨y, a, b, -⟩ := all j hj; simp [a, b]
      have rd : Ready E H := ⟨List.all_eq_true.2 fun j _ => by
          cases c : E.corrupt j
          · obtain ⟨y, a, -⟩ := all j c; simp [a]
          · rfl,
        fun j hj => by obtain ⟨y, a, b, -⟩ := all j hj; simp [a, b, id],
        fun c j hc hj => by obtain ⟨y, -, -, z⟩ := all j hj; exact z c hc⟩
      have inp : inputOf H i = x.2 := by simp [inputOf, hx]
      have s1 : seedOf ids (E.fresh i) i (fun j => if decide (j ≠ i) = true then (q j).headD [] else []) = seedOf ids (E.fresh i) i (first E ids H i) :=
        seedOf_congr _ _ _ fun j e => by simpa [e] using (hd j e).2.1
      have s2 : seedOf ids (E.fresh i) i (fun j => if decide (j ≠ i) = true then (q' j).headD [] else []) = seedOf ids (E.fresh i) i (first E ids H i) :=
        seedOf_congr _ _ _ fun j e => by simpa [e] using (hd j e).1.symm.trans (hd j e).2.1
      rw [s1, s2]
      have := step rd i hi (fun j => if decide (j ≠ i) = true then (if decide (j ≠ i) = true then (q j).tail else q j).tail
          else if decide (j ≠ i) = true then (q j).tail else q j)
        (fun j => if decide (j ≠ i) = true then (if decide (j ≠ i) = true then (q' j).tail else q' j).tail
          else if decide (j ≠ i) = true then (q' j).tail else q' j) fun j => by
        by_cases e : j = i
        · subst e
          simpa using (r j).mono fun _ _ _ z => by simpa [hi] using z
        · simp only [e, ne_eq, not_false_eq_true, decide_true, ite_true]
          exact (r0 j e).tail.tail
      rw [id, inp] at this
      exact ⟨fun j => one j _ _ (two j _ _ (this.1 j)).1 (two j _ _ (this.1 j)).2, this.2⟩)
  refine ⟨?_, fun i => (main i).2⟩
  funext i j
  have key (k m m') (z : if i = j then (E.corrupt i = true ∧ m = m') ∨ Q i j k m m' else Early E ids H Q i j k m m') :
      if E.corrupt j then m = m' else m.length = m'.length := by
    have e (z : m = m') : if E.corrupt j then m = m' else m.length = m'.length := by subst z; simp
    split at z
    · exact z.elim (e ·.2) (see _ _ _ _ _)
    match k with
    | 0 => exact e z.1
    | 1 => exact e z.1
    | k + 2 => exact see _ _ _ _ _ z
  show (if E.corrupt j then _ else _) = if E.corrupt j then _ else _
  split
  · rename_i c; exact ((main i).1 j).eq fun k m m' z => by simpa [c] using key k m m' z
  · rename_i c
    exact ((main i).1 j).map_eq _ fun k m m' z => by
      have := key k m m' z
      rw [ite_eq_right c] at this
      simp [List.map_const', this]

end Faest.Shamir.Lock
