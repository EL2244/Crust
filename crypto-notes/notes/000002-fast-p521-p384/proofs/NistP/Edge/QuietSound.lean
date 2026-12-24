import NistP.Edge.Quiet
import NistP.Edge.Sim
/-!
# The checker of constant time is sound

Two runs that begin in related states and both end have the same trace: the proof follows the checker's types through a
relation on the two states, in worlds that say which bytes of which blocks are public.
-/
namespace NistP.Edge.Q
open NistP.Edge
set_option linter.deprecated false

/-! ## The monad -/

theorem bind_run {α β : Type} (x : M α) (f : α → M β) (s : State) :
    (x >>= f) s = (x s).bind fun p => match p.1 with
      | .ok a => f a p.2
      | .error e => some (.error e, p.2) := by
  show (ExceptT.bind x f).run s = _
  simp only [ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, bind, StateT.bind, Option.bind]
  cases x s with
  | none => rfl
  | some p => rcases p with ⟨r, s'⟩; cases r <;> rfl

theorem pure_run {α : Type} (a : α) (s : State) : (pure a : M α) s = some (.ok a, s) := rfl
theorem throw_run {α : Type} (j : Jump) (s : State) : (throw j : M α) s = some (.error j, s) := rfl
theorem act_run {α : Type} (f : State → Option (α × State)) (s : State) :
    act f s = (f s).map fun r => (.ok r.1, r.2) := rfl
theorem tryCatch_run {α : Type} (x : M α) (h : Jump → M α) (s : State) :
    tryCatch x h s = (x s).bind fun p => match p.1 with
      | .ok a => some (.ok a, p.2)
      | .error e => h e p.2 := by
  show (ExceptT.tryCatch x h).run s = _
  simp only [ExceptT.tryCatch, ExceptT.run, ExceptT.mk, bind, StateT.bind, Option.bind]
  cases x s with
  | none => rfl
  | some p => rcases p with ⟨r, s'⟩; cases r <;> rfl

/-! ## Worlds and values -/

structure W where
  n : Nat
  pubc : Nat → Nat → Prop

def W.le (w w' : W) : Prop := w.n ≤ w'.n ∧ ∀ b, b < w.n → w'.pubc b = w.pubc b

theorem W.le_refl (w : W) : w.le w := ⟨Nat.le_refl _, fun _ _ => rfl⟩
theorem W.le_trans {a b c : W} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  ⟨Nat.le_trans h1.1 h2.1, fun x hx => (h2.2 x (Nat.lt_of_lt_of_le hx h1.1)).trans (h1.2 x hx)⟩

section
variable (nD : Nat)

def Lay.Holds (w : W) (p : Ptr) : Lay → Prop
  | .none => ∀ o, p.lo ≤ o → o < p.hi → ¬ w.pubc p.blk o
  | .all => p.blk < nD ∨ ∀ o, p.lo ≤ o → o < p.hi → w.pubc p.blk o
  | .range a k => ∀ o, p.lo ≤ o → o < p.hi → (w.pubc p.blk o ↔ (p.off : Int) + a ≤ o ∧ (o : Int) < p.off + a + k)
  | .tab g m r => p.blk = g ∧ g < nD ∧ p.off % m = r

def plain : Val → Bool
  | .int _ | .unset => true
  | _ => false

def VR (w : W) : T → Val → Val → Prop
  | .sec, _, _ => True
  | .pub, a, b => a = b
  | .flat, a, b => a = b ∧ plain a = true
  | .fns ks, a, b => a = b ∧ a.place = none ∧ ∀ f, a = .fn f → key f ∈ ks
  | .ptr l, a, b => a = b ∧ ∀ p, a = .ptr p → p.blk < w.n ∧ l.Holds nD w p

theorem Lay.Holds.mono {w w' : W} (h : w.le w') {p : Ptr} (hp : p.blk < w.n) {l : Lay} (hl : l.Holds nD w p) :
    l.Holds nD w' p := by
  cases l <;> simp only [Lay.Holds, h.2 _ hp] at hl ⊢ <;> exact hl

theorem VR.mono {w w' : W} (h : w.le w') {t : T} {a b : Val} (v : VR nD w t a b) : VR nD w' t a b := by
  cases t with
  | ptr l => exact ⟨v.1, fun p hp => ⟨Nat.lt_of_lt_of_le (v.2 p hp).1 h.1, (v.2 p hp).2.mono nD h (v.2 p hp).1⟩⟩
  | _ => exact v

theorem VR.pub {w : W} {t : T} {a b : Val} (v : VR nD w t a b) (ht : t.isPub = true) : a = b := by
  cases t with
  | sec => simp [T.isPub] at ht
  | pub => exact v
  | flat => exact v.1
  | ptr _ => exact v.1
  | fns _ => exact v.1

theorem VR.sub {w : W} {t t' : T} (h : t.le t' = true) {a b : Val} (v : VR nD w t a b) : VR nD w t' a b := by
  cases t with
  | flat =>
    cases t' with
    | flat => exact v
    | ptr l => exact ⟨v.1, fun p hp => by rw [hp] at v; cases v.2⟩
    | pub => exact v.1
    | sec => trivial
    | fns ks => exact ⟨v.1, by have := v.2; cases a <;> simp_all [plain, Val.place], fun f e => by rw [e] at v; cases v.2⟩
  | ptr l =>
    cases t' with
    | ptr l' =>
      simp only [T.le, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
      rcases h with rfl | ⟨h, rfl⟩
      · exact v
      · cases l <;> simp at h
        exact ⟨v.1, fun p e => ⟨(v.2 p e).1, .inl ((v.2 p e).2.1 ▸ (v.2 p e).2.2.1)⟩⟩
    | pub => exact v.1
    | sec => trivial
    | flat => simp [T.le] at h
    | fns => simp [T.le] at h
  | fns ks =>
    cases t' with
    | fns ks' => exact ⟨v.1, v.2.1, fun f e => by simpa using List.all_eq_true.1 h _ (v.2.2 f e)⟩
    | pub => exact v.1
    | sec => trivial
    | flat => simp [T.le] at h
    | ptr => simp [T.le] at h
  | pub => cases t' <;> first | exact v | trivial | simp [T.le] at h
  | sec => cases t' <;> first | trivial | simp [T.le] at h

theorem T.le_refl (a : T) : a.le a = true := by cases a <;> simp [T.le]
theorem T.le_sec (a : T) : a.le .sec = true := by cases a <;> rfl
theorem T.le_pub {a : T} (h : a.isPub = true) : a.le .pub = true := by cases a <;> simp_all [T.le, T.isPub]

theorem T.le_join_left (a b : T) : a.le (a.join b) = true := by
  unfold T.join
  split
  · assumption
  · split
    · exact T.le_refl a
    · split
      · simp +contextual [T.le]
      · split
        · exact T.le_pub (by simp_all)
        · exact T.le_sec a

theorem T.le_join_right (a b : T) : b.le (a.join b) = true := by
  unfold T.join
  split
  · exact T.le_refl b
  · split
    · assumption
    · split
      · simp +contextual [T.le]
      · split
        · exact T.le_pub (by simp_all)
        · exact T.le_sec b

theorem VR.unset {w : W} (t : T) : VR nD w t .unset .unset := by
  cases t <;> simp [VR, Val.place, plain]

end

/-! ## Two states, and two computations -/

section
variable (P : Program) (far : List String)

def Allowed (e : Event) : Prop := ∀ g a, e = .call g a → (P.funcs.lookup g).isSome ∨ g ∈ far

structure Rel (E : Nat → T) (w : W) (s1 s2 : State) : Prop where
  size1 : s1.mem.size = w.n
  size2 : s2.mem.size = w.n
  load1 : P.Loaded s1.mem
  load2 : P.Loaded s2.mem
  cells : ∀ b o, b < w.n → w.pubc b o → s1.mem.cell b o = s2.mem.cell b o
  seen : s1.seen = s2.seen
  calls : ∀ e ∈ s1.seen, Allowed P far e
  vsize : s1.vars.size = s2.vars.size
  vars : ∀ x (h1 : x < s1.vars.size) (h2 : x < s2.vars.size), VR P.data.length w (E x) s1.vars[x] s2.vars[x]

def JR (R : T) (w : W) : Jump → Jump → Prop
  | .brk, .brk | .cont, .cont => True
  | .ret a, .ret b => VR P.data.length w R a b
  | _, _ => False

def Out {α : Type} (R : T) (Q : W → α → α → Prop) (w : W) : Except Jump α → Except Jump α → Prop
  | .ok a, .ok b => Q w a b
  | .error j, .error k => JR P R w j k
  | _, _ => False

/-- If both computations end, they end in related states with related results, in a larger world. -/
def Sim {α : Type} (E : Nat → T) (R : T) (w : W) (c1 c2 : M α) (Q : W → α → α → Prop) : Prop :=
  ∀ s1 s2 r1 t1 r2 t2, Rel P far E w s1 s2 → c1 s1 = some (r1, t1) → c2 s2 = some (r2, t2) →
    ∃ w', w.le w' ∧ Rel P far E w' t1 t2 ∧ Out P R Q w' r1 r2

variable {P far} {E : Nat → T} {R : T}

theorem JR.mono {w w' : W} (h : w.le w') {j k : Jump} (r : JR P R w j k) : JR P R w' j k := by
  cases j <;> cases k <;> simp only [JR] at r ⊢ <;> first | trivial | exact r.mono _ h

theorem Sim.bind {α β : Type} {w : W} {c1 c2 : M α} {Q : W → α → α → Prop} {f g : α → M β} {Q' : W → β → β → Prop}
    (h : Sim P far E R w c1 c2 Q) (k : ∀ w' a b, w.le w' → Q w' a b → Sim P far E R w' (f a) (g b) Q') :
    Sim P far E R w (c1 >>= f) (c2 >>= g) Q' := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  rw [bind_run] at e1 e2
  cases h1 : c1 s1 with
  | none => rw [h1] at e1; cases e1
  | some p1 =>
    cases h2 : c2 s2 with
    | none => rw [h2] at e2; cases e2
    | some p2 =>
      rw [h1] at e1; rw [h2] at e2
      obtain ⟨w1, hw1, hr1, ho⟩ := h s1 s2 p1.1 p1.2 p2.1 p2.2 hr h1 h2
      rcases p1 with ⟨x1, u1⟩; rcases p2 with ⟨x2, u2⟩
      cases x1 with
      | error j1 =>
        cases x2 with
        | error j2 =>
          simp only [Option.bind, Option.some.injEq, Prod.mk.injEq] at e1 e2
          obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
          exact ⟨w1, hw1, hr1, ho⟩
        | ok => exact ho.elim
      | ok a1 =>
        cases x2 with
        | error => exact ho.elim
        | ok a2 =>
          obtain ⟨w2, hw2, hr2, ho2⟩ := k w1 _ _ hw1 ho u1 u2 r1 t1 r2 t2 hr1 e1 e2
          exact ⟨w2, W.le_trans hw1 hw2, hr2, ho2⟩

theorem Sim.pure {α : Type} {w : W} {a b : α} {Q : W → α → α → Prop} (h : Q w a b) :
    Sim P far E R w (Pure.pure a) (Pure.pure b) Q := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  simp only [pure_run, Option.some.injEq, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
  exact ⟨w, W.le_refl w, hr, h⟩

theorem Sim.throw {α : Type} {w : W} {j k : Jump} {Q : W → α → α → Prop} (h : JR P R w j k) :
    Sim P far E R w (MonadExcept.throw j : M α) (MonadExcept.throw k) Q := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  simp only [throw_run, Option.some.injEq, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
  exact ⟨w, W.le_refl w, hr, h⟩

theorem Sim.weaken {α : Type} {w : W} {c1 c2 : M α} {Q Q' : W → α → α → Prop} (h : Sim P far E R w c1 c2 Q)
    (k : ∀ w' a b, w.le w' → Q w' a b → Q' w' a b) : Sim P far E R w c1 c2 Q' := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  obtain ⟨w', hw, hr', ho⟩ := h s1 s2 r1 t1 r2 t2 hr e1 e2
  refine ⟨w', hw, hr', ?_⟩
  cases r1 <;> cases r2 <;> simp only [Out] at ho ⊢
  · exact ho
  · exact k _ _ _ hw ho

theorem Sim.stuck {α : Type} {w : W} {c : M α} {Q : W → α → α → Prop} : Sim P far E R w NistP.Edge.stuck c Q := by
  intro s1 s2 r1 t1 r2 t2 _ e1
  change act _ s1 = _ at e1
  simp [act_run] at e1

theorem Sim.stuck' {α : Type} {w : W} {c : M α} {Q : W → α → α → Prop} : Sim P far E R w c NistP.Edge.stuck Q := by
  intro s1 s2 r1 t1 r2 t2 _ _ e2
  change act _ s2 = _ at e2
  simp [act_run] at e2

theorem Sim.must {α : Type} {w : W} {o1 o2 : Option α} :
    Sim P far E R w (NistP.Edge.must o1) (NistP.Edge.must o2) (fun w' a b => w' = w ∧ o1 = some a ∧ o2 = some b) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  cases o1 <;> cases o2 <;> simp [NistP.Edge.must, act_run] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
  exact ⟨w, W.le_refl w, hr, rfl, rfl, rfl⟩

theorem Sim.need {w : W} {c1 c2 : Mem → Bool} :
    Sim P far E R w (NistP.Edge.need c1) (NistP.Edge.need c2) (fun w' _ _ => w' = w) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  change act _ s1 = _ at e1
  change act _ s2 = _ at e2
  rw [act_run] at e1 e2
  by_cases a : c1 s1.mem <;> by_cases b : c2 s2.mem <;> simp [a, b] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
  exact ⟨w, W.le_refl w, hr, rfl⟩

theorem Sim.see {w : W} {l : List Event} (h : ∀ e ∈ l, Allowed P far e) :
    Sim P far E R w (NistP.Edge.see l) (NistP.Edge.see l) (fun w' _ _ => w' = w) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  simp only [NistP.Edge.see, act_run, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
  refine ⟨w, W.le_refl w, { hr with seen := by simp [hr.seen], calls := ?_ }, rfl⟩
  intro e he
  simp only [List.mem_append, List.mem_reverse] at he
  exact he.elim (h e) (hr.calls e)

/-- A value and the same state, in both. -/
theorem Sim.ret {α : Type} {w : W} {c1 c2 : M α} {Q : W → α → α → Prop}
    (h : ∀ s1 s2, Rel P far E w s1 s2 → ∀ r1 t1 r2 t2, c1 s1 = some (r1, t1) → c2 s2 = some (r2, t2) →
      t1 = s1 ∧ t2 = s2 ∧ Out P R Q w r1 r2) : Sim P far E R w c1 c2 Q := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  obtain ⟨rfl, rfl, ho⟩ := h s1 s2 hr r1 t1 r2 t2 e1 e2
  exact ⟨w, W.le_refl w, hr, ho⟩

end

/-! ## Memory -/

theorem getElem?_shrink {α : Type} (xs : Array α) (k i : Nat) : (xs.shrink k)[i]? = if i < k then xs[i]? else none := by
  rw [Array.shrink_eq_take, Array.take_eq_extract, Array.getElem?_extract]
  by_cases h : i < k
  · by_cases h' : i < xs.size
    · simp [h, h', Nat.lt_min.2 ⟨h, h'⟩]
    · have : ¬ i < min k xs.size - 0 := by omega
      rw [if_neg this, if_pos h, Array.getElem?_eq_none (by omega)]
  · have : ¬ i < min k xs.size - 0 := by omega
    rw [if_neg this, if_neg h]

theorem foldl_set (l : List Cell) : ∀ (c : Array Cell) (k off o : Nat),
    ((l.zipIdx k).foldl (fun c x => c.setIfInBounds (off + x.2) x.1) c)[o]? =
      if off + k ≤ o ∧ o < off + k + l.length ∧ o < c.size then l[o - (off + k)]? else c[o]? := by
  induction l with
  | nil => intro c k off o; simp; omega
  | cons a l ih =>
    intro c k off o
    rw [List.zipIdx_cons, List.foldl_cons, ih]
    simp only [Array.size_setIfInBounds, Array.getElem?_setIfInBounds, List.length_cons]
    by_cases h1 : off + (k + 1) ≤ o ∧ o < off + (k + 1) + l.length ∧ o < c.size
    · rw [if_pos h1, if_pos (by omega), show o - (off + k) = (o - (off + (k + 1))) + 1 by omega]
      simp
    · rw [if_neg h1]
      by_cases h2 : off + k = o
      · subst h2
        by_cases h3 : off + k < c.size
        · simp [h3]
        · have e3 : ¬ (off + k ≤ off + k ∧ off + k < off + k + (l.length + 1) ∧ off + k < c.size) := fun x => h3 x.2.2
          rw [if_neg e3]
          simp [h3]
      · rw [if_neg h2]
        split
        · exfalso; omega
        · rfl

theorem size_write (m : Mem) (p : Ptr) (l : List Cell) : (m.write p l).size = m.size := Array.size_modify

theorem getElem?_write (m : Mem) (p : Ptr) (l : List Cell) (b : Nat) (h : b ≠ p.blk) : (m.write p l)[b]? = m[b]? := by
  simp [Mem.write, Array.getElem?_modify, Ne.symm h]

theorem writable_write (m : Mem) (p : Ptr) (l : List Cell) (b : Nat) :
    (m.write p l)[b]?.any (·.writable) = m[b]?.any (·.writable) := by
  simp only [Mem.write, Array.getElem?_modify]
  split <;> cases m[b]? <;> rfl

/-- A write in bounds: the bytes there are those written, the others are kept. -/
theorem cell_write (m : Mem) (p : Ptr) (l : List Cell) {al : Nat} (hok : m.ok p l.length al = true) (b o : Nat) :
    (m.write p l).cell b o = if b = p.blk ∧ p.off ≤ o ∧ o < p.off + l.length then (l[o - p.off]?).getD .unset else m.cell b o := by
  simp only [Mem.ok, Option.any_eq_true] at hok
  obtain ⟨blk, hb, h⟩ := hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Mem.cell, Mem.write, Array.getElem?_modify]
  by_cases hbb : p.blk = b
  · subst hbb
    rw [if_pos rfl, hb]
    simp only [Option.map_some, Option.bind_some]
    have := foldl_set l blk.cells 0 p.off o
    rw [Nat.add_zero] at this
    rw [this]
    by_cases e : p.off ≤ o ∧ o < p.off + l.length
    · rw [if_pos ⟨e.1, e.2, by omega⟩]
      simp [e]
    · rw [if_neg (fun x => e ⟨x.1, x.2.1⟩)]
      simp [e]
  · rw [if_neg hbb, if_neg (fun x => hbb x.1.symm)]

theorem cell_push (m : Mem) (blk : Block) (b o : Nat) :
    Mem.cell (m.push blk) b o = if b = m.size then (blk.cells[o]?).getD .unset else m.cell b o := by
  simp only [Mem.cell, Array.getElem?_push]
  split <;> rfl

theorem cell_shrink (m : Mem) (k b o : Nat) (h : b < k) : Mem.cell (m.shrink k) b o = m.cell b o := by
  simp only [Mem.cell, getElem?_shrink, h, ite_true]

theorem lt_of_some {α : Type} {xs : Array α} {i : Nat} {a : α} (h : xs[i]? = some a) : i < xs.size := by
  rcases Nat.lt_or_ge i xs.size with c | c
  · exact c
  · rw [Array.getElem?_eq_none c] at h; cases h

theorem data_lt {P : Program} {m : Mem} (h : P.Loaded m) : P.data.length ≤ m.size := by
  cases e : P.data.length with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨d, hd⟩ : ∃ d, P.data[k]? = some d := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact lt_of_some (h k d hd)

theorem loaded_write {P : Program} {m : Mem} (h : P.Loaded m) (p : Ptr) (l : List Cell)
    (hw : m[p.blk]?.any (·.writable) = true) : P.Loaded (m.write p l) := by
  intro g d hd
  have e := h g d hd
  have : g ≠ p.blk := by
    rintro rfl
    rw [e] at hw
    simp at hw
  rw [getElem?_write _ _ _ _ this, e]

theorem loaded_push {P : Program} {m : Mem} (h : P.Loaded m) (blk : Block) : P.Loaded (m.push blk) := by
  intro g d hd
  have e := h g d hd
  rw [Array.getElem?_push, if_neg (Nat.ne_of_lt (lt_of_some e)), e]

theorem loaded_shrink {P : Program} {m : Mem} (h : P.Loaded m) (k : Nat) (hk : P.data.length ≤ k) : P.Loaded (m.shrink k) := by
  intro g d hd
  have : g < P.data.length := by
    rcases Nat.lt_or_ge g P.data.length with c | c
    · exact c
    · rw [List.getElem?_eq_none c] at hd; cases hd
  rw [getElem?_shrink, if_pos (by omega), h g d hd]

/-! ## The steps of a run, in two states -/

section
variable {P : Program} {far : List String} {E : Nat → T} {R : T}

theorem Sim.get {w : W} (x : Nat) :
    Sim P far E R w (act fun s => (s.vars[x]?.filter (· != .unset)).map (·, s))
      (act fun s => (s.vars[x]?.filter (· != .unset)).map (·, s)) (fun w' a b => w' = w ∧ VR P.data.length w (E x) a b) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  rw [act_run] at e1 e2
  by_cases h1 : x < s1.vars.size
  · have h2 : x < s2.vars.size := hr.vsize ▸ h1
    rw [Array.getElem?_eq_getElem h1] at e1
    rw [Array.getElem?_eq_getElem h2] at e2
    simp only [Option.filter] at e1 e2
    split at e1 <;> split at e2 <;> simp at e1 e2
    obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
    exact ⟨w, W.le_refl w, hr, rfl, hr.vars x h1 h2⟩
  · rw [Array.getElem?_eq_none (by omega)] at e1; cases e1

theorem Sim.assign {w : W} (x : Nat) {v1 v2 : Val} (h : VR P.data.length w (E x) v1 v2) :
    Sim P far E R w (NistP.Edge.assign x v1) (NistP.Edge.assign x v2) (fun w' _ _ => w' = w) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  simp only [NistP.Edge.assign, act_run] at e1 e2
  by_cases h1 : x < s1.vars.size
  · have h2 : x < s2.vars.size := hr.vsize ▸ h1
    rw [if_pos h1] at e1; rw [if_pos h2] at e2
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1 e2
    obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
    refine ⟨w, W.le_refl w, { hr with vsize := by simp [hr.vsize], vars := ?_ }, rfl⟩
    intro y hy1 hy2
    dsimp only at hy1 hy2 ⊢
    rw [Array.getElem_setIfInBounds (by simpa using hy1), Array.getElem_setIfInBounds (by simpa using hy2)]
    by_cases e : x = y
    · subst e; simp only [if_true]; exact h
    · simp only [e, if_false]; exact hr.vars y (by simpa using hy1) (by simpa using hy2)
  · rw [if_neg h1] at e1; cases e1

theorem Sim.size {w : W} :
    Sim P far E R w (look (·.size)) (look (·.size)) (fun w' a b => w' = w ∧ a = w.n ∧ b = w.n) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  simp only [look, act_run, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
  exact ⟨w, W.le_refl w, hr, rfl, hr.size1, hr.size2⟩

theorem Sim.glob {w : W} {g : Nat} (hg : g < P.data.length) :
    Sim P far E R w (look (·[g]?.map (·.cells.size))) (look (·[g]?.map (·.cells.size))) (fun w' a b => w' = w ∧ a = b ∧ g < w.n) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  simp only [look, act_run, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
  obtain ⟨d, hd⟩ : ∃ d, P.data[g]? = some d := ⟨_, List.getElem?_eq_getElem hg⟩
  refine ⟨w, W.le_refl w, hr, rfl, ?_, Nat.lt_of_lt_of_le hg (hr.size1 ▸ data_lt hr.load1)⟩
  rw [hr.load1 g d hd, hr.load2 g d hd]

/-- What two reads of the same place give: equal bytes where they are public or constant. -/
theorem Sim.fetch {w : W} (p : Ptr) (n al : Nat) :
    Sim P far E R w (NistP.Edge.fetch p n al) (NistP.Edge.fetch p n al) (fun w' l1 l2 => w' = w ∧
      p.blk < w.n ∧ p.lo ≤ p.off ∧ p.off + n ≤ p.hi ∧ l1.length = n ∧ l2.length = n ∧
      ∀ i, i < n → (p.blk < P.data.length ∨ w.pubc p.blk (p.off + i)) → l1[i]? = l2[i]?) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  simp only [NistP.Edge.fetch, bind_run, NistP.Edge.need, NistP.Edge.see, look, act_run] at e1 e2
  by_cases h1 : s1.mem.ok p n al = true
  · by_cases h2 : s2.mem.ok p n al = true
    · simp only [h1, h2, if_true, Option.map_some, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at e1 e2
      obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
      simp only [Mem.ok, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨blk, hb, ⟨⟨⟨hlo, hhi⟩, hsz⟩, _⟩⟩ := h1
      refine ⟨w, W.le_refl w, { hr with seen := by simp [hr.seen], calls := ?_ }, rfl, ?_, hlo, hhi, by simp [Mem.read],
        by simp [Mem.read], ?_⟩
      · intro e he
        simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at he
        rcases he with rfl | he
        · intro g a h; cases h
        · exact hr.calls e he
      · rw [← hr.size1]; exact lt_of_some hb
      · intro i hi hc
        simp only [Mem.read, List.getElem?_map, List.getElem?_range hi, Option.map_some]
        congr 1
        rcases hc with hc | hc
        · obtain ⟨d, hd⟩ : ∃ d, P.data[p.blk]? = some d := ⟨_, List.getElem?_eq_getElem hc⟩
          simp only [Mem.cell]
          rw [hr.load1 _ d hd, hr.load2 _ d hd]
        · exact hr.cells _ _ (by rw [← hr.size1]; exact lt_of_some hb) hc
    · simp [h2] at e2
  · simp [h1] at e1

/-- And what is read from constant data. -/
theorem Sim.fetch' {w : W} (p : Ptr) (n al : Nat) :
    Sim P far E R w (NistP.Edge.fetch p n al) (NistP.Edge.fetch p n al) (fun w' l1 l2 => (w' = w ∧
      p.blk < w.n ∧ p.lo ≤ p.off ∧ p.off + n ≤ p.hi ∧ l1.length = n ∧ l2.length = n ∧
      ∀ i, i < n → (p.blk < P.data.length ∨ w.pubc p.blk (p.off + i)) → l1[i]? = l2[i]?) ∧ (p.blk < P.data.length →
      p.hi ≤ ((P.data.getD p.blk default).2.flatMap Init.cells).length ∧
      l1 = (List.range n).map (fun i => (((P.data.getD p.blk default).2.flatMap Init.cells)[p.off + i]?).getD .unset) ∧
      P.data.length ≤ w.n)) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  obtain ⟨w', hw, hr', ho⟩ := Sim.fetch (R := R) p n al s1 s2 r1 t1 r2 t2 hr e1 e2
  refine ⟨w', hw, hr', ?_⟩
  cases r1 <;> cases r2 <;> simp only [Out] at ho ⊢
  · exact ho
  refine ⟨ho, fun hp => ?_⟩
  simp only [NistP.Edge.fetch, bind_run, NistP.Edge.need, NistP.Edge.see, look, act_run] at e1
  by_cases h1 : s1.mem.ok p n al = true
  · simp only [h1, if_true, Option.map_some, Option.bind_some, Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at e1
    have hd := hr.load1 _ _ (List.getElem?_eq_getElem hp)
    simp only [Mem.ok, hd, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, List.size_toArray] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    refine ⟨h1.1.2, ?_, hr.size1 ▸ data_lt hr.load1⟩
    rw [← e1.1]
    simp [Mem.read, Mem.cell, hd]
  · simp [h1] at e1

end

section
variable {P : Program} {far : List String} {E : Nat → T} {R : T}

/-- Two writes to the same place, of bytes that are equal where they are public. -/
theorem Sim.put {w : W} (p : Ptr) (al : Nat) {l1 l2 : List Cell} (hl : l1.length = l2.length)
    (hc : ∀ i, i < l1.length → p.blk < w.n → p.lo ≤ p.off + i → p.off + i < p.hi → w.pubc p.blk (p.off + i) → l1[i]? = l2[i]?) :
    Sim P far E R w (NistP.Edge.put p l1 al) (NistP.Edge.put p l2 al) (fun w' _ _ => w' = w) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  simp only [NistP.Edge.put, bind_run, NistP.Edge.need, NistP.Edge.see, change, act_run] at e1 e2
  by_cases h1 : (s1.mem.room p l1.length al && l1.all (·.before (p.blk + 1))) = true
  · by_cases h2 : (s2.mem.room p l2.length al && l2.all (·.before (p.blk + 1))) = true
    · simp only [h1, h2, if_true, Option.map_some, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at e1 e2
      obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
      simp only [Bool.and_eq_true, Mem.room] at h1 h2
      refine ⟨w, W.le_refl w, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hr.vsize, hr.vars⟩, rfl⟩
      · simp [size_write, hr.size1]
      · simp [size_write, hr.size2]
      · exact loaded_write hr.load1 p l1 h1.1.2
      · exact loaded_write hr.load2 p l2 h2.1.2
      · intro b o hb hp
        dsimp only
        rw [cell_write _ _ _ h1.1.1, cell_write _ _ _ h2.1.1, ← hl]
        by_cases e : b = p.blk ∧ p.off ≤ o ∧ o < p.off + l1.length
        · rw [if_pos e, if_pos e]
          obtain ⟨rfl, e2, e3⟩ := e
          have hok := h1.1.1
          simp only [Mem.ok, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨_, _, ⟨⟨⟨hlo, hhi⟩, _⟩, _⟩⟩ := hok
          have := hc (o - p.off) (by omega) hb (by omega) (by omega) (by rw [show p.off + (o - p.off) = o by omega]; exact hp)
          rw [this]
        · rw [if_neg e, if_neg e]; exact hr.cells b o hb hp
      · simp [hr.seen, hl]
      · intro e he
        simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at he
        rcases he with rfl | he
        · intro g a h; cases h
        · exact hr.calls e he
    · simp [h2] at e2
  · simp [h1] at e1

def W.grow (w : W) (f : Nat → Prop) : W := ⟨w.n + 1, fun b o => if b = w.n then f o else w.pubc b o⟩

theorem W.le_grow (w : W) (f : Nat → Prop) : w.le (w.grow f) :=
  ⟨Nat.le_succ _, fun b hb => by simp [W.grow, Nat.ne_of_lt hb]⟩

theorem Sim.birth {w : W} (n align : Nat) (f : Nat → Prop) :
    Sim P far E R w (NistP.Edge.birth n align) (NistP.Edge.birth n align)
      (fun w' a b => w' = w.grow f ∧ a = b ∧ a = .ptr ⟨w.n, 0, n, 0⟩) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  simp only [NistP.Edge.birth, act_run, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
  refine ⟨w.grow f, W.le_grow w f, ⟨?_, ?_, loaded_push hr.load1 _, loaded_push hr.load2 _, ?_, hr.seen, hr.calls, hr.vsize,
    fun x h1 h2 => (hr.vars x h1 h2).mono _ (W.le_grow w f)⟩, rfl, ?_, ?_⟩
  · simp [W.grow, hr.size1]
  · simp [W.grow, hr.size2]
  · intro b o hb hp
    dsimp only
    rw [cell_push, cell_push, hr.size1, hr.size2]
    by_cases e : b = w.n
    · rw [if_pos e, if_pos e]
    · rw [if_neg e, if_neg e]
      simp only [W.grow, e, if_false] at hp
      exact hr.cells b o (by simp [W.grow] at hb; omega) hp
  · simp [hr.size1, hr.size2]
  · simp [hr.size1]

end

section
variable {P : Program} {far : List String} {E : Nat → T}

theorem Sim.tryCatch {α : Type} {R R' : T} {w : W} {c1 c2 : M α} {h1 h2 : Jump → M α} {Q : W → α → α → Prop}
    (h : Sim P far E R' w c1 c2 Q) (k : ∀ w' j1 j2, w.le w' → JR P R' w' j1 j2 → Sim P far E R w' (h1 j1) (h2 j2) Q) :
    Sim P far E R w (tryCatch c1 h1) (tryCatch c2 h2) Q := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  rw [tryCatch_run] at e1 e2
  cases q1 : c1 s1 with
  | none => rw [q1] at e1; cases e1
  | some p1 =>
    cases q2 : c2 s2 with
    | none => rw [q2] at e2; cases e2
    | some p2 =>
      rw [q1] at e1; rw [q2] at e2
      obtain ⟨w1, hw1, hr1, ho⟩ := h s1 s2 p1.1 p1.2 p2.1 p2.2 hr q1 q2
      rcases p1 with ⟨x1, u1⟩; rcases p2 with ⟨x2, u2⟩
      cases x1 with
      | ok a1 =>
        cases x2 with
        | ok a2 =>
          simp only [Option.bind, Option.some.injEq, Prod.mk.injEq] at e1 e2
          obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
          exact ⟨w1, hw1, hr1, ho⟩
        | error => exact ho.elim
      | error j1 =>
        cases x2 with
        | ok => exact ho.elim
        | error j2 =>
          obtain ⟨w2, hw2, hr2, ho2⟩ := k w1 j1 j2 hw1 ho u1 u2 r1 t1 r2 t2 hr1 e1 e2
          exact ⟨w2, W.le_trans hw1 hw2, hr2, ho2⟩

theorem VR.outlive {w : W} {t : T} {v1 v2 : Val} (h : VR P.data.length w t v1 v2) (b : Nat) :
    VR P.data.length ⟨b, w.pubc⟩ t (v1.outlive b) (v2.outlive b) := by
  cases t with
  | sec => trivial
  | pub => exact congrArg _ h
  | flat =>
    obtain ⟨rfl, hp⟩ := h
    have : v1.before b = true := by cases v1 <;> simp_all [Val.before, plain]
    simp only [Val.outlive, this, if_true]; exact ⟨rfl, hp⟩
  | fns ks =>
    obtain ⟨rfl, hp⟩ := h
    have : v1.before b = true := by cases v1 <;> simp_all [Val.before, Val.place]
    simp only [Val.outlive, this, if_true]; exact ⟨rfl, hp⟩
  | ptr l =>
    obtain ⟨rfl, hp⟩ := h
    refine ⟨rfl, fun p e => ?_⟩
    unfold Val.outlive at e
    split at e
    · rename_i hb
      subst e
      simp only [Val.before, decide_eq_true_eq] at hb
      exact ⟨hb, (hp p rfl).2⟩
    · cases e

theorem JR.outlive {R : T} {w : W} {j1 j2 : Jump} (h : JR P R w j1 j2) (b : Nat) :
    JR P R ⟨b, w.pubc⟩ (match j1 with | .ret v => .ret (v.outlive b) | j => j) (match j2 with | .ret v => .ret (v.outlive b) | j => j) := by
  cases j1 <;> cases j2 <;> simp only [JR] at h ⊢ <;> first | trivial | exact h.outlive b

theorem Sim.closing {R : T} {w : W} {c1 c2 : M Val} {t : T} (h : Sim P far E R w c1 c2 (fun w' a b => VR P.data.length w' t a b)) :
    Sim P far E R w (NistP.Edge.closing w.n (·.map (·.outlive w.n)) c1) (NistP.Edge.closing w.n (·.map (·.outlive w.n)) c2)
      (fun w' a b => VR P.data.length w' t a b) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  simp only [NistP.Edge.closing] at e1 e2
  cases q1 : c1 s1 with
  | none => rw [q1] at e1; cases e1
  | some p1 =>
    cases q2 : c2 s2 with
    | none => rw [q2] at e2; cases e2
    | some p2 =>
      rw [q1, Option.map_some, Option.some.injEq] at e1
      rw [q2, Option.map_some, Option.some.injEq] at e2
      obtain ⟨w1, hw1, hr1, ho⟩ := h s1 s2 p1.1 p1.2 p2.1 p2.2 hr q1 q2
      have hd : P.data.length ≤ w.n := hr.size1 ▸ data_lt hr.load1
      have hw : w.le ⟨w.n, w1.pubc⟩ := ⟨Nat.le_refl _, fun b hb => hw1.2 b hb⟩
      simp only [Prod.mk.injEq] at e1 e2
      obtain ⟨er1, rfl⟩ := e1
      obtain ⟨er2, rfl⟩ := e2
      refine ⟨⟨w.n, w1.pubc⟩, hw, ?_, ?_⟩
      · refine ⟨?_, ?_, loaded_shrink hr1.load1 _ hd, loaded_shrink hr1.load2 _ hd, ?_, hr1.seen, hr1.calls, ?_, ?_⟩
        · simp [hr1.size1]; exact Nat.min_eq_left hw1.1
        · simp [hr1.size2]; exact Nat.min_eq_left hw1.1
        · intro b o hb hp
          dsimp only
          rw [cell_shrink _ _ _ _ hb, cell_shrink _ _ _ _ hb]
          exact hr1.cells b o (Nat.lt_of_lt_of_le hb hw1.1) hp
        · simp [hr1.vsize]
        · intro x h1 h2
          simp only [Array.getElem_map]
          exact (hr1.vars x (by simpa using h1) (by simpa using h2)).outlive w.n
      · rcases p1 with ⟨x1, u1⟩; rcases p2 with ⟨x2, u2⟩
        subst er1; subst er2
        cases x1 with
        | ok v1 =>
          cases x2 with
          | ok v2 => exact VR.outlive ho w.n
          | error => exact ho.elim
        | error j1 =>
          cases x2 with
          | ok => exact ho.elim
          | error j2 =>
            have := JR.outlive ho w.n
            cases j1 <;> cases j2 <;> simp only [JR] at this ho ⊢ <;> first | trivial | exact this

end

/-! ## What the types say -/

theorem obind {α β : Type} {o : Option α} {f : α → Option β} {b : β} (h : (o >>= f) = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem oite {c : Prop} [Decidable c] {a b : Option T} {t : T} (h : (if c then a else b) = some t) : (c ∧ a = some t) ∨ (¬ c ∧ b = some t) := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact .inl ⟨hc, h⟩
  · rw [if_neg hc] at h; exact .inr ⟨hc, h⟩

theorem shows_eq {o : Op} {ta tb : T} (h : obs o ta tb = true) {t : Ty} {a1 b1 a2 b2 r1 r2 : Nat}
    (ha : ta.isPub = true → a1 = a2) (hb : tb.isPub = true → b1 = b2)
    (e1 : o.eval t a1 b1 = some r1) (e2 : o.eval t a2 b2 = some r2) : o.shows a1 b1 r1 = o.shows a2 b2 r2 := by
  cases o <;> simp only [obs, Bool.and_eq_true] at h <;> simp only [Op.shows]
  all_goals first
    | rfl
    | (rw [ha h.1, hb h.2]; done)
    | (rw [hb h]; done)
    | (rw [ha h]; done)
    | (obtain ⟨h1, h2⟩ := h; rw [ha h1, hb h2] at e1; rw [e1] at e2; cases e2; rfl)

def layF : T → Nat → Prop
  | .ptr .all => fun _ => True
  | .ptr (.range a k) => fun o => a ≤ (o : Int) ∧ (o : Int) < a + k
  | _ => fun _ => False

section
variable (nD : Nat)

theorem holds_step {w : W} {l : Lay} {p : Ptr} (h : l.Holds nD w p) (d : Int) (o' : Nat) (ho : (p.off : Int) + d = o')
    : (l.shift d).Holds nD w { p with off := o' } := by
  cases l with
  | none => exact h
  | all => exact h
  | range a k =>
    intro o h1 h2
    rw [h o h1 h2]
    dsimp only
    constructor <;> intro x <;> omega
  | tab g m r =>
    refine ⟨h.1, h.2.1, ?_⟩
    have e : ((o' % m : Nat) : Int) = ((r : Int) + d) % m := by
      rw [Int.natCast_emod, ← ho, ← h.2.2, Int.natCast_emod, Int.emod_add_emod]
    show o' % m = _
    rw [← e, Int.toNat_natCast]

theorem holds_none_of {w : W} {l : Lay} {p : Ptr} (h : l.Holds nD w p) (c : Nat) (hc : l.clear c = true) :
    ∀ i, i < c → p.lo ≤ p.off + i → p.off + i < p.hi → ¬ w.pubc p.blk (p.off + i) := by
  intro i hi h1 h2
  cases l with
  | none => exact h _ h1 h2
  | all => simp [Lay.clear] at hc
  | tab => simp [Lay.clear] at hc
  | range a k =>
    rw [h _ h1 h2]
    simp only [Lay.clear, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    omega

theorem holds_full {w : W} {l : Lay} {p : Ptr} (h : l.Holds nD w p) (c : Nat) (hc : l.full c = true) :
    ∀ i, i < c → p.lo ≤ p.off + i → p.off + i < p.hi → p.blk < nD ∨ w.pubc p.blk (p.off + i) := by
  intro i hi h1 h2
  cases l with
  | none => simp [Lay.full] at hc; omega
  | all => rcases h with h | h; exact .inl h; exact .inr (h _ h1 h2)
  | tab => exact .inl (h.1 ▸ h.2.1)
  | range a k =>
    right
    rw [h _ h1 h2]
    simp only [Lay.full, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega

/-- A narrower pointer. -/
theorem holds_narrow {w : W} {l : Lay} {p : Ptr} (h : l.Holds nD w p) (n : Nat) (hl : p.lo ≤ p.off) (hh : p.off + n ≤ p.hi) :
    l.Holds nD w { p with lo := p.off, hi := p.off + n } := by
  cases l with
  | none => intro o h1 h2; exact h o (by simp at h1; omega) (by simp at h2; omega)
  | all => rcases h with h | h; exact .inl h; exact .inr fun o h1 h2 => h o (by simp at h1; omega) (by simp at h2; omega)
  | range a k => intro o h1 h2; exact h o (by simp at h1; omega) (by simp at h2; omega)
  | tab => exact h

end

section
variable {P : Program} {far : List String} {E : Nat → T} {R : T}

theorem Sim.turns {t1 t2 : M Val} (h : ∀ w, Sim P far E R w t1 t2 (fun _ _ _ => True)) :
    ∀ k1 k2 w, Sim P far E R w (NistP.Edge.turns t1 k1) (NistP.Edge.turns t2 k2) (fun w' a b => VR P.data.length w' .flat a b) := by
  intro k1
  induction k1 with
  | zero => intro k2 w; exact Sim.stuck
  | succ k1 ih =>
    intro k2 w
    cases k2 with
    | zero => exact Sim.stuck'
    | succ k2 =>
      simp only [NistP.Edge.turns]
      refine Sim.bind (Q := fun _ a b => a = b) (Sim.tryCatch (R' := R) (Sim.bind (h w) fun w1 _ _ _ _ => Sim.pure rfl) ?_) ?_
      · intro w1 j1 j2 _ hj
        cases j1 <;> cases j2 <;> simp only [JR] at hj
        · exact Sim.pure rfl
        · exact Sim.throw trivial
        · exact Sim.throw hj
      · intro w1 a b _ e
        subst e
        cases a
        · exact Sim.pure ⟨rfl, rfl⟩
        · exact ih k2 w1

end

/-! ## Expressions -/

section Main
variable {P : Program} {K : Plan} {far : List String} {ats : List T} {Ev : Nat} {R : T}

def ArgsVR (nD : Nat) (w : W) : List T → List Val → List Val → Prop
  | [], [], [] => True
  | t :: ts, a :: l1, b :: l2 => VR nD w t a b ∧ ArgsVR nD w ts l1 l2
  | _, _, _ => False

theorem ArgsVR.mono {nD : Nat} {w w' : W} (h : w.le w') : ∀ {ts : List T} {l1 l2 : List Val}, ArgsVR nD w ts l1 l2 → ArgsVR nD w' ts l1 l2
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨a, b⟩ => ⟨a.mono nD h, ArgsVR.mono h b⟩

def CallOK (P : Program) (K : Plan) (far : List String) (c1 c2 : String → List Val → M Val) : Prop :=
  ∀ f ts t args1 args2 w (E : Nat → T) (R : T), callT K (key f) ts = some t → ArgsVR P.data.length w ts args1 args2 →
    Sim P far E R w (c1 f args1) (c2 f args2) (fun w' a b => VR P.data.length w' t a b)

theorem allowed_word (n : Nat) : Allowed P far (.word n) := fun _ _ h => by cases h
theorem allowed_turn (b : Bool) : Allowed P far (.turn b) := fun _ _ h => by cases h
theorem allowed_shows (o : Op) (a b r : Nat) : ∀ e ∈ o.shows a b r, Allowed P far e := by
  intro e he
  cases o <;> simp only [Op.shows, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    first | (rcases he with rfl | rfl <;> exact allowed_word _) | (subst he; exact allowed_word _) | cases he

theorem nat_eq {nD : Nat} {w : W} {t : T} {v1 v2 : Val} (v : VR nD w t v1 v2) {x1 x2 : Nat}
    (e1 : v1.nat = some x1) (e2 : v2.nat = some x2) : t.isPub = true → x1 = x2 := fun p => by
  rw [VR.pub nD v p, e1] at *; exact Option.some.inj (e1.symm.trans e2)

theorem place_eq {nD : Nat} {w : W} {t : T} {v1 v2 : Val} (v : VR nD w t v1 v2) {p1 p2 : Ptr}
    (e1 : v1.place = some p1) (e2 : v2.place = some p2) (p : t.isPub = true) : p1 = p2 := by
  rw [VR.pub nD v p, e1] at *; exact Option.some.inj (e1.symm.trans e2)

theorem place_ptr {v : Val} {p : Ptr} (e : v.place = some p) : v = .ptr p := by
  cases v <;> simp [Val.place] at e; exact congrArg _ e

/-- A pointer of a type: its layout, at any larger world. -/
theorem ptr_holds {nD : Nat} {w w' : W} {l : Lay} {v1 v2 : Val} (v : VR nD w (.ptr l) v1 v2) (hw : w.le w') {p : Ptr}
    (e : v1.place = some p) : p.blk < w'.n ∧ l.Holds nD w' p :=
  ((v.mono nD hw).2 p (place_ptr e))

theorem step_vr {nD : Nat} {w : W} {tp : T} {p : Ptr} (v : VR nD w tp (.ptr p) (.ptr p)) (hp : tp.isPub = true)
    (size : Int) (t : Ty) (i : Code) (n : Nat) (hn : ∀ k, i = .num k → n = k) (o' : Nat) (ho : (p.off : Int) + size * t.val n = o') :
    VR nD w (stepT size t i tp) (.ptr { p with off := o' }) (.ptr { p with off := o' }) := by
  cases tp with
  | flat => exact absurd v.2 (by simp [plain])
  | fns => exact absurd v.2.1 (by simp [Val.place])
  | pub => exact rfl
  | sec => simp [T.isPub] at hp
  | ptr l =>
    obtain ⟨hb, hl⟩ := v.2 p rfl
    have keep : ∀ l' : Lay, l'.Holds nD w { p with off := o' } → VR nD w (.ptr l') (.ptr { p with off := o' }) (.ptr { p with off := o' }) :=
      fun l' h => ⟨rfl, fun q e => by cases e; exact ⟨hb, h⟩⟩
    cases l with
    | none => exact keep _ (holds_step nD hl _ o' ho)
    | all => exact keep _ (holds_step nD hl _ o' ho)
    | range a k =>
      by_cases hk : ∃ c, i = .num c
      · obtain ⟨c, rfl⟩ := hk
        rw [hn c rfl] at ho
        exact keep _ (holds_step nD hl _ o' ho)
      · have : stepT size t i (.ptr (.range a k)) = .pub := by
          cases i <;> first | rfl | exact absurd ⟨_, rfl⟩ hk
        rw [this]; exact rfl
    | tab g m r =>
      by_cases hk : ∃ c, i = .num c
      · obtain ⟨c, rfl⟩ := hk
        rw [hn c rfl] at ho
        exact keep _ (holds_step nD hl _ o' ho)
      · have all := keep .all (.inl (hl.1 ▸ hl.2.1))
        cases m with
        | succ m =>
          have : stepT size t i (.ptr (.tab g (m + 1) r)) = .ptr .all := by
            cases i <;> first | rfl | exact absurd ⟨_, rfl⟩ hk
          rw [this]; exact all
        | zero =>
          have : stepT size t i (.ptr (.tab g 0 r)) = if 0 ≤ size then .ptr (.tab g size.toNat (r % size.toNat)) else .ptr .all := by
            cases i <;> first | rfl | exact absurd ⟨_, rfl⟩ hk
          rw [this]
          split
          · rename_i h0
            refine keep _ ⟨hl.1, hl.2.1, ?_⟩
            obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le h0
            have e : p.off = r := by simpa using hl.2.2
            show o' % s = r % s
            apply Int.ofNat_inj.1
            rw [Int.natCast_emod, Int.natCast_emod, ← ho, e, Int.add_mul_emod_self_left]
          · exact all

theorem narrow_vr {nD : Nat} {w : W} {tp : T} {p : Ptr} (v : VR nD w tp (.ptr p) (.ptr p)) (hp : tp.isPub = true)
    (nc : Code) (n : Nat) (hn : ∀ k, nc = .num k → n = k) (hl : p.lo ≤ p.off) (hh : p.off + n ≤ p.hi) :
    VR nD w (narrowT nc tp) (.ptr { p with lo := p.off, hi := p.off + n }) (.ptr { p with lo := p.off, hi := p.off + n }) := by
  cases tp with
  | flat => exact absurd v.2 (by simp [plain])
  | fns => exact absurd v.2.1 (by simp [Val.place])
  | pub => exact rfl
  | sec => simp [T.isPub] at hp
  | ptr l =>
    obtain ⟨hb, hl'⟩ := v.2 p rfl
    have keep : ∀ l' : Lay, l'.Holds nD w { p with lo := p.off, hi := p.off + n } →
        VR nD w (.ptr l') (.ptr { p with lo := p.off, hi := p.off + n }) (.ptr { p with lo := p.off, hi := p.off + n }) :=
      fun l' h => ⟨rfl, fun q e => by cases e; exact ⟨hb, h⟩⟩
    have hn' := holds_narrow nD hl' n hl hh
    cases l with
    | none => exact keep _ hn'
    | all => exact keep _ hn'
    | tab => exact keep _ hn'
    | range a k =>
      by_cases hk : ∃ c, nc = .num c
      · obtain ⟨c, rfl⟩ := hk
        have e := hn c rfl; subst e
        simp only [narrowT]
        by_cases h1 : (Lay.range a k).clear n = true
        · rw [if_pos h1]
          refine keep _ fun o o1 o2 => ?_
          change p.off ≤ o at o1
          change o < p.off + n at o2
          have := holds_none_of nD hl' n h1 (o - p.off) (by omega) (by omega) (by omega)
          rwa [show p.off + (o - p.off) = o by omega] at this
        · rw [if_neg h1]
          by_cases h2 : (Lay.range a k).full n = true
          · rw [if_pos h2]
            refine keep _ (.inr fun o o1 o2 => ?_)
            change p.off ≤ o at o1
            change o < p.off + n at o2
            simp only [Lay.full, Bool.and_eq_true, decide_eq_true_eq] at h2
            rw [hl' o (by omega) (by omega)]
            omega
          · rw [if_neg h2]; exact keep _ hn'
      · have : narrowT nc (.ptr (.range a k)) = .ptr (.range a k) := by
          cases nc <;> first | rfl | exact absurd ⟨_, rfl⟩ hk
        rw [this]; exact keep _ hn'

theorem encode_length {n : Nat} {v : Val} {l : List Cell} (h : encode n v = some l) : l.length = n := by
  cases v with
  | int x => simp [encode] at h; subst h; simp
  | unset => simp [encode] at h
  | ptr p => simp [encode] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | fn f => simp [encode] at h; obtain ⟨rfl, rfl⟩ := h; simp

/-- Where a secret value may be stored, no byte is public. -/
theorem hides_clear {nD : Nat} {w : W} {tp : T} {p : Ptr} (v : VR nD w tp (.ptr p) (.ptr p)) (nc : Code)
    (hq : hides nc tp = true) (n : Nat) (hn : ∀ k, nc = .num k → n = k) :
    ∀ i, i < n → p.lo ≤ p.off + i → p.off + i < p.hi → ¬ w.pubc p.blk (p.off + i) := by
  cases tp with
  | ptr l =>
    have hl := (v.2 p rfl).2
    cases l with
    | none => exact fun i _ h1 h2 => hl _ h1 h2
    | all => cases nc <;> simp [hides, Lay.clear] at hq
    | tab => cases nc <;> simp [hides, Lay.clear] at hq
    | range a k =>
      cases nc <;> simp only [hides] at hq <;> try simp at hq
      rename_i c
      rw [hn c rfl]
      exact holds_none_of nD hl c hq
  | flat => exact absurd v.2 (by simp [plain])
  | _ => simp [hides] at hq

theorem callAny_vr {ts : List T} {f : Nat} : ∀ {ks : List Nat} {t : T}, callAny K ts ks = some t → f ∈ ks →
    ∃ a, callT K f ts = some a ∧ ∀ {nD w x y}, VR nD w a x y → VR nD w t x y
  | k :: r, t, h, hm => by
    simp only [callAny, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨a, ha, fun v => v.sub _ (T.le_join_left _ _)⟩
    · obtain ⟨c, hc, k⟩ := callAny_vr hb hm
      exact ⟨c, hc, fun v => (k v).sub _ (T.le_join_right _ _)⟩

theorem val_vr {nD : Nat} {w : W} (hw : nD ≤ w.n) (a : Val) : VR nD w (valT nD (some a)) a a := by
  cases a with
  | ptr p =>
    simp only [valT]
    split
    · exact ⟨rfl, fun q e => by cases e; exact ⟨by omega, rfl, ‹_›, Nat.mod_zero _⟩⟩
    · exact rfl
  | fn f => exact ⟨rfl, rfl, fun _ e => by cases e; exact List.mem_cons_self⟩
  | _ => exact ⟨rfl, rfl⟩

theorem scan_vr {nD n m : Nat} {w : W} {a : Val} (hw : nD ≤ w.n) : ∀ (k : Nat) (l : List Cell) (j : Nat),
    decode ((l.drop (m * j)).take n) = some a → VR nD w (scan nD n m k l) a a
  | 0, _, _, _ => rfl
  | k + 1, l, j, e => by
    unfold scan
    split
    · rename_i h
      rw [List.isEmpty_iff.1 h] at e
      simp only [List.drop_nil, List.take_nil, decode, number, Option.map_some, Option.some.injEq] at e
      subst e; exact ⟨rfl, rfl⟩
    · by_cases z : m * j = 0
      · rw [z, List.drop_zero] at e
        rw [e]; exact (val_vr hw a).sub _ (T.le_join_left _ _)
      · cases j with
        | zero => simp at z
        | succ j =>
          have : (m == 0) = false := by cases m <;> simp_all
          rw [this]
          refine (scan_vr hw k (l.drop m) j ?_).sub _ (T.le_join_right _ _)
          rw [List.drop_drop, ← e, Nat.mul_succ, Nat.add_comm]

theorem tab_vr {w : W} {n g m r o : Nat} {a : Val} (hw : P.data.length ≤ w.n) (ho : o % m = r)
    (hs : o + n ≤ ((P.data.getD g default).2.flatMap Init.cells).length)
    (e : decode ((List.range n).map fun i => (((P.data.getD g default).2.flatMap Init.cells)[o + i]?).getD .unset) = some a) :
    VR P.data.length w (tabT P n g m r) a a := by
  refine scan_vr hw _ _ (o / m) ?_
  rw [List.drop_drop, ← ho, Nat.mod_add_div, ← e]
  congr 1
  generalize (P.data.getD g default).2.flatMap Init.cells = l at hs
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp [List.getElem?_eq_getElem (show o + i < l.length by omega)]

/-- If the code is a literal, its value is that number. -/
theorem numSim {R : T} {w : W} {c1 c2 : String → List Val → M Val} {k1 k2 : Nat} {i : Code} {t : T}
    (ht : ty P K ats Ev R i = some t)
    (h : Sim P far (var ats Ev) R w (eval c1 k1 i) (eval c2 k2 i) (fun w' a b => VR P.data.length w' t a b)) :
    Sim P far (var ats Ev) R w (eval c1 k1 i) (eval c2 k2 i) (fun w' a b => VR P.data.length w' t a b ∧ ∀ k, i = .num k → a = .int k) := by
  by_cases hk : ∃ k, i = .num k
  · obtain ⟨k, rfl⟩ := hk
    simp only [ty, Option.some.injEq] at ht; subst ht
    simp only [eval]
    exact Sim.pure ⟨⟨rfl, rfl⟩, fun k' e => by cases e; rfl⟩
  · exact h.weaken fun _ _ _ _ v => ⟨v, fun k e => absurd ⟨k, e⟩ hk⟩

variable {c1 c2 : String → List Val → M Val} {k1 k2 : Nat}

mutual
theorem eval_sim (hc : CallOK P K far c1 c2) : ∀ (c : Code) (t : T), ty P K ats Ev R c = some t → ∀ w,
    Sim P far (var ats Ev) R w (eval c1 k1 c) (eval c2 k2 c) (fun w' a b => VR P.data.length w' t a b)
  | .unset, t, h, w => by
    simp only [ty, Option.some.injEq] at h; subst h; simp only [eval]; exact Sim.pure ⟨rfl, rfl⟩
  | .num n, t, h, w => by
    simp only [ty, Option.some.injEq] at h; subst h; simp only [eval]; exact Sim.pure ⟨rfl, rfl⟩
  | .fn f, t, h, w => by
    simp only [ty, Option.some.injEq] at h; subst h; simp only [eval]
    exact Sim.pure ⟨rfl, rfl, fun _ e => by cases e; exact List.mem_cons_self⟩
  | .stop, t, h, w => by simp only [eval]; exact Sim.stuck
  | .glob g, t, h, w => by
    simp only [ty] at h
    rcases oite h with ⟨hg, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [eval]
      exact Sim.bind (Sim.glob hg) fun w1 n1 n2 _ ⟨e1, en, hgw⟩ => by
        subst e1; subst en
        exact Sim.bind Sim.must fun w2 x1 x2 _ ⟨e2, ex1, ex2⟩ => by
          subst e2; rw [ex1] at ex2; cases ex2
          refine Sim.pure ⟨rfl, fun p hp => ?_⟩
          cases hp
          refine ⟨hgw, ?_⟩
          split
          · exact ⟨rfl, hg, rfl⟩
          · exact .inl hg
    · cases h
  | .get x, t, h, w => by
    simp only [ty, Option.some.injEq] at h; subst h; simp only [eval]
    exact (Sim.get x).weaken fun w' a b _ q => q.1 ▸ q.2
  | .set x e, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨te, he, h⟩ := h
    rcases oite h with ⟨hl, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [eval]
      exact Sim.bind (eval_sim hc e te he w) fun w1 a b _ v =>
        Sim.bind (Sim.assign x (v.sub _ hl)) fun w2 _ _ _ e2 => Sim.pure (e2 ▸ v)
    · cases h
  | .bin o ty' a b, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ta, ha, tb, hb, h⟩ := h
    rcases oite h with ⟨ho, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [eval]
      exact Sim.bind (eval_sim hc a ta ha w) fun w1 v1 v2 _ va =>
        Sim.bind Sim.must fun w2 x1 x2 _ ⟨e2, ex1, ex2⟩ =>
        Sim.bind (eval_sim hc b tb hb w2) fun w3 u1 u2 _ vb =>
        Sim.bind Sim.must fun w4 y1 y2 _ ⟨e4, ey1, ey2⟩ =>
        Sim.bind Sim.must fun w5 r1 r2 _ ⟨e5, er1, er2⟩ => by
          subst e2; subst e4; subst e5
          have hx := nat_eq va ex1 ex2
          have hy := nat_eq vb ey1 ey2
          rw [shows_eq ho hx hy er1 er2]
          refine Sim.bind (Sim.see (allowed_shows _ _ _ _)) fun w6 _ _ _ e6 => Sim.pure ?_
          subst e6
          by_cases hp : (ta.isPub && tb.isPub) = true
          · rw [if_pos hp]
            simp only [Bool.and_eq_true] at hp
            rw [hx hp.1, hy hp.2, er2] at er1
            cases er1
            exact ⟨rfl, rfl⟩
          · rw [if_neg hp]; trivial
    · cases h
  | .cast s ty' a, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ta, ha, h⟩ := h
    subst h
    simp only [eval]
    exact Sim.bind (eval_sim hc a ta ha w) fun w1 v1 v2 _ va =>
      Sim.bind Sim.must fun w2 x1 x2 _ ⟨e2, ex1, ex2⟩ => by
        subst e2
        refine Sim.pure ?_
        by_cases hp : ta.isPub = true
        · rw [if_pos hp, nat_eq va ex1 ex2 hp]; exact ⟨rfl, rfl⟩
        · rw [if_neg hp]; trivial
  | .step size ty' p i, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tp, hp, ti, hi, h⟩ := h
    rcases oite h with ⟨hpub, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [Bool.and_eq_true] at hpub
      simp only [eval]
      exact Sim.bind (eval_sim hc p tp hp w) fun w1 v1 v2 _ vp =>
        Sim.bind Sim.must fun w2 p1 p2 _ ⟨e2, ep1, ep2⟩ =>
        Sim.bind (numSim hi (eval_sim hc i ti hi w2)) fun w3 u1 u2 hw3 ⟨vi, ui⟩ =>
        Sim.bind Sim.must fun w4 n1 n2 _ ⟨e4, en1, en2⟩ => by
          subst e2; subst e4
          have ep := place_eq vp ep1 ep2 hpub.1
          have en := nat_eq vi en1 en2 hpub.2
          subst ep; subst en
          by_cases hc' : (p1.lo : Int) ≤ ↑p1.off + size * ty'.val n1 ∧ ↑p1.off + size * ty'.val n1 ≤ ↑p1.hi
          · rw [if_pos hc']
            refine Sim.pure (step_vr ((place_ptr ep1 ▸ place_ptr ep2 ▸ vp).mono _ hw3) hpub.1 size ty' i n1 (fun k e => ?_) _ ?_)
            · have := ui k e; rw [this] at en1; exact (Option.some.inj en1).symm
            · omega
          · rw [if_neg hc']; exact Sim.stuck
    · cases h
  | .narrow p nc, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tp, hp, tn, hn, h⟩ := h
    rcases oite h with ⟨hpub, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [Bool.and_eq_true] at hpub
      simp only [eval]
      exact Sim.bind (eval_sim hc p tp hp w) fun w1 v1 v2 _ vp =>
        Sim.bind Sim.must fun w2 p1 p2 _ ⟨e2, ep1, ep2⟩ =>
        Sim.bind (numSim hn (eval_sim hc nc tn hn w2)) fun w3 u1 u2 hw3 ⟨vn, un⟩ =>
        Sim.bind Sim.must fun w4 n1 n2 _ ⟨e4, en1, en2⟩ => by
          subst e2; subst e4
          have ep := place_eq vp ep1 ep2 hpub.1
          have en := nat_eq vn en1 en2 hpub.2
          subst ep; subst en
          by_cases hc' : p1.lo ≤ p1.off ∧ p1.off + n1 ≤ p1.hi
          · rw [if_pos hc']
            refine Sim.pure (narrow_vr ((place_ptr ep1 ▸ place_ptr ep2 ▸ vp).mono _ hw3) hpub.1 nc n1 (fun k e => ?_) hc'.1 hc'.2)
            have := un k e; rw [this] at en1; exact (Option.some.inj en1).symm
          · rw [if_neg hc']; exact Sim.stuck
    · cases h
  | .span p, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tp, hp, h⟩ := h
    rcases oite h with ⟨hpub, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [eval]
      exact Sim.bind (eval_sim hc p tp hp w) fun w1 v1 v2 _ vp =>
        Sim.bind Sim.must fun w2 p1 p2 _ ⟨e2, ep1, ep2⟩ => by
          have ep := place_eq vp ep1 ep2 hpub
          subst ep
          exact Sim.pure ⟨rfl, rfl⟩
    · cases h
  | .toInt _, t, h, w => by simp [ty] at h
  | .toPtr _, t, h, w => by simp [ty] at h
  | .load n p, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tp, hp, h⟩ := h
    rcases oite h with ⟨hpub, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [eval]
      exact Sim.bind (eval_sim hc p tp hp w) fun w1 v1 v2 _ vp =>
        Sim.bind Sim.must fun w2 p1 p2 _ ⟨e2, ep1, ep2⟩ => by
          subst e2
          have ep := place_eq vp ep1 ep2 hpub
          subst ep
          exact Sim.bind (Sim.fetch' p1 n n) fun w3 l1 l2 _ ⟨⟨e3, hb, hlo, hhi, hl1, hl2, hc⟩, hd⟩ => by
            subst e3
            refine (Sim.must (R := R)).weaken fun w4 a b _ ⟨e4, ea, eb⟩ => ?_
            subst e4
            unfold loadT
            split
            · rename_i g m r
              have hl := (vp.2 p1 (place_ptr ep1)).2
              have : l1 = l2 := List.ext_getElem? fun i => by
                by_cases hi : i < n
                · exact hc i hi (.inl (hl.1 ▸ hl.2.1))
                · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
              subst this
              rw [ea] at eb; cases eb
              obtain ⟨d1, d2, d3⟩ := hd (hl.1 ▸ hl.2.1)
              rw [hl.1] at d1 d2
              exact tab_vr d3 hl.2.2 (by omega) (d2 ▸ ea)
            · rename_i l _
              split
              · rename_i hf
                have hl := (vp.2 p1 (place_ptr ep1)).2
                have : l1 = l2 := List.ext_getElem? fun i => by
                  by_cases hi : i < n
                  · exact hc i hi (holds_full _ hl n hf i hi (by omega) (by omega))
                  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                subst this
                rw [ea] at eb; exact Option.some.inj eb
              · trivial
            · trivial
    · cases h
  | .store n p v, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tp, hp, tv, hv, h⟩ := h
    rcases oite h with ⟨hpub, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hpub
      simp only [eval]
      exact Sim.bind (eval_sim hc p tp hp w) fun w1 v1 v2 _ vp =>
        Sim.bind Sim.must fun w2 p1 p2 _ ⟨e2, ep1, ep2⟩ =>
        Sim.bind (eval_sim hc v tv hv w2) fun w3 u1 u2 hw3 vv =>
        Sim.bind Sim.must fun w4 l1 l2 _ ⟨e4, el1, el2⟩ => by
          subst e2; subst e4
          have ep := place_eq vp ep1 ep2 hpub.1
          subst ep
          refine Sim.bind (Sim.put p1 n (encode_length el1 ▸ encode_length el2 ▸ rfl) fun i hi hb hlo hhi hpc => ?_)
            fun w5 _ _ _ e5 => e5 ▸ Sim.pure vv
          rcases hpub.2 with hq | hq
          · have e := VR.pub _ vv hq
            subst e
            rw [el1] at el2; cases el2; rfl
          · exfalso
            exact hides_clear ((place_ptr ep1 ▸ place_ptr ep2 ▸ vp).mono _ hw3) (.num n) hq n (fun _ e => by cases e; rfl)
              i (encode_length el1 ▸ hi) hlo hhi hpc
    · cases h
  | .probe n p, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tp, hp, h⟩ := h
    rcases oite h with ⟨hpub, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [eval]
      exact Sim.bind (eval_sim hc p tp hp w) fun w1 v1 v2 _ vp =>
        Sim.bind Sim.must fun w2 p1 p2 _ ⟨e2, ep1, ep2⟩ => by
          subst e2
          have ep := place_eq vp ep1 ep2 hpub
          subst ep
          exact Sim.bind (Sim.fetch p1 n n) fun w3 _ _ _ _ => Sim.pure ⟨rfl, rfl⟩
    · cases h
  | .copy over d s nc, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨td, hd, ts, hs, tn, hn, h⟩ := h
    rcases oite h with ⟨hpub, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [Bool.and_eq_true] at hpub
      obtain ⟨⟨⟨hdp, hsp⟩, hnp⟩, hq⟩ := hpub
      simp only [eval]
      exact Sim.bind (eval_sim hc d td hd w) fun w1 v1 v2 _ vd =>
        Sim.bind Sim.must fun w2 d1 d2 _ ⟨e2, ed1, ed2⟩ =>
        Sim.bind (eval_sim hc s ts hs w2) fun w3 u1 u2 hw3 vs =>
        Sim.bind Sim.must fun w4 q1 q2 _ ⟨e4, eq1, eq2⟩ =>
        Sim.bind (numSim hn (eval_sim hc nc tn hn w4)) fun w5 x1 x2 hw5 ⟨vn, un⟩ =>
        Sim.bind Sim.must fun w6 n1 n2 _ ⟨e6, en1, en2⟩ => by
          subst e2; subst e4; subst e6
          have ed := place_eq vd ed1 ed2 hdp; subst ed
          have es := place_eq vs eq1 eq2 hsp; subst es
          have en := nat_eq vn en1 en2 hnp; subst en
          have hnk : ∀ k, nc = .num k → n1 = k := fun k e => by
            have := un k e; rw [this] at en1; exact (Option.some.inj en1).symm
          have vd' := (place_ptr ed1 ▸ place_ptr ed2 ▸ vd).mono _ (W.le_trans hw3 hw5)
          have vs' := (place_ptr eq1 ▸ place_ptr eq2 ▸ vs).mono _ hw5
          by_cases hc' : (over || d1.apart n1 q1 n1) = true
          · rw [if_pos hc']
            refine Sim.bind (Sim.fetch q1 n1 1) fun w7 l1 l2 _ ⟨e7, hb, hlo, hhi, hl1, hl2, hcl⟩ => ?_
            subst e7
            refine Sim.bind (Sim.put d1 1 (hl1.trans hl2.symm) fun i hi hb' hlo' hhi' hpc => ?_) fun w8 _ _ _ e8 => e8 ▸ Sim.pure vd'
            rw [hl1] at hi
            simp only [copies, Bool.or_eq_true] at hq
            rcases hq with hq | hq
            · exact absurd hpc (hides_clear vd' nc hq n1 hnk i hi hlo' hhi')
            · split at hq
              · exact hcl i hi (holds_full _ (vs'.2 q1 rfl).2 n1 rfl i hi (by omega) (by omega))
              · exact hcl i hi (holds_full _ (vs'.2 q1 rfl).2 n1 rfl i hi (by omega) (by omega))
              · cases beq_iff_eq.1 hq
                refine hcl i hi (.inr ?_)
                rw [(vs'.2 q1 rfl).2 _ (by omega) (by omega)]
                have := ((vd'.2 d1 rfl).2 _ hlo' hhi').1 hpc
                omega
              · cases hq
          · rw [if_neg hc']; exact Sim.stuck
    · cases h
  | .fill d v nc, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨td, hd, tv, hv, tn, hn, h⟩ := h
    rcases oite h with ⟨hpub, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hpub
      obtain ⟨⟨hdp, hnp⟩, hq⟩ := hpub
      simp only [eval]
      exact Sim.bind (eval_sim hc d td hd w) fun w1 v1 v2 _ vd =>
        Sim.bind Sim.must fun w2 d1 d2 _ ⟨e2, ed1, ed2⟩ =>
        Sim.bind (eval_sim hc v tv hv w2) fun w3 u1 u2 hw3 vv =>
        Sim.bind Sim.must fun w4 y1 y2 _ ⟨e4, ey1, ey2⟩ =>
        Sim.bind (numSim hn (eval_sim hc nc tn hn w4)) fun w5 x1 x2 hw5 ⟨vn, un⟩ =>
        Sim.bind Sim.must fun w6 n1 n2 _ ⟨e6, en1, en2⟩ => by
          subst e2; subst e4; subst e6
          have ed := place_eq vd ed1 ed2 hdp; subst ed
          have en := nat_eq vn en1 en2 hnp; subst en
          have hnk : ∀ k, nc = .num k → n1 = k := fun k e => by
            have := un k e; rw [this] at en1; exact (Option.some.inj en1).symm
          have vd' := (place_ptr ed1 ▸ place_ptr ed2 ▸ vd).mono _ (W.le_trans hw3 hw5)
          refine Sim.bind (Sim.put d1 1 (by simp) fun i hi hb' hlo' hhi' hpc => ?_) fun w8 _ _ _ e8 => e8 ▸ Sim.pure vd'
          rw [nat_eq vv ey1 ey2 hq]
    · cases h
  | .apart p n q k, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨tp, hp, tn, hn, tq, hq, tk, hk, h⟩ := h
    subst h
    simp only [eval]
    exact Sim.bind (eval_sim hc p tp hp w) fun w1 _ _ _ _ => Sim.bind Sim.must fun w2 p1 p2 _ _ =>
      Sim.bind (eval_sim hc n tn hn w2) fun w3 _ _ _ _ => Sim.bind Sim.must fun w4 n1 n2 _ _ =>
      Sim.bind (eval_sim hc q tq hq w4) fun w5 _ _ _ _ => Sim.bind Sim.must fun w6 q1 q2 _ _ =>
      Sim.bind (eval_sim hc k tk hk w6) fun w7 _ _ _ _ => Sim.bind Sim.must fun w8 x1 x2 _ _ => by
        by_cases a1 : p1.apart n1 q1 x1 = true
        · by_cases a2 : p2.apart n2 q2 x2 = true
          · rw [if_pos a1, if_pos a2]; exact Sim.pure ⟨rfl, rfl⟩
          · rw [if_neg a2]; exact Sim.stuck'
        · rw [if_neg a1]; exact Sim.stuck
  | .alloca n, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tn, hn, h⟩ := h
    rcases oite h with ⟨hnp, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [eval]
      exact Sim.bind (eval_sim hc n tn hn w) fun w1 v1 v2 _ vn =>
        Sim.bind Sim.must fun w2 n1 n2 _ ⟨e2, en1, en2⟩ => by
          subst e2
          have en := nat_eq vn en1 en2 hnp; subst en
          exact Sim.bind (Sim.see (fun e he => by simp at he; subst he; exact allowed_word _)) fun w3 _ _ _ e3 => by
            subst e3
            exact (Sim.birth n1 16 (fun _ => False)).weaken fun w4 a b _ ⟨e4, eab, ea⟩ => by
              subst e4; subst eab; subst ea
              exact ⟨rfl, fun p e => by cases e; exact ⟨by simp [W.grow], fun o _ _ => by simp [W.grow]⟩⟩
    · cases h
  | .scope x n align body, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tn, hn, tb, hb, h⟩ := h
    rcases oite h with ⟨hq, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [Bool.and_eq_true] at hq
      simp only [eval]
      exact Sim.bind (eval_sim hc n tn hn w) fun w1 v1 v2 _ vn =>
        Sim.bind Sim.must fun w2 n1 n2 _ ⟨e2, en1, en2⟩ => by
          subst e2
          have en := nat_eq vn en1 en2 hq.1; subst en
          refine Sim.bind Sim.size fun w3 b1 b2 _ ⟨e3, eb1, eb2⟩ => ?_
          subst e3; subst eb1; subst eb2
          refine Sim.bind (Sim.see (fun e he => by simp at he; subst he; exact allowed_word _)) fun w4 _ _ _ e4 => ?_
          subst e4
          refine Sim.closing (Sim.bind (Sim.birth n1 align (layF (var ats Ev x))) fun w5 a1 a2 _ ⟨e5, ea, ea1⟩ => ?_)
          subst e5; subst ea; subst ea1
          refine Sim.bind (Sim.assign x ?_) fun w6 _ _ _ e6 => e6 ▸ eval_sim hc body tb hb _
          have hf := hq.2
          generalize var ats Ev x = tx at hf ⊢
          cases tx with
          | pub => exact rfl
          | ptr l =>
            refine ⟨rfl, fun p e => ?_⟩
            cases e
            refine ⟨by simp [W.grow], ?_⟩
            cases l with
            | none => intro o _ _; simp [W.grow, layF]
            | all => exact .inr fun o _ _ => by simp [W.grow, layF]
            | range a k => intro o _ _; simp [W.grow, layF]
            | tab => cases hf
          | _ => simp [T.fresh] at hf
    · cases h
  | .seq a b, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ta, ha, hb⟩ := h
    simp only [eval]
    exact Sim.bind (eval_sim hc a ta ha w) fun w1 _ _ _ _ => eval_sim hc b t hb w1
  | .ite c a b, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tc, hcc, ta, ha, tb, hb, h⟩ := h
    rcases oite h with ⟨hp, h⟩ | ⟨_, h⟩
    · have ht := Option.some.inj h; subst ht
      simp only [eval]
      exact Sim.bind (eval_sim hc c tc hcc w) fun w1 v1 v2 _ vc =>
        Sim.bind Sim.must fun w2 c1' c2' _ ⟨e2, ec1, ec2⟩ => by
          subst e2
          have e := VR.pub _ vc hp; subst e
          rw [ec1] at ec2; cases ec2
          refine Sim.bind (Sim.see (fun e he => by simp at he; subst he; exact allowed_turn _)) fun w3 _ _ _ e3 => ?_
          subst e3
          cases c1'
          · exact (eval_sim hc b tb hb _).weaken fun _ _ _ _ v => v.sub _ (T.le_join_right _ _)
          · exact (eval_sim hc a ta ha _).weaken fun _ _ _ _ v => v.sub _ (T.le_join_left _ _)
    · cases h
  | .loop body next, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨tb, hb, tn, hn, h⟩ := h
    subst h
    simp only [eval]
    refine Sim.turns (fun w1 => ?_) k1 k2 w
    refine Sim.bind (Sim.tryCatch (R' := R) (eval_sim hc body tb hb w1) ?_) fun w2 _ _ _ _ =>
      (eval_sim hc next tn hn w2).weaken fun _ _ _ _ _ => trivial
    intro w2 j1 j2 _ hj
    cases j1 <;> cases j2 <;> simp only [JR] at hj <;> simp only [Option.elim, ite_true, ite_false, reduceCtorEq]
    · exact Sim.throw trivial
    · exact Sim.pure (VR.unset _ tb)
    · exact Sim.throw hj
  | .brk, t, h, w => by simp only [eval]; exact Sim.throw trivial
  | .cont, t, h, w => by simp only [eval]; exact Sim.throw trivial
  | .ret e, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨te, he, h⟩ := h
    rcases oite h with ⟨hl, h⟩ | ⟨_, h⟩
    · simp only [eval]
      exact Sim.bind (eval_sim hc e te he w) fun w1 v1 v2 _ v => Sim.throw (v.sub _ hl)
    · cases h
  | .call g args, t, h, w => by
    simp only [ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨tf, hf, ts, hts, h⟩ := h
    split at h
    · rename_i ks
      simp only [eval]
      refine Sim.bind (eval_sim hc g _ hf w) fun w1 v1 v2 _ vf => ?_
      obtain ⟨rfl, _, k⟩ := vf
      cases v1 with
      | fn f =>
        obtain ⟨a, ha, le⟩ := callAny_vr h (k f rfl)
        exact Sim.bind (evals_sim hc args ts hts w1) fun w2 l1 l2 _ vl =>
          (hc f ts a l1 l2 w2 _ R ha vl).weaken fun _ _ _ _ v => le v
      | _ => exact Sim.stuck
    · simp only [eval]
      refine Sim.bind (eval_sim hc g _ hf w) fun w1 v1 v2 _ vf => ?_
      obtain ⟨rfl, k⟩ := vf
      cases v1 <;> first | exact Sim.stuck | cases k
    · cases h
  | .nil, t, h, w => by simp [ty] at h
  | .arg .., t, h, w => by simp [ty] at h
theorem evals_sim (hc : CallOK P K far c1 c2) : ∀ (c : Code) (ts : List T), tys P K ats Ev R c = some ts → ∀ w,
    Sim P far (var ats Ev) R w (evals c1 k1 c) (evals c2 k2 c) (fun w' a b => ArgsVR P.data.length w' ts a b)
  | .nil, ts, h, w => by
    simp only [tys, Option.some.injEq] at h; subst h
    simp only [evals]; exact Sim.pure trivial
  | .arg a r, ts, h, w => by
    simp only [tys, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ta, ha, tr, hr, h⟩ := h
    subst h
    simp only [evals]
    refine Sim.bind (eval_sim hc a ta ha w) fun w1 v1 v2 _ va => ?_
    by_cases u1 : v1 = .unset
    · rw [if_pos u1]; exact Sim.stuck
    · by_cases u2 : v2 = .unset
      · rw [if_pos u2]; exact Sim.stuck'
      · rw [if_neg u1, if_neg u2]
        exact Sim.bind (evals_sim hc r tr hr w1) fun w2 l1 l2 hw2 vr => Sim.pure ⟨va.mono _ hw2, vr⟩
  | .unset, _, h, _ | .num _, _, h, _ | .fn _, _, h, _ | .glob _, _, h, _ | .get _, _, h, _ | .set _ _, _, h, _
  | .bin .., _, h, _ | .cast .., _, h, _ | .step .., _, h, _ | .narrow .., _, h, _ | .span _, _, h, _ | .toInt _, _, h, _
  | .toPtr _, _, h, _ | .load .., _, h, _ | .store .., _, h, _ | .probe .., _, h, _ | .copy .., _, h, _ | .fill .., _, h, _
  | .apart .., _, h, _ | .alloca _, _, h, _ | .scope .., _, h, _ | .seq .., _, h, _ | .ite .., _, h, _ | .loop .., _, h, _
  | .brk, _, h, _ | .cont, _, h, _ | .ret _, _, h, _ | .call .., _, h, _ | .stop, _, h, _ => by simp [tys] at h
end

end Main

/-! ## Names and lists -/

theorem enc_inj : ∀ {l l' : List UInt8}, l.foldr (fun c a => c.toNat + 1 + 512 * a) 0 = l'.foldr (fun c a => c.toNat + 1 + 512 * a) 0 → l = l'
  | [], [], _ => rfl
  | [], c :: r, h => by simp at h; omega
  | c :: r, [], h => by simp at h
  | c :: r, c' :: r', h => by
    simp only [List.foldr_cons] at h
    have := c.toNat_lt; have := c'.toNat_lt
    have e1 : c.toNat = c'.toNat := by omega
    have e2 : r.foldr (fun c a => c.toNat + 1 + 512 * a) 0 = r'.foldr (fun c a => c.toNat + 1 + 512 * a) 0 := by omega
    rw [UInt8.toNat_inj.1 e1, enc_inj e2]

theorem key_inj {s t : String} (h : key s = key t) : s = t := by
  have := enc_inj h
  apply String.toByteArray_inj.1
  cases hs : s.toByteArray; cases ht : t.toByteArray
  rw [hs, ht] at this
  simp only at this
  rw [Array.toList_inj] at this
  rw [this]

theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β} (h : (a, b) ∈ l) :
    (l.lookup a).isSome := by
  induction l with
  | nil => cases h
  | cons x r ih =>
    rcases x with ⟨a', b'⟩
    simp only [List.lookup]
    by_cases e : a = a'
    · subst e; simp
    · simp only [List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩ | h
      · exact absurd rfl e
      · have : (a == a') = false := by simp [e]
        rw [this]; exact ih h

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x r ih =>
    rcases x with ⟨a', b'⟩
    simp only [List.lookup] at h
    by_cases e : a = a'
    · subst e; simp at h; subst h; exact List.mem_cons_self
    · have : (a == a') = false := by simp [e]
      rw [this] at h; exact List.mem_cons_of_mem _ (ih h)

/-! ## Calls -/

section
variable {P : Program} {K : Plan} {X : Outside} {far fixed : List String}

theorem ArgsVR.length {nD : Nat} {w : W} : ∀ {ts : List T} {l1 l2 : List Val}, ArgsVR nD w ts l1 l2 →
    l1.length = ts.length ∧ l2.length = ts.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, ⟨_, b⟩ => by simp [(ArgsVR.length b).1, (ArgsVR.length b).2]

theorem ArgsVR.get {nD : Nat} {w : W} : ∀ {ts : List T} {l1 l2 : List Val}, ArgsVR nD w ts l1 l2 →
    ∀ i (h : i < ts.length) (h1 : i < l1.length) (h2 : i < l2.length), VR nD w ts[i] l1[i] l2[i]
  | _ :: _, _ :: _, _ :: _, ⟨a, _⟩, 0, _, _, _ => a
  | _ :: _, _ :: _, _ :: _, ⟨_, b⟩, i + 1, h, h1, h2 =>
    ArgsVR.get b i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem ArgsVR.outward {nD : Nat} {w : W} : ∀ {ts : List T} {l1 l2 : List Val}, ArgsVR nD w ts l1 l2 →
    ts.all (fun t => t == .flat || t == .ptr .none) = true →
    l1 = l2 ∧ ∀ p, .ptr p ∈ l1 → ∀ o, p.lo ≤ o → o < p.hi → ¬ w.pubc p.blk o
  | [], [], [], _, _ => ⟨rfl, fun _ h => by cases h⟩
  | t :: _, a :: _, b :: _, ⟨v, r⟩, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨e, k⟩ := ArgsVR.outward r (by simpa using h.2)
    rcases h.1 with rfl | rfl
    · refine ⟨by rw [v.1, e], fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact absurd v.2 (by simp [plain])
      · exact k p hp
    · refine ⟨by rw [v.1, e], fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact (v.2 p rfl).2
      · exact k p hp

/-- A body in variables of its own. -/
theorem Sim.frame {E E' : Nat → T} {R t : T} {w : W} {a1 a2 : Array Val} {c1 c2 : M Val} (hs : a1.size = a2.size)
    (hv : ∀ x (h1 : x < a1.size) (h2 : x < a2.size), VR P.data.length w (E' x) a1[x] a2[x])
    (h : Sim P far E' R w c1 c2 (fun w' a b => VR P.data.length w' t a b)) :
    Sim P far E R w
      (act (fun s => some ((s.mem.size, s.vars), { s with vars := a1 })) >>= fun x => NistP.Edge.closing x.1 (fun _ => x.2) c1)
      (act (fun s => some ((s.mem.size, s.vars), { s with vars := a2 })) >>= fun x => NistP.Edge.closing x.1 (fun _ => x.2) c2)
      (fun w' a b => VR P.data.length w' t a b) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  simp only [bind_run, act_run, Option.map_some, Option.bind_some, NistP.Edge.closing, hr.size1, hr.size2] at e1 e2
  cases q1 : c1 { s1 with vars := a1 } with
  | none => rw [q1] at e1; cases e1
  | some p1 =>
    cases q2 : c2 { s2 with vars := a2 } with
    | none => rw [q2] at e2; cases e2
    | some p2 =>
      rw [q1, Option.map_some, Option.some.injEq] at e1
      rw [q2, Option.map_some, Option.some.injEq] at e2
      obtain ⟨w1, hw1, hr1, ho⟩ := h { s1 with vars := a1 } { s2 with vars := a2 } p1.1 p1.2 p2.1 p2.2
        ⟨hr.size1, hr.size2, hr.load1, hr.load2, hr.cells, hr.seen, hr.calls, hs, hv⟩ q1 q2
      have hd : P.data.length ≤ w.n := hr.size1 ▸ data_lt hr.load1
      have hw : w.le ⟨w.n, w1.pubc⟩ := ⟨Nat.le_refl _, fun b hb => hw1.2 b hb⟩
      simp only [Prod.mk.injEq] at e1 e2
      obtain ⟨er1, rfl⟩ := e1
      obtain ⟨er2, rfl⟩ := e2
      refine ⟨⟨w.n, w1.pubc⟩, hw, ?_, ?_⟩
      · refine ⟨?_, ?_, loaded_shrink hr1.load1 _ hd, loaded_shrink hr1.load2 _ hd, ?_, hr1.seen, hr1.calls, hr.vsize,
          fun x h1 h2 => (hr.vars x h1 h2).mono _ hw⟩
        · simp [hr1.size1]; exact Nat.min_eq_left hw1.1
        · simp [hr1.size2]; exact Nat.min_eq_left hw1.1
        · intro b o hb hp
          dsimp only
          rw [cell_shrink _ _ _ _ hb, cell_shrink _ _ _ _ hb]
          exact hr1.cells b o (Nat.lt_of_lt_of_le hb hw1.1) hp
      · rcases p1 with ⟨x1, u1⟩; rcases p2 with ⟨x2, u2⟩
        subst er1; subst er2
        cases x1 with
        | ok v1 =>
          cases x2 with
          | ok v2 => exact VR.outlive ho w.n
          | error => exact ho.elim
        | error j1 =>
          cases x2 with
          | ok => exact ho.elim
          | error j2 =>
            have := JR.outlive ho w.n
            cases j1 <;> cases j2 <;> simp only [JR] at this ho ⊢ <;> first | trivial | exact this

theorem Sim.outside (hX : Tame X far fixed) {E : Nat → T} {R : T} {w : W} {f : String} {args : List Val} (hf : f ∈ far)
    (hp : ∀ p, .ptr p ∈ args → ∀ o, p.lo ≤ o → o < p.hi → ¬ w.pubc p.blk o) :
    Sim P far E R w (act fun s => (X f args s.mem).map fun r => (r.1, { s with mem := r.2 }))
      (act fun s => (X f args s.mem).map fun r => (r.1, { s with mem := r.2 })) (fun _ a b => f ∈ fixed → a = b) := by
  intro s1 s2 r1 t1 r2 t2 hr e1 e2
  rw [act_run] at e1 e2
  cases q1 : X f args s1.mem with
  | none => rw [q1] at e1; cases e1
  | some p1 =>
    cases q2 : X f args s2.mem with
    | none => rw [q2] at e2; cases e2
    | some p2 =>
      rw [q1] at e1; rw [q2] at e2
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1 e2
      obtain ⟨rfl, rfl⟩ := e1; obtain ⟨rfl, rfl⟩ := e2
      obtain ⟨a1, b1, c1, d1⟩ := hX f hf args s1.mem p1.1 p1.2 q1
      obtain ⟨a2, b2, c2, _⟩ := hX f hf args s2.mem p2.1 p2.2 q2
      have ld : ∀ {m m' : Mem}, P.Loaded m → (∀ b : Nat, m[b]?.any (·.writable) = false → m'[b]? = m[b]?) → P.Loaded m' :=
        fun h k g d hd => by rw [k g (by rw [h g d hd]; rfl), h g d hd]
      have same : ∀ {m m' : Mem}, (∀ b o, m'.cell b o ≠ m.cell b o → ∃ p, Val.ptr p ∈ args ∧ p.blk = b ∧ p.lo ≤ o ∧ o < p.hi) →
          ∀ b o, w.pubc b o → m'.cell b o = m.cell b o := fun k b o h => Decidable.byContradiction fun n => by
        obtain ⟨p, h1, rfl, h3, h4⟩ := k b o n
        exact hp p h1 o h3 h4 h
      refine ⟨w, W.le_refl w, ⟨a1.trans hr.size1, a2.trans hr.size2, ld hr.load1 b1, ld hr.load2 b2, fun b o hb h => ?_,
        hr.seen, hr.calls, hr.vsize, hr.vars⟩, fun h => (d1 h _ _ _ (hr.size2.trans hr.size1.symm) q2).symm⟩
      exact (same c1 b o h).trans ((hr.cells b o hb h).trans (same c2 b o h).symm)

theorem inside (hK : K.ok P = true) {f : String} {l : List Sig} (h : K.sigs.lookup (key f) = some l) :
    ∃ F, P.funcs.lookup f = some F ∧ ∀ s ∈ l, s.fits P K F = true := by
  simp only [Plan.ok, Plan.covers, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hK
  obtain ⟨⟨g, G⟩, hg, e⟩ := hK.1.2 _ (mem_of_lookup h)
  cases key_inj e
  obtain ⟨F, hF⟩ := Option.isSome_iff_exists.1 (lookup_of_mem hg)
  refine ⟨F, hF, fun s hs => hK.1.1 _ (mem_of_lookup hF) s ?_⟩
  simp only [h, Option.getD_some]; exact hs

theorem run_sim (hK : K.ok P = true) (hX : Tame X far fixed) (hfar : K.far = far.map key) (hfix : K.fixed = fixed.map key) :
    ∀ n1 n2, CallOK P K far (run P X n1) (run P X n2)
  | 0, _ => fun _ _ _ _ _ _ _ _ _ _ => Sim.stuck
  | _ + 1, 0 => fun _ _ _ _ _ _ _ _ _ _ => Sim.stuck'
  | n1 + 1, n2 + 1 => by
    intro f ts t args1 args2 w E R h va
    have ih := run_sim hK hX hfar hfix n1 n2
    unfold callT at h
    split at h
    · rename_i l hl
      obtain ⟨F, hF, fits⟩ := inside hK hl
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      have hm := fits s (List.mem_of_find?_eq_some hs)
      have hp := List.find?_some hs
      simp only [Sig.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hm hp
      obtain ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩ := hm
      obtain ⟨tb, htb⟩ := Option.isSome_iff_exists.1 m4
      obtain ⟨l1, l2⟩ := va.length
      simp only [run, hF]
      refine Sim.bind (Sim.see fun e he g a eg => ?_) fun w1 _ _ _ e1 => ?_
      · simp only [List.mem_singleton] at he; subst he; cases eg; exact .inl (by simp [hF])
      subst e1
      refine Sim.bind Sim.need fun w2 _ _ _ e2 => ?_
      subst e2
      refine Sim.frame (E' := var s.ats s.vars) (by simp [l1, l2]) (fun x h1 h2 => ?_) ?_
      · by_cases hx : x < ts.length
        · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_left (by simp; omega)]
          simp only [List.getElem_toArray]
          refine ((va.get x hx (by omega) (by omega)).sub _ (hp.2 (ts[x], s.params[x]'(by omega)) ?_)).sub _
            (m3 (s.params[x]'(by omega), x) ?_)
          · exact List.mem_iff_getElem.2 ⟨x, by simp; omega, by simp⟩
          · exact List.mem_iff_getElem.2 ⟨x, by simp; omega, by simp⟩
        · rw [Array.getElem_append_right (by simp; omega), Array.getElem_append_right (by simp; omega)]
          simp only [Array.getElem_replicate]
          exact VR.unset _ _
      · refine Sim.tryCatch (R' := s.ret) (Sim.bind (eval_sim ih F.body tb htb w2) fun _ _ _ _ _ => Sim.pure (VR.unset _ _)) ?_
        intro w3 j1 j2 _ hj
        cases j1 <;> cases j2 <;> simp only [JR] at hj
        · exact Sim.stuck
        · exact Sim.stuck
        · exact Sim.pure hj
    · rename_i hl
      rcases oite h with ⟨hc, h⟩ | ⟨_, h⟩
      · simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        have ht := Option.some.inj h; subst ht
        have hn : P.funcs.lookup f = none := by
          simp only [Plan.ok, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hK
          cases e : P.funcs.lookup f with
          | none => rfl
          | some F => exact absurd rfl (hK.2 _ hc.1 _ (mem_of_lookup e))
        obtain ⟨rfl, hp⟩ := va.outward hc.2
        simp only [run, hn]
        have hf : f ∈ far := by
          rw [hfar] at hc
          obtain ⟨g, hg, e⟩ := List.mem_map.1 hc.1
          exact key_inj e ▸ hg
        refine Sim.bind (Sim.see fun e he g a eg => ?_) fun w1 _ _ _ e1 => ?_
        · simp only [List.mem_singleton] at he; subst he; cases eg; exact .inr hf
        subst e1
        refine (Sim.outside hX hf hp).weaken fun w2 a b _ k => ?_
        split
        · rename_i hf
          rw [hfix, List.contains_iff_mem] at hf
          obtain ⟨g, hg, e⟩ := List.mem_map.1 hf
          exact k (key_inj e ▸ hg)
        · trivial
      · cases h

theorem args_entry {nD n : Nat} {secret : List Nat} {a1 a2 : List Val} (h : publicArgs secret a1 = publicArgs secret a2)
    (hb : ∀ a ∈ a1, a.before n = true) : ArgsVR nD ⟨n, fun _ _ => False⟩ (entry a1.length secret) a1 a2 := by
  have gen : ∀ (k : Nat) (a1 a2 : List Val), (∀ a ∈ a1, a.before n = true) →
      (a1.zipIdx k).map (fun a => if a.2 ∈ secret then Val.unset else a.1) = (a2.zipIdx k).map (fun a => if a.2 ∈ secret then Val.unset else a.1) →
      ArgsVR nD ⟨n, fun _ _ => False⟩ ((List.range' k a1.length).map fun i => if i ∈ secret then T.sec else .ptr .none) a1 a2 := by
    intro k a1
    induction a1 generalizing k with
    | nil => intro a2 _ h; cases a2 with | nil => trivial | cons => simp at h
    | cons a r ih =>
      intro a2 hb h
      cases a2 with
      | nil => simp at h
      | cons b r2 =>
        simp only [List.zipIdx_cons, List.map_cons, List.cons.injEq] at h
        simp only [List.length_cons, List.range'_succ, List.map_cons]
        refine ⟨?_, ih (k + 1) r2 (fun x hx => hb x (List.mem_cons_of_mem _ hx)) h.2⟩
        by_cases c : k ∈ secret
        · rw [if_pos c]; trivial
        · have h1 := h.1
          rw [if_neg c, if_neg c] at h1
          rw [if_neg c]
          refine ⟨h1, fun p e => ⟨?_, fun _ _ _ x => x⟩⟩
          have := hb a List.mem_cons_self
          rw [e] at this
          simpa [Val.before] using this
  have := gen 0 a1 a2 hb h
  rwa [← List.range_eq_range'] at this

/-- What the checker accepts is quiet. -/
theorem quiet (hK : K.ok P = true) (hX : Tame X far fixed) (hfar : K.far = far.map key) (hfix : K.fixed = fixed.map key)
    {f : String} {secret : List Nat} (h : K.enters P f secret = true) : Quiet P X f secret far := by
  simp only [Plan.enters, Option.any_eq_true] at h
  obtain ⟨F, hF, h⟩ := h
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  have two : ∀ a1 m1 v1 m1' s1 a2 m2 v2 m2' s2, P.Loaded m1 → P.Loaded m2 → (∀ a ∈ a1, a.before m1.size = true) → m2.size = m1.size →
      publicArgs secret a1 = publicArgs secret a2 → Runs P X f a1 m1 v1 m1' s1 → Runs P X f a2 m2 v2 m2' s2 →
      s1 = s2 ∧ ∀ e ∈ s1, Allowed P far e := by
    intro a1 m1 v1 m1' s1 a2 m2 v2 m2' s2 l1 l2 hb hs hp r1 r2
    obtain ⟨n1, r1⟩ := runs_iff.1 r1; obtain ⟨n2, r2⟩ := runs_iff.1 r2
    have len : a1.length = F.params := by
      cases n1 with
      | zero => simp [run, stuck, act_run] at r1
      | succ n1 =>
        refine Decidable.byContradiction fun c => ?_
        simp [run, hF, bind_run, see, need, act_run, c] at r1
    obtain ⟨w, _, hr, _⟩ := run_sim (far := far) hK hX hfar hfix n1 n2 f _ t a1 a2 ⟨m1.size, fun _ _ => False⟩ (fun _ => .sec) .sec
      ht (len ▸ args_entry hp hb) ⟨#[], m1, []⟩ ⟨#[], m2, []⟩ _ _ _ _
      ⟨rfl, hs, l1, l2, fun _ _ _ x => x.elim, rfl, fun _ x => (nomatch x), rfl, fun _ x => (nomatch x)⟩ r1 r2
    exact ⟨hr.seen, hr.calls⟩
  let Some (k : Nat) (a : List Val) (s : List Event) : Prop :=
    ∃ args m v m', P.Loaded m ∧ m.size = k ∧ publicArgs secret args = a ∧ Runs P X f args m v m' s
  classical
  refine ⟨fun k a => if h : ∃ s, Some k a s then Classical.choose h else [], fun args m v m' seen hl hb hr => ?_⟩
  have ex : ∃ s, Some m.size (publicArgs secret args) s := ⟨seen, args, m, v, m', hl, rfl, rfl, hr⟩
  obtain ⟨a2, m2, v2, m2', l2, e2, p2, r2⟩ := Classical.choose_spec ex
  have := two _ _ _ _ _ _ _ _ _ _ hl l2 hb e2 p2.symm hr r2
  exact ⟨by simp only [dif_pos ex]; exact this.1, fun g a hm => this.2 _ hm g a rfl⟩

theorem ArgsVR.of_get {nD : Nat} {w : W} : ∀ {ts : List T} {l1 l2 : List Val}, l1.length = ts.length → l2.length = ts.length →
    (∀ i (h : i < ts.length) (h1 : i < l1.length) (h2 : i < l2.length), VR nD w ts[i] l1[i] l2[i]) → ArgsVR nD w ts l1 l2
  | [], [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, a, b, h => ⟨h 0 (by simp) (by simp) (by simp), ArgsVR.of_get (by simpa using a) (by simpa using b)
      fun i x y z => h (i + 1) (Nat.succ_lt_succ x) (Nat.succ_lt_succ y) (Nat.succ_lt_succ z)⟩

theorem quietBut (hK : K.ok P = true) (hX : Tame X far fixed) (hfar : K.far = far.map key) (hfix : K.fixed = fixed.map key)
    {f : String} {secret : List Nat} {i off n : Nat} (h : K.entersBut P f secret i off n = true) : QuietBut P X f secret far i off n := by
  simp only [Plan.entersBut, Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨hi, F, hF, h⟩ := h
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  have two : ∀ a1 m1 v1 m1' s1 a2 m2 v2 m2' s2 p, P.Loaded m1 → P.Loaded m2 → (∀ a ∈ a1, a.before m1.size = true) → m2.size = m1.size →
      a1[i]? = some (.ptr p) → (∀ j q, j ≠ i → a1[j]? = some (.ptr q) → q.blk ≠ p.blk ∨ q.hi ≤ p.off + off ∨ p.off + off + n ≤ q.lo) →
      m1.read { p with off := p.off + off } n = m2.read { p with off := p.off + off } n →
      publicArgs secret a1 = publicArgs secret a2 → Runs P X f a1 m1 v1 m1' s1 → Runs P X f a2 m2 v2 m2' s2 →
      s1 = s2 ∧ ∀ e ∈ s1, Allowed P far e := by
    intro a1 m1 v1 m1' s1 a2 m2 v2 m2' s2 p l1 l2 hb hs hp ha hm he r1 r2
    obtain ⟨n1, r1⟩ := runs_iff.1 r1; obtain ⟨n2, r2⟩ := runs_iff.1 r2
    have len : a1.length = F.params := by
      cases n1 with
      | zero => simp [run, stuck, act_run] at r1
      | succ n1 =>
        refine Decidable.byContradiction fun c => ?_
        simp [run, hF, bind_run, see, need, act_run, c] at r1
    have old := args_entry (nD := P.data.length) he hb
    rw [len] at old
    obtain ⟨e1, e2⟩ := old.length
    obtain ⟨w, _, hr, _⟩ := run_sim (far := far) hK hX hfar hfix n1 n2 f _ t a1 a2
      ⟨m1.size, fun b o => b = p.blk ∧ p.off + off ≤ o ∧ o < p.off + off + n⟩ (fun _ => .sec) .sec ht
      (ArgsVR.of_get (by simpa using e1) (by simpa using e2) fun j h0 h1 h2 => by
        have v := old.get j (by simpa using h0) h1 h2
        rw [List.getElem_set]
        have hj : a1[j]? = some a1[j] := List.getElem?_eq_getElem h1
        split
        · rename_i e
          subst e
          simp only [entry, List.getElem_map, List.getElem_range, hi, if_false] at v
          refine ⟨v.1, fun q e => ⟨(v.2 q e).1, fun o _ _ => ?_⟩⟩
          rw [hp, e] at hj; cases hj
          simp only [true_and]; omega
        · rename_i ne
          simp only [entry, List.getElem_map, List.getElem_range] at v ⊢
          split
          · trivial
          · rename_i c
            rw [if_neg c] at v
            refine ⟨v.1, fun q e => ⟨(v.2 q e).1, fun o o1 o2 x => ?_⟩⟩
            have := ha j q (Ne.symm ne) (e ▸ hj)
            obtain ⟨x1, x2, x3⟩ := x
            omega)
      ⟨#[], m1, []⟩ ⟨#[], m2, []⟩ _ _ _ _
      ⟨rfl, hs, l1, l2, fun b o _ ⟨x1, x2, x3⟩ => by
        have := congrArg (·[o - (p.off + off)]?) hm
        simp only [Mem.read, List.getElem?_map, List.getElem?_range (show o - (p.off + off) < n by omega), Option.map_some, Option.some.injEq,
          show p.off + off + (o - (p.off + off)) = o by omega] at this
        exact x1 ▸ this, rfl, fun _ x => (nomatch x), rfl, fun _ x => (nomatch x)⟩ r1 r2
    exact ⟨hr.seen, hr.calls⟩
  let Some (k : Nat) (a : List Val) (c : List Cell) (s : List Event) : Prop :=
    ∃ args m v m' p, P.Loaded m ∧ m.size = k ∧ publicArgs secret args = a ∧ args[i]? = some (.ptr p) ∧
      m.read { p with off := p.off + off } n = c ∧ Runs P X f args m v m' s
  classical
  refine ⟨fun k a c => if h : ∃ s, Some k a c s then Classical.choose h else [], fun args m v m' seen p hl hb hp ha hr => ?_⟩
  have ex : ∃ s, Some m.size (publicArgs secret args) (m.read { p with off := p.off + off } n) s := ⟨seen, args, m, v, m', p, hl, rfl, rfl, hp, rfl, hr⟩
  obtain ⟨a2, m2, v2, m2', p2, l2, e2, q2, hp2, c2, r2⟩ := Classical.choose_spec ex
  have : p2 = p := by
    have := congrArg (·[i]?) q2
    simpa [publicArgs, List.getElem?_zipIdx, hp, hp2, hi] using this
  subst this
  have := two _ _ _ _ _ _ _ _ _ _ _ hl l2 hb e2 hp ha c2.symm q2.symm hr r2
  exact ⟨by simp only [dif_pos ex]; exact this.1, fun g a hm => this.2 _ hm g a rfl⟩

/-- All of a list at once. -/
theorem quiet_all {l : List (String × List Nat)} (hX : Tame X far fixed)
    (h : (K.ok P && K.far == far.map key && K.fixed == fixed.map key && l.all fun e => K.enters P e.1 e.2) = true) :
    ∀ e ∈ l, Quiet P X e.1 e.2 far := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact fun e he => quiet h.1.1.1 hX h.1.1.2 h.1.2 (h.2 e he)

/-- The same in pieces, which the kernel checks one by one: `n` functions from number `a` on, and the others. -/
theorem piece {a : Nat} (n : Nat) (h : ((P.funcs.drop a).take n).all (K.covers P) = true)
    (r : (P.funcs.drop (a + n)).all (K.covers P) = true) : (P.funcs.drop a).all (K.covers P) = true := by
  rw [← List.take_append_drop n (P.funcs.drop a), List.all_append, h, List.drop_drop, r]; rfl

theorem quiet_pieces {l : List (String × List Nat)} (hX : Tame X far fixed) (c : (P.funcs.drop 0).all (K.covers P) = true)
    (h : (K.sigs.all (fun e => P.funcs.any (key ·.1 == e.1)) && K.far.all (fun k => !P.funcs.any (key ·.1 == k)) &&
      K.far == far.map key && K.fixed == fixed.map key && l.all fun e => K.enters P e.1 e.2) = true) :
    ∀ e ∈ l, Quiet P X e.1 e.2 far := by
  simp only [Bool.and_eq_true] at h
  refine quiet_all (K := K) hX ?_
  rw [List.drop_zero] at c
  simp only [Plan.ok, c, h, Bool.and_self]

theorem quietBut_pieces {l : List (String × List Nat × Nat × Nat × Nat)} (hX : Tame X far fixed) (c : (P.funcs.drop 0).all (K.covers P) = true)
    (h : (K.sigs.all (fun e => P.funcs.any (key ·.1 == e.1)) && K.far.all (fun k => !P.funcs.any (key ·.1 == k)) &&
      K.far == far.map key && K.fixed == fixed.map key && l.all fun e => K.entersBut P e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true) :
    ∀ e ∈ l, QuietBut P X e.1 e.2.1 far e.2.2.1 e.2.2.2.1 e.2.2.2.2 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [List.drop_zero] at c
  exact fun e he => quietBut (K := K) (by simp only [Plan.ok, c, h.1.1.1.1, h.1.1.1.2, Bool.and_self]) hX h.1.1.2 h.1.2 (List.all_eq_true.1 h.2 e he)

theorem tame_nil : Tame X [] [] := fun _ h => nomatch h

end

end NistP.Edge.Q
