import Proof.Left.Post
import Proof.Left.Bits
/-! # Objects that begin and end, and calls -/
namespace PQ.Left
open NistP.Edge
variable {Γ : Ctx} {s t : S}

theorem Real.lt {r : Ref} (h : Γ.Real r) (n : ∀ i, r ≠ .loc i) : Γ.at r < Γ.size := by
  cases r with
  | arg => exact h
  | glob => exact Nat.lt_of_lt_of_le h Γ.le
  | loc => exact absurd rfl (n _)

theorem older_lt {x : Fact} {b} (h : Γ.Real x.r) (o : x.older b = true) : Γ.at x.r < Γ.size + b := by
  unfold Fact.older at o
  split at o
  · rename_i e; rw [e]; exact Nat.add_lt_add_left (Nat.blt_eq ▸ o :) _
  · rename_i e; exact Nat.lt_add_right _ (Real.lt h e)

theorem obj_lt {r o} (h : Γ.Real r) (e : s.obj r = some o) : Γ.at r < Γ.size + s.locs.length := by
  cases r with
  | loc i => exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 e).1 _
  | _ => exact Nat.lt_add_right _ (Real.lt h nofun)

/-- The state `t` has the objects of `s` below `b`, whose blocks are unchanged; others have `P`. -/
structure Below (Γ : Ctx) (s t : S) (b : Nat) (m n : View) : Prop where
  args : t.args = s.args
  facts : t.facts = s.facts.filter (Fact.older b)
  cell : ∀ c, c < Γ.size + b → n.cell c = m.cell c ∧ n.extent c = m.extent c

theorem Below.read {b m n} (k : Below Γ s t b m n) (h : Holds Γ s m) {x} (hx : x ∈ t.facts) :
    x ∈ s.facts ∧ n.read (Γ.at x.r) x.off x.n = m.read (Γ.at x.r) x.off x.n := by
  rw [k.facts, List.mem_filter] at hx
  exact ⟨hx.1, by simp only [View.read, (k.cell _ (older_lt (h.facts x hx.1).1 hx.2)).1]⟩

theorem Below.holds {b m n} (k : Below Γ s t b m n) (h : Holds Γ s m) (size : n.size = Γ.size + t.locs.length)
    (objs : ∀ r o, t.obj r = some o → Γ.Real r → s.obj r = some o ∧ Γ.at r < Γ.size + b ∨ r = .loc b ∧ n.extent (Γ.size + b) = o.size) : Holds Γ t n where
  size := size
  const g hg := by
    have := k.cell g (by have := Γ.le; omega)
    rw [this.1, this.2]; exact h.const g hg
  extent r o e real a f := by
    rcases objs r o e real with ⟨p, q⟩ | ⟨rfl, q⟩
    · rw [(k.cell _ q).2]; exact h.extent r o p real a f
    · exact q
  apart r r' o e a real real' ne := by
    rcases objs r o e real with ⟨p, q⟩ | ⟨rfl, q⟩
    · rw [(k.cell _ q).2]; exact h.apart r r' o p a real real' ne
    · refine .inl fun z => ?_
      cases r' with
      | loc i => exact ne (congrArg _ (Nat.add_left_cancel z))
      | _ => have := Real.lt real' nofun; simp only [Ctx.at] at z this; omega
  facts x hx := by rw [(k.read h hx).2]; exact h.facts x (k.read h hx).1
  low x hx := h.low x (k.read h hx).1
  after j o i e := h.after j o i (k.args ▸ e)

theorem Below.bad {b m n m' n'} (k : Below Γ s t b m n) (k' : Below Γ s t b m' n') : Bad Γ s m m' → Bad Γ t n n' :=
  fun ⟨j, o, i, e, real, z, ne⟩ => ⟨j, o, i, k.args ▸ e, real, z, by
    rwa [(k.cell _ (Nat.lt_add_right _ real)).1, (k'.cell _ (Nat.lt_add_right _ real)).1]⟩

theorem Below.equal {b m n m' n'} (k : Below Γ s t b m n) (k' : Below Γ s t b m' n') (h : Holds Γ s m) (h' : Holds Γ s m') (e : Equal Γ s m m')
    (objs : ∀ r o, t.obj r = some o → Γ.Real r → s.obj r = some o ∧ Γ.at r < Γ.size + b ∨ n.cell (Γ.at r) = n'.cell (Γ.at r)) : Equal Γ t n n' where
  cells r o i p real d := by
    rcases objs r o p real with ⟨p, q⟩ | q
    · rw [(k.cell _ q).1, (k'.cell _ q).1]; exact e.cells r o i p real d
    · rw [q]
  facts x hx := by rw [(k.read h hx).2, (k'.read h' hx).2]; exact e.facts x (k.read h hx).1

theorem Vals.set {l : List V} {v : Array Val} {x a y} (h : Vals Γ l v.toList) (k : V.Is Γ a y) : Vals Γ (l.set x a) (v.setIfInBounds x y).toList :=
  ⟨by simpa using h.1, fun i b z p q => by
    rw [Array.toList_setIfInBounds, List.getElem?_set] at q
    rw [List.getElem?_set] at p
    split at p
    · simp only [*, ite_true, Option.ite_none_right_eq_some, Option.some.injEq] at p q; rw [← p.2, ← q.2]; exact k
    · simp only [*, ite_false] at q; exact h.2 i b z p q⟩

theorem Same.set {l : List V} {v v' : Array Val} {x a y} (h : Same l v.toList v'.toList) (e : v.size = v'.size) :
    Same (l.set x a) (v.setIfInBounds x y).toList (v'.setIfInBounds x y).toList := fun i b p q => by
  simp only [Array.toList_setIfInBounds, List.getElem?_set, Array.length_toList, e] at p ⊢
  split at p <;> simp only [*, ite_true, ite_false]
  exact h i b p q

def born (s : S) (x n : Nat) : S :=
  ⟨s.vars.set x (.ptr (.loc s.locs.length) (some 0)), s.args, s.locs ++ [{ size := n, high := 0 }], s.facts.filter (Fact.older s.locs.length)⟩

theorem born_obj {x n r o} (e : (born s x n).obj r = some o) (real : Γ.Real r) :
    s.obj r = some o ∧ Γ.at r < Γ.size + s.locs.length ∨ r = .loc s.locs.length ∧ o.size = n := by
  cases r with
  | loc i =>
    simp only [born, S.obj, List.getElem?_append] at e
    split at e
    · exact .inl ⟨e, obj_lt real e⟩
    · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
      have : i = s.locs.length := by simp at lt; omega
      subst this; simp
  | _ => exact .inl ⟨e, obj_lt real e⟩

theorem born_below {x n al} {m : Mem} (h : Holds Γ s (view m)) :
    Below Γ s (born s x n) s.locs.length (view m) (view (m.push ⟨.replicate n .unset, true, al, none, 0⟩)) :=
  ⟨rfl, rfl, fun c lt => by
    have : c ≠ m.size := by have := h.size; simp only [view] at this; omega
    exact ⟨funext fun o => by simp only [view, Mem.cell_push, this, ite_false], by simp only [view, Mem.extent_push, this, ite_false]⟩⟩

theorem born_holds {x n al} {m : Mem} (h : Holds Γ s (view m)) : Holds Γ (born s x n) (view (m.push ⟨.replicate n .unset, true, al, none, 0⟩)) :=
  (born_below h).holds h (by have := h.size; simp only [view, born, Mem.size_push, List.length_append, List.length_singleton] at this ⊢; omega)
    fun r o e real => (born_obj e real).imp_right fun z => ⟨z.1, by
      have : m.size = _ := h.size
      simp [view, Mem.extent_push, ← this, z.2]⟩

theorem V.outlive_is {a : V} {x b} (h : a.Is Γ x) : (a.outlive b).Is Γ (x.outlive (Γ.size + b)) := by
  have keep : ∀ {r o}, (V.ptr r o).Is Γ x → Γ.at r < Γ.size + b → (V.ptr r o).Is Γ (x.outlive (Γ.size + b)) := fun h lt => by
    obtain ⟨real, p, rfl, e, k⟩ := h
    exact ⟨real, p, by simp [Val.outlive, Val.before, e, lt], e, k⟩
  cases a with
  | ptr r o =>
    cases r with
    | loc i =>
      simp only [V.outlive]
      cases z : Nat.blt i b
      · trivial
      · exact keep h (Nat.add_lt_add_left (Nat.blt_eq ▸ z :) _)
    | _ => exact keep h (Nat.lt_add_right _ (Real.lt h.1 nofun))
  | k | fn => cases h; rfl
  | text j => have e := Γ.old j _ (Nat.le_add_right _ b); rw [← h.1] at e; exact e.symm ▸ h
  | length j => have e := Γ.old (j + 1) _ (Nat.le_add_right _ b); rw [← show x = _ from h] at e; exact e.symm ▸ h
  | _ => trivial

theorem V.outlive_high {a : V} {b} : (a.outlive b).isHigh = a.isHigh := by
  unfold V.outlive; split
  · cases Nat.blt .. <;> rfl
  · rfl

theorem Vals.outlive {l x b} (h : Vals Γ l x) : Vals Γ (l.map (·.outlive b)) (x.map (·.outlive (Γ.size + b))) :=
  ⟨by simpa using h.1, fun i _ _ p q => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at p q
    obtain ⟨_, p, rfl⟩ := p; obtain ⟨_, q, rfl⟩ := q; exact V.outlive_is (h.2 i _ _ p q)⟩

theorem Same.outlive {l x x' b c} (h : Same l x x') : Same (l.map (·.outlive b)) (x.map (·.outlive c)) (x'.map (·.outlive c)) := fun i _ p q => by
  simp only [List.getElem?_map, Option.map_eq_some_iff] at p ⊢
  obtain ⟨a, p, rfl⟩ := p
  rw [h i a p (V.outlive_high ▸ q)]

theorem Res.outlive_is {a : Res} {e b} (h : a.Is Γ e) : (a.outlive b).Is Γ (e.outlive (Γ.size + b)) := by
  cases a with
  | ok => obtain ⟨_, rfl, h⟩ := h; exact ⟨_, rfl, h.outlive⟩
  | ret => obtain ⟨_, rfl, h⟩ := h; exact ⟨_, rfl, V.outlive_is h⟩
  | _ => cases h; rfl

theorem Res.outlive_same {a : Res} {e e' b c} (i : a.Is Γ e) (i' : a.Is Γ e') (h : a.Same e e') : (a.outlive b).Same (e.outlive c) (e'.outlive c) := by
  cases a with
  | ok => obtain ⟨_, rfl, -⟩ := i; obtain ⟨_, rfl, -⟩ := i'; exact Same.outlive h
  | ret => exact fun z => by rw [h (V.outlive_high ▸ z)]
  | _ => trivial

def ended (s : S) (b : Nat) : S := { s with vars := s.vars.map (·.outlive b), locs := s.locs.take b, facts := s.facts.filter (Fact.older b) }

theorem cond_some {α : Type} {c : Bool} {x : Option α} {n r} (h : (bif c then x else fail n) = some r) : c = true ∧ x = some r := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

theorem close_spec {b} : ∀ {a res}, close b a = some res → ∀ x ∈ a, (x.1.outlive b, ended x.2 b) ∈ res ∧ ∃ o, x.2.locs[b]? = some o ∧
    x.2.locs.length = b + 1 ∧ o.out = true ∧ o.free = false ∧ (o.quiet = true ∨ o.size ≤ 8)
  | (r, s) :: l, res, h, x, m => by
    rw [close] at h
    split at h
    case h_2 => cases h
    rename_i o e
    obtain ⟨z, h⟩ := cond_some h
    obtain ⟨u, k, rfl⟩ := Option.map_eq_some_iff.1 h
    rcases List.mem_cons.1 m with rfl | m
    · simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', Bool.or_eq_true, Nat.ble_eq] at z
      exact ⟨List.mem_cons_self .., o, e, z.1.1.1, z.1.1.2, z.1.2, z.2⟩
    · exact (close_spec k x m).imp_left (List.mem_cons_of_mem _)

theorem ended_below {b} {m : Mem} : Below Γ s (ended s b) b (view m) (view (m.shrink (Γ.size + b))) :=
  ⟨rfl, rfl, fun c lt => by
    have : (m.shrink (Γ.size + b))[c]? = m[c]? := by
      rw [Array.shrink_eq_take, Array.take_eq_extract, Array.getElem?_extract]; split
      · simp
      · exact (Array.getElem?_eq_none (by omega)).symm
    exact ⟨funext fun o => by simp only [view, Mem.cell, this], by simp only [view, Mem.extent, this]⟩⟩

theorem ended_obj {b r o} (e : (ended s b).obj r = some o) (real : Γ.Real r) : s.obj r = some o ∧ Γ.at r < Γ.size + b := by
  cases r with
  | loc i =>
    simp only [ended, S.obj, List.getElem?_take, Option.ite_none_right_eq_some] at e
    exact ⟨e.2, Nat.add_lt_add_left e.1 _⟩
  | _ => exact ⟨e, Nat.lt_add_right _ (Real.lt real nofun)⟩

theorem ended_holds {b} {m : Mem} (h : Holds Γ s (view m)) (len : s.locs.length = b + 1) : Holds Γ (ended s b) (view (m.shrink (Γ.size + b))) :=
  ended_below.holds h (by have : m.size = _ := h.size; simp [view, ended, this, len]) fun _ _ e real => .inl (ended_obj e real)

theorem freed_last {m : Mem} {b} (h : m.size = b + 1) : ∃ x : Array Cell, freed m b = [x] ∧ x.size = m.extent b ∧ ∀ i, x[i]?.getD .unset = m.cell b i := by
  have lt : b < m.size := by omega
  refine ⟨m[b].cells, ?_, by simp [Mem.extent, lt], fun i => by simp [Mem.cell, lt]⟩
  rw [freed, List.drop_eq_getElem_cons (by simpa using lt), List.drop_of_length_le (by simp; omega)]; simp

theorem freed_same {m m' : Mem} {b o} (h : Holds Γ s (view m)) (h' : Holds Γ s (view m')) (e : Equal Γ s (view m) (view m')) (ho : s.locs[b]? = some o)
    (len : s.locs.length = b + 1) (out : o.out = true) (free : o.free = false) (z : o.quiet = true ∨ o.size ≤ 8) :
    large (freed m (Γ.size + b)) = large (freed m' (Γ.size + b)) := by
  obtain ⟨x, e1, s1, c1⟩ := freed_last (m := m) (b := Γ.size + b) (by have : m.size = _ := h.size; omega)
  obtain ⟨y, e2, s2, c2⟩ := freed_last (m := m') (b := Γ.size + b) (by have : m'.size = _ := h'.size; omega)
  have a : x.size = o.size := s1.trans (h.extent (.loc b) o ho trivial out free)
  have a' : y.size = o.size := s2.trans (h'.extent (.loc b) o ho trivial out free)
  rw [e1, e2]
  rcases z with z | z
  · simp only [Obj.quiet, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at z
    refine congrArg (large [·]) (Array.ext (a.trans a'.symm) fun i p q => ?_)
    have := (c1 i).trans ((e.cells (.loc b) o i ho trivial (by simp [Obj.Differs, z.1, z.2])).trans (c2 i).symm)
    simpa [p, q] using this
  · simp [large, a, a', Nat.not_lt.2 z]

/-- A scope: the object begins, the body runs, and the object ends. -/
theorem Post.scope {x n al b res v m v' m'} {d d' : Done} (both : Both Γ s ⟨v, m⟩ ⟨v', m'⟩)
    (body : Both Γ (born s x n) ⟨v.setIfInBounds x (.ptr ⟨m.size, 0, n, 0⟩), m.push ⟨.replicate n .unset, true, al, none, 0⟩⟩
        ⟨v'.setIfInBounds x (.ptr ⟨m'.size, 0, n, 0⟩), m'.push ⟨.replicate n .unset, true, al, none, 0⟩⟩ →
      Post Γ b (born s x n) ⟨v.setIfInBounds x (.ptr ⟨m.size, 0, n, 0⟩), m.push ⟨.replicate n .unset, true, al, none, 0⟩⟩
        ⟨v'.setIfInBounds x (.ptr ⟨m'.size, 0, n, 0⟩), m'.push ⟨.replicate n .unset, true, al, none, 0⟩⟩ d d' True)
    (h : close s.locs.length b = some res) :
    Post Γ res s ⟨v, m⟩ ⟨v', m'⟩ ⟨d.e.outlive m.size, ⟨d.c.v.map (·.outlive m.size), d.c.m.shrink m.size⟩, d.l, freed d.c.m m.size ++ d.r⟩
      ⟨d'.e.outlive m'.size, ⟨d'.c.v.map (·.outlive m'.size), d'.c.m.shrink m'.size⟩, d'.l, freed d'.c.m m'.size ++ d'.r⟩ True := by
  have sz : m.size = Γ.size + s.locs.length := both.one.size
  have sz' : m'.size = Γ.size + s.locs.length := both.two.size
  have is : ∀ k, k = Γ.size + s.locs.length → (V.ptr (.loc s.locs.length) (some 0)).Is Γ (.ptr ⟨k, 0, n, 0⟩) := fun _ e => ⟨trivial, _, rfl, e, fun _ z => Option.some.inj z⟩
  obtain ⟨e, o, mo, i, i', st⟩ := body ⟨born_holds both.one, born_holds both.two, both.vars.set (is _ sz), both.vars'.set (is _ sz')⟩
  obtain ⟨mem, y, hy, len, out, free, z⟩ := close_spec h o mo
  rw [sz, sz']
  refine ⟨e, _, mem, Res.outlive_is i, Res.outlive_is i', ⟨⟨ended_holds st.mem.one len, ended_holds st.mem.two len, by simp [ended, len],
    fun k => ended_below.bad ended_below (st.mem.bad ((born_below both.one).bad (born_below both.two) k)), fun eq a => ?_⟩,
    by simpa [ended] using st.vars.outlive, by simpa [ended] using st.vars'.outlive⟩⟩
  have := st.mem.eq ((born_below both.one).equal (born_below both.two) both.one both.two eq fun r o p real => (born_obj p real).imp_right fun z =>
    funext fun k => by simp only [z.1, Ctx.at, view, Mem.cell_push, sz, sz', ite_true])
    ⟨by rw [sz, sz']; exact a.1.set (by simpa using both.vars.1.symm.trans both.vars'.1), trivial⟩
  refine this.imp (ended_below.bad ended_below) fun ⟨q, same, r1, r2⟩ => ⟨ended_below.equal ended_below st.mem.one st.mem.two q fun _ _ p real =>
    .inl (ended_obj p real), by simpa [ended] using same.outlive, Res.outlive_same i i' r1, ?_⟩
  simp only [large_append, r2, freed_same st.mem.one st.mem.two q hy len out free z]

theorem back_spec {vars b} : ∀ {l : Outs} {x}, x ∈ l → match x.1 with
    | .ok _ => (.ok [.low], { x.2 with vars }) ∈ back vars b l
    | .ret v => (.ok [v.outlive b], { x.2 with vars }) ∈ back vars b l
    | _ => True
  | (z, u) :: l, x, m => by
    rcases List.mem_cons.1 m with rfl | m
    · cases z <;> simp [back]
    · have := back_spec (vars := vars) (b := b) m
      split at this <;> cases z <;> simp [back, this]

theorem Holds.vars {m l} (h : Holds Γ s m) : Holds Γ { s with vars := l } m := ⟨h.size, h.const, h.extent, h.apart, h.facts, h.low, h.after⟩
theorem Equal.vars {m m' l} (h : Equal Γ s m m') : Equal Γ { s with vars := l } m m' := ⟨h.cells, h.facts⟩

theorem Vals.pad {a x} (h : Vals Γ a x) (k) : Vals Γ (a ++ List.replicate k .low) (x.toArray ++ Array.replicate k Val.unset).toList :=
  ⟨by simp [h.1], fun i b y p q => by
    simp only [Array.toList_append, Array.toList_replicate, List.getElem?_append, ← h.1] at p q
    split at p
    · rw [ite_eq_left ‹_›] at q; exact h.2 i b y p q
    · rw [(List.getElem?_eq_some_iff.1 p).2.symm, List.getElem_replicate]; trivial⟩

theorem Same.pad {a x x'} (h : Same a x x') (l : a.length = x.length) (l' : a.length = x'.length) (k) :
    Same (a ++ List.replicate k .low) (x.toArray ++ Array.replicate k Val.unset).toList (x'.toArray ++ Array.replicate k Val.unset).toList := fun i b p q => by
  simp only [Array.toList_append, Array.toList_replicate, List.getElem?_append, ← l, ← l'] at p ⊢
  split at p <;> rename_i c <;> simp only [c, ite_true, ite_false]
  exact h i b p q

/-- A call of a function of the program. -/
theorem Post.inside {a x x' k b v m v' m' y y' f} {d d' : Done} (both : Both Γ s ⟨v, m⟩ ⟨v', m'⟩) (ha : Vals Γ a x) (ha' : Vals Γ a x')
    (body : Both Γ { s with vars := a ++ List.replicate k .low } ⟨x.toArray ++ Array.replicate k .unset, m⟩ ⟨x'.toArray ++ Array.replicate k .unset, m'⟩ →
      Post Γ b { s with vars := a ++ List.replicate k .low } ⟨x.toArray ++ Array.replicate k .unset, m⟩ ⟨x'.toArray ++ Array.replicate k .unset, m'⟩ d d' True)
    (q : d.e.value = some y) (q' : d'.e.value = some y') :
    Post Γ (back s.vars s.locs.length b) s ⟨v, m⟩ ⟨v', m'⟩ ⟨.ok [y.outlive m.size], ⟨v, d.c.m.shrink m.size⟩, d.l ++ [.call f []], freed d.c.m m.size ++ d.r⟩
      ⟨.ok [y'.outlive m'.size], ⟨v', d'.c.m.shrink m'.size⟩, d'.l ++ [.call f []], freed d'.c.m m'.size ++ d'.r⟩ (Same a x x') := by
  obtain ⟨e, ⟨z, o⟩, mo, i, i', st⟩ := body ⟨both.one.vars, both.two.vars, ha.pad k, ha'.pad k⟩
  have sz : m.size = Γ.size + s.locs.length := both.one.size
  have sz' : m'.size = Γ.size + s.locs.length := both.two.size
  have s1 : d.c.m.size = m.size := st.mem.one.size.trans (st.mem.top ▸ sz.symm)
  have s2 : d'.c.m.size = m'.size := st.mem.two.size.trans (st.mem.top ▸ sz'.symm)
  have none : ∀ {n : Mem} {j}, n.size = j → freed n j = [] := fun e => by simp [freed, e]
  rw [Mem.shrink_of_le _ _ (Nat.le_of_eq s1), Mem.shrink_of_le _ _ (Nat.le_of_eq s2), none s1, none s2, sz, sz']
  have go : ∀ w : V, (.ok [w], { o with vars := s.vars }) ∈ back s.vars s.locs.length b → w.Is Γ (y.outlive (Γ.size + s.locs.length)) →
      w.Is Γ (y'.outlive (Γ.size + s.locs.length)) → (z.Same d.e d'.e → w.isHigh = false → y = y') → Post Γ (back s.vars s.locs.length b) s ⟨v, m⟩ ⟨v', m'⟩
        ⟨.ok [y.outlive (Γ.size + s.locs.length)], ⟨v, d.c.m⟩, d.l ++ [.call f []], [] ++ d.r⟩
        ⟨.ok [y'.outlive (Γ.size + s.locs.length)], ⟨v', d'.c.m⟩, d'.l ++ [.call f []], [] ++ d'.r⟩ (Same a x x') := fun w mem j j' same =>
    ⟨by simp only [turns_append, e], _, mem, ⟨_, rfl, .cons j ⟨rfl, nofun⟩⟩, ⟨_, rfl, .cons j' ⟨rfl, nofun⟩⟩,
      ⟨st.mem.one.vars, st.mem.two.vars, st.mem.top, st.mem.bad, fun eq p => (st.mem.eq eq.vars ⟨p.2.pad ha.1 ha'.1 k, trivial⟩).imp_right fun t =>
        ⟨t.1.vars, p.1, (fun | 0, _, u, h => by cases u; rw [same t.2.2.1 h] | _ + 1, _, u, _ => nomatch u), t.2.2.2⟩⟩, both.vars, both.vars'⟩
  have := back_spec (vars := s.vars) (b := s.locs.length) mo
  cases z with
  | ok =>
    obtain ⟨_, p, -⟩ := i; obtain ⟨_, p', -⟩ := i'
    rw [p] at q; rw [p'] at q'; cases q; cases q'
    exact go _ this trivial trivial fun _ _ => rfl
  | ret w =>
    obtain ⟨_, p, i⟩ := i; obtain ⟨_, p', i'⟩ := i'
    rw [p] at q; rw [p'] at q'; cases q; cases q'
    exact go _ this (V.outlive_is i) (V.outlive_is i') fun h u => by have := h (V.outlive_high ▸ u); rw [p, p'] at this; cases this; rfl
  | brk | cont => rw [show d.e = _ from i] at q; cases q

end PQ.Left
