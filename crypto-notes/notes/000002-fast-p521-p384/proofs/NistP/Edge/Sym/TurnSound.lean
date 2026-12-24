import NistP.Edge.Sym.CallSound
/-!
# States at the turns of a loop
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word
variable {F : Calls} {σ σ' : Nat → W} {Γ : Ctx} {s t : S} {v : Array Val} {m : Mem}

def Both {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | a :: l, b :: r => R a b ∧ Both R l r
  | [], [] => True
  | _, _ => False

theorem Both.mono {α β : Type} {R R' : α → β → Prop} : ∀ {l r}, Both R l r → (∀ a ∈ l, ∀ b, R a b → R' a b) → Both R' l r
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, k => ⟨k _ (List.mem_cons_self ..) _ h.1, h.2.mono fun a ha => k a (List.mem_cons_of_mem _ ha)⟩

theorem Both.length {α β : Type} {R : α → β → Prop} : ∀ {l r}, Both R l r → l.length = r.length
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) h.2.length

/-- The place holds the number. -/
def Holding (Γ : Ctx) (s : S) (v : Array Val) (m : Mem) : Place → Nat → Prop
  | .var x, n => x < s.nvars ∧ v.getD x .unset = .int n
  | .capped x k, n => x < s.nvars ∧ v.getD x .unset = .int (min n k)
  | .cell j i, n => j < s.top ∧ ∃ o, s.objs.get j = some o ∧ (i + 1) * o.ew ≤ o.len ∧
      Has m (Γ.blkOf (.obj j 0)) (Γ.offOf (.obj j 0) + o.ew * i) o.ew n

def Shape' (s t : S) : Prop := s.top = t.top ∧ s.nvars = t.nvars ∧ ∀ j, j < s.top → ∃ a b, s.objs.get j = some a ∧
  t.objs.get j = some b ∧ a.stamp = b.stamp ∧ a.ew = b.ew ∧ a.len = b.len ∧ a.out = b.out

theorem Shape'.symm (h : Shape' s t) : Shape' t s :=
  ⟨h.1.symm, h.2.1.symm, fun j k => let ⟨a, b, e⟩ := h.2.2 j (h.1 ▸ k); ⟨b, a, e.2.1, e.1, e.2.2.1.symm, e.2.2.2.1.symm, e.2.2.2.2.1.symm, e.2.2.2.2.2.symm⟩⟩

theorem Shape'.trans {u : S} (h : Shape' s t) (k : Shape' t u) : Shape' s u :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, fun j l => by
    obtain ⟨a, b, e1, e2, e⟩ := h.2.2 j l
    obtain ⟨b', c, f1, f2, f⟩ := k.2.2 j (h.1 ▸ l)
    cases e2.symm.trans f1
    exact ⟨a, c, e1, f2, e.1.trans f.1, e.2.1.trans f.2.1, e.2.2.1.trans f.2.2.1, e.2.2.2.trans f.2.2.2⟩⟩

theorem Rel.shape (h : Rel Γ σ s v m) : Shape' s s :=
  ⟨rfl, rfl, fun j k => let ⟨o, e, _⟩ := h.objs j k; ⟨o, o, e, e, rfl, rfl, rfl, rfl⟩⟩

theorem Shape'.live (h : Shape' s t) {r : Ref} (l : s.Live r) : t.Live r := by
  cases r with
  | glob => trivial
  | obj j st =>
    obtain ⟨k, o, e, rfl⟩ := l
    obtain ⟨a, b, e1, e2, e3, _⟩ := h.2.2 j k
    cases e.symm.trans e1
    exact ⟨h.1 ▸ k, b, e2, e3.symm⟩

theorem Holding.shape (h : Shape' s t) {p n} (k : Holding Γ s v m p n) : Holding Γ t v m p n := by
  cases p with
  | var x => exact ⟨h.2.1 ▸ k.1, k.2⟩
  | capped x => exact ⟨h.2.1 ▸ k.1, k.2⟩
  | cell j i =>
    obtain ⟨l, o, e, k⟩ := k
    obtain ⟨a, b, e1, e2, _, e3, e4, _⟩ := h.2.2 j l
    cases e.symm.trans e1
    exact ⟨h.1 ▸ l, b, e2, e3 ▸ e4 ▸ k⟩

theorem cst_is' {n : Nat} (h : n ≤ top) {k w : Nat} (l : n ≤ k) : Num.Is σ ⟨cst n, k, w⟩ n :=
  ⟨by simp only [cst, den, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by unfold top at h; omega)).symm, l⟩

theorem getP_has (h : Rel Γ σ s v m) {p a} (e : getP s p = some a) : ∃ n, a.Is σ n ∧ Holding Γ s v m p n := by
  cases p with
  | var x =>
    simp only [getP] at e
    split at e
    · rename_i n hx
      cases c : Nat.ble n top <;> simp only [c, cond_true, cond_false, reduceCtorEq, Option.some.injEq] at e
      subst e
      exact ⟨n, cst_is' (Nat.le_of_ble_eq_true c) (Nat.le_refl _), h.vars.2 x _ hx⟩
    · rename_i hx
      cases e
      obtain ⟨l, n, e1, e2⟩ := h.vars.2 x _ hx
      exact ⟨n, e2, l, e1⟩
    · rename_i hx
      cases e
      obtain ⟨l, n, _, e1, e2, _⟩ := h.vars.2 x _ hx
      exact ⟨n, e2, l, e1⟩
    · rename_i hx
      cases e
      obtain ⟨l, n, e1, e2, _⟩ := h.vars.2 x _ hx
      exact ⟨n, e2, l, e1⟩
    · cases e
  | capped x k =>
    simp only [getP] at e
    split at e
    · rename_i k' hx
      cases c : Nat.beq k k' <;> simp only [c, cond_true, cond_false, reduceCtorEq, Option.some.injEq] at e
      subst e
      obtain rfl := Nat.eq_of_beq_eq_true c
      obtain ⟨l, n, e2, e1⟩ := h.vars.2 x _ hx
      exact ⟨n, e2, l, e1⟩
    · cases e
  | cell j i =>
    simp only [getP] at e
    cases c : Nat.blt j s.top <;> simp only [c, cond_true, cond_false, reduceCtorEq] at e
    have l : j < s.top := by simpa [Nat.blt_eq] using c
    obtain ⟨o, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨o', e3, _, _, k⟩ := h.objs j l
    cases e1.symm.trans e3
    obtain ⟨k1, n, k2, k3⟩ := k i a e2
    exact ⟨n, k2, l, o, e1, k1, k3⟩

theorem getAll_has (h : Rel Γ σ s v m) : ∀ {ps l}, getAll s ps = some l → ∃ ns, Both (Num.Is σ) l ns ∧ Both (Holding Γ s v m) ps ns
  | [], _, e => by cases e; exact ⟨[], trivial, trivial⟩
  | p :: ps, _, e => by
    simp only [getAll, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨a, e1, l, e2, rfl⟩ := e
    obtain ⟨n, h1, h2⟩ := getP_has h e1
    obtain ⟨ns, h3, h4⟩ := getAll_has h e2
    exact ⟨n :: ns, ⟨h1, h3⟩, ⟨h2, h4⟩⟩

theorem setP_keeps (s : S) (p a) : (setP s p a).b = s.b ∧ (setP s p a).fault = s.fault ∧ (setP s p a).fresh = s.fresh ∧
    ∀ r, (setP s p a).Live r → s.Live r := by
  cases p with
  | var x => exact ⟨rfl, rfl, rfl, fun r h => by cases r <;> exact h⟩
  | capped x => exact ⟨rfl, rfl, rfl, fun r h => by cases r <;> exact h⟩
  | cell j i =>
    simp only [setP]
    split
    · rename_i o0 ho
      refine ⟨rfl, rfl, rfl, fun r h => ?_⟩
      cases r with
      | glob => trivial
      | obj j' st =>
        obtain ⟨k, o, e, rfl⟩ := h
        simp only [Trie.get_set] at e
        split at e
        · cases e; subst j'; exact ⟨k, o0, ho, rfl⟩
        · exact ⟨k, o, e, rfl⟩
    · exact ⟨rfl, rfl, rfl, fun _ h => h⟩

theorem setAll_keeps : ∀ (ps l) (s : S), (setAll s ps l).b = s.b ∧ (setAll s ps l).fault = s.fault ∧ (setAll s ps l).fresh = s.fresh ∧
    ∀ r, (setAll s ps l).Live r → s.Live r
  | [], _, _ | _ :: _, [], _ => ⟨rfl, rfl, rfl, fun _ h => h⟩
  | p :: ps, a :: l, s => by
    have h := setAll_keeps ps l (setP s p a)
    have k := setP_keeps s p a
    exact ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.1.trans k.2.2.1, fun r x => k.2.2.2 r (h.2.2.2 r x)⟩

theorem setP_rel (h : Rel Γ σ s v m) {p a n} (k : Holding Γ s v m p n) (ha : a.Is σ n) :
    Rel Γ σ (setP s p a) v m ∧ Shape' s (setP s p a) := by
  have mv : ∀ {b : V} {x}, b.Is Γ σ s x → b.Is Γ σ (setP s p a) x := fun z =>
    z.move (Nat.le_of_eq (setP_keeps s p a).2.2.1.symm) fun r _ => (setP_keeps s p a).2.2.2 r
  cases p with
  | var x =>
    refine ⟨⟨⟨h.vars.1, fun y b e => ?_⟩, h.size, h.frame, h.objs, h.nz⟩, h.shape⟩
    simp only [setP, Trie.get_set] at e
    split at e
    · cases e; subst y; exact ⟨k.1, k.2 ▸ ofNum_is ha⟩
    · exact ⟨(h.vars.2 y b e).1, mv (h.vars.2 y b e).2⟩
  | capped x =>
    refine ⟨⟨⟨h.vars.1, fun y b e => ?_⟩, h.size, h.frame, h.objs, h.nz⟩, h.shape⟩
    simp only [setP, Trie.get_set] at e
    split at e
    · cases e; subst y; exact ⟨k.1, n, ha, k.2⟩
    · exact ⟨(h.vars.2 y b e).1, mv (h.vars.2 y b e).2⟩
  | cell j i =>
    obtain ⟨l, o, e, k1, k2⟩ := k
    simp only [setP, e] at mv ⊢
    refine ⟨⟨⟨h.vars.1, fun y b e => ⟨(h.vars.2 y b e).1, mv (h.vars.2 y b e).2⟩⟩, h.size, h.frame, fun j' l' => ?_, h.nz⟩,
      rfl, rfl, fun j' l' => ?_⟩
    · obtain ⟨o', e1, e2, e3, e4⟩ := h.objs j' l'
      simp only [Trie.get_set]
      split
      · subst j'
        cases e.symm.trans e1
        refine ⟨_, rfl, e2, e3, fun i' a' c => ?_⟩
        simp only [Cells.get_set] at c
        split at c
        · cases c; subst i'; exact ⟨k1, n, ha, k2⟩
        · exact e4 i' a' c
      · exact ⟨o', e1, e2, e3, e4⟩
    · obtain ⟨o', e1, _⟩ := h.objs j' l'
      simp only [Trie.get_set]
      split
      · subst j'; exact ⟨o, _, e, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨o', o', e1, e1, rfl, rfl, rfl, rfl⟩

theorem setAll_rel : ∀ {ps l ns} {s : S}, Rel Γ σ s v m → Both (Holding Γ s v m) ps ns → Both (Num.Is σ) l ns →
    Rel Γ σ (setAll s ps l) v m ∧ Shape' s (setAll s ps l)
  | [], _, _ :: _, _, _, k, _ | _ :: _, _, [], _, _, k, _ => k.elim
  | [], _ :: _, [], _, _, _, a | _ :: _, [], _ :: _, _, _, _, a => a.elim
  | [], [], [], _, h, _, _ => ⟨h, h.shape⟩
  | _ :: _, _ :: _, _ :: _, _, h, k, a => by
    have r := setP_rel h k.1 a.1
    have := setAll_rel r.1 (k.2.mono fun _ _ _ z => z.shape r.2) a.2
    exact ⟨this.1, r.2.trans this.2⟩

/-- Nothing in the state depends on the nodes. -/
structure Bare (s : S) : Prop where
  nz : s.nz = []
  vars : ∀ x a, s.vars.get x = some a → closed a = true ∧ x < s.nvars ∧ ∀ r, a.ref = some r → s.Known r
  objs : ∀ j, j < s.top → ∃ o, s.objs.get j = some o ∧ o.cells = .nil ∧ o.stamp < s.fresh

theorem keepVars_get {t : Trie V} {d} : ∀ {n x a}, (keepVars t d n).get x = some a → t.get x = some a ∧ closed a = true ∧ d x = false
  | 0, _, _, e => by simp [keepVars] at e
  | n + 1, x, a, e => by
    simp only [keepVars] at e
    split at e
    · rename_i b hb
      cases c : (closed b && !d n) <;> simp only [c, cond_true, cond_false, Trie.get_set] at e
      · exact keepVars_get e
      · split at e
        · cases e; subst x; simpa [hb] using c
        · exact keepVars_get e
    · exact keepVars_get e

theorem emptied_get {t : Trie Obj} : ∀ {n j}, (emptied t n).get j = if j < n then (t.get j).map ({ · with cells := .nil }) else none
  | 0, _ => by simp [emptied]
  | n + 1, j => by
    simp only [emptied]
    split
    · rename_i o ho
      rw [Trie.get_set, emptied_get]
      by_cases c : n = j
      · subst c; simp [ho]
      · have : j < n + 1 ↔ j < n := by omega
        simp [this, show ¬j = n from fun e => c e.symm]
    · rename_i ho
      rw [emptied_get]
      by_cases c : n = j
      · subst c; simp [ho]
      · have : j < n + 1 ↔ j < n := by omega
        simp [this]

theorem closed_is {a : V} {x} (c : closed a = true) (k : ∀ r, a.ref = some r → t.Known r) (l : ∀ r, t.Live r → s.Live r)
    (h : a.Is Γ σ s x) : a.Is Γ σ' t x := by
  cases a <;> first | exact h | exact ⟨k _ rfl, fun z => h.2 (l _ z)⟩ | cases c

theorem covered (B : Bare s) (sh : Shape' s t) (kept : ∀ x a, s.vars.get x = some a → t.vars.get x = some a)
    (h : Rel Γ σ t v m) : Rel Γ σ' s v m := by
  refine ⟨⟨sh.2.1 ▸ h.vars.1, fun x a e => ⟨(B.vars x a e).2.1, closed_is (B.vars x a e).1 (B.vars x a e).2.2
    (fun _ => sh.live) (h.vars.2 x a (kept x a e)).2⟩⟩, sh.1 ▸ h.size, h.frame, fun j l => ?_, by simp [B.nz]⟩
  obtain ⟨o, e, c, f⟩ := B.objs j l
  obtain ⟨a, b, e1, e2, _, e3, e4, e5⟩ := sh.2.2 j l
  cases e.symm.trans e1
  obtain ⟨b', e6, _, p, _⟩ := h.objs j (sh.1 ▸ l)
  cases e2.symm.trans e6
  refine ⟨o, e, f, ?_, fun i a z => by simp [c] at z⟩
  simpa only [Ctx.Placed, e3, e4, e5] using p

theorem bare_live {d r} (l : (bare s d).Live r) : s.Live r := by
  cases r with
  | glob => trivial
  | obj j st =>
    obtain ⟨k, o, e, rfl⟩ := l
    simp only [bare, emptied_get, show j < s.top from k, ite_true, Option.map_eq_some_iff] at e
    obtain ⟨o', e, rfl⟩ := e
    exact ⟨k, o', e, rfl⟩

theorem bare_ok (h : Rel Γ σ s v m) (d) : Bare (bare s d) ∧ Shape' (bare s d) s ∧ Rel Γ σ (bare s d) v m := by
  have B : Bare (bare s d) := ⟨rfl, fun x a e => by
    have k := keepVars_get e
    refine ⟨k.2.1, (h.vars.2 x a k.1).1, fun r z => ?_⟩
    have := (h.vars.2 x a k.1).2
    cases a <;> cases z <;> cases r <;> first | exact this.1 | trivial, fun j l => by
      obtain ⟨o, e, f, _⟩ := h.objs j l
      exact ⟨{ o with cells := .nil }, by simp only [bare, emptied_get, show j < s.top from l, ite_true, e, Option.map_some], rfl, f⟩⟩
  have sh : Shape' (bare s d) s := ⟨rfl, rfl, fun j l => by
    obtain ⟨o, e, _⟩ := h.objs j l
    exact ⟨{ o with cells := .nil }, o, by simp only [bare, emptied_get, show j < s.top from l, ite_true, e, Option.map_some], e, rfl, rfl, rfl, rfl⟩⟩
  exact ⟨B, sh, covered B sh (fun _ _ e => (keepVars_get e).1) h⟩

theorem varsKept_get {a b : Trie V} : ∀ {n}, varsKept a b n = true → ∀ x y, x < n → a.get x = some y → b.get x = some y
  | 0, _, _, _, l, _ => nomatch l
  | n + 1, h, x, y, l, e => by
    simp only [varsKept, Bool.and_eq_true] at h
    by_cases c : x = n
    · subst c; simpa [e] using h.1
    · exact varsKept_get h.2 x y (by omega) e

theorem objsKept_get {a b : Trie Obj} : ∀ {n}, objsKept a b n = true → ∀ j, j < n → ∃ x y, a.get j = some x ∧ b.get j = some y ∧
    x.stamp = y.stamp ∧ x.ew = y.ew ∧ x.len = y.len ∧ x.out = y.out
  | 0, _, _, l => nomatch l
  | n + 1, h, j, l => by
    simp only [objsKept, Bool.and_eq_true] at h
    by_cases c : j = n
    · subst c
      have := h.1
      split at this
      · simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at this
        exact ⟨_, _, ‹_›, ‹_›, this.1.1.1, this.1.1.2, this.1.2, this.2⟩
      · cases this
    · exact objsKept_get h.2 j (by omega)

theorem covers_ok (B : Bare s) (c : covers s t = true) : Shape' s t ∧ ∀ x a, s.vars.get x = some a → t.vars.get x = some a := by
  simp only [covers, Bool.and_eq_true, Nat.beq_eq] at c
  exact ⟨⟨c.1.1.1, c.1.1.2, objsKept_get c.2⟩, fun x a e => varsKept_get c.1.2 x a (B.vars x a e).2.1 e⟩

/-- A variable of which the state says nothing may have any value. -/
theorem Rel.free (h : Rel Γ σ s v m) {i : Nat} (e : s.vars.get i = none) (y : Val) : Rel Γ σ s (v.setIfInBounds i y) m :=
  ⟨⟨by simpa using h.vars.1, fun x a z => ⟨(h.vars.2 x a z).1, by
    have : i ≠ x := fun c => by subst c; cases e.symm.trans z
    simpa [Array.getD_eq_getD_getElem?, this] using (h.vars.2 x a z).2⟩⟩, h.size, h.frame, h.objs, h.nz⟩

theorem Holding.free {i : Nat} {p n} (h : Holding Γ s v m p n) (e : p.other i = true) (y : Val) : Holding Γ s (v.setIfInBounds i y) m p n := by
  cases p with
  | var x =>
    have : i ≠ x := fun c => by simp [Place.other, c] at e
    exact ⟨h.1, by simpa [Array.getD_eq_getD_getElem?, this] using h.2⟩
  | capped x =>
    have : i ≠ x := fun c => by simp [Place.other, c] at e
    exact ⟨h.1, by simpa [Array.getD_eq_getD_getElem?, this] using h.2⟩
  | cell => exact h

theorem nodes_is {s0 : S} {x : List W} (sh : Shape' s s0) : ∀ {ps l ns k}, Both (Holding Γ s v m) ps ns → Both (Num.Is σ) l ns →
    (∀ j a, l[j]? = some a → σ' (k + j) = den σ a.v) → Both (Num.Is σ') (nodes s0 ps k) ns
  | [], _, _ :: _, _, h, _, _ | _ :: _, _, [], _, h, _, _ => h.elim
  | [], _, [], _, _, _, _ => trivial
  | _ :: _, [], _ :: _, _, _, r, _ => r.elim
  | p :: ps, a :: l, n :: ns, k, h, r, e => by
    refine ⟨⟨by rw [r.1.1, ← e 0 a rfl]; rfl, ?_⟩, nodes_is (x := x) sh h.2 r.2 fun j b z => by
      rw [← e (j + 1) b z]; congr 1; omega⟩
    cases p with
    | var | capped => have := (den σ a.v).isLt; have := r.1.1; simp only [mostAt, top]; omega
    | cell j i =>
      obtain ⟨l', o, e1, _, k2⟩ := h.1
      obtain ⟨a', b, e2, e3, _, e4, _⟩ := sh.2.2 j l'
      cases e1.symm.trans e2
      simp only [mostAt, e3, Option.map_some, Option.getD_some, ← e4]
      exact Nat.le_sub_one_of_lt k2.1

theorem after_is : ∀ {now olds : List Num} {ns ns' : List Nat} {y : List SV} {k}, Both (Num.Is σ') now ns' → Both (Num.Is σ) olds ns →
    ns.length = ns'.length → (∀ j a, olds[j]? = some a → σ' (k + j) = den σ a.v) →
    y.map (den σ) = (changed k now).map (den σ') → Both (Num.Is σ) (after k now olds y) ns'
  | [], _, _, _ :: _, _, _, h, _, _, _, _ | _ :: _, _, _, [], _, _, h, _, _, _, _ => h.elim
  | [], _, _, [], _, _, _, _, _, _, _ => by simp only [after]; trivial
  | _ :: _, _, [], _ :: _, _, _, _, _, l, _, _ => nomatch l
  | _ :: _, [], _ :: _, _ :: _, _, _, _, r, _, _, _ => r.elim
  | a :: now, o :: olds, n :: ns, n' :: ns', y, k, h, r, l, e, c => by
    have e' : ∀ j b, olds[j]? = some b → σ' (k + 1 + j) = den σ b.v := fun j b z => by rw [← e (j + 1) b z]; congr 1; omega
    simp only [after, changed] at c ⊢
    cases q : a.v == .n k <;> simp only [q, cond_true, cond_false] at c ⊢
    · cases y with
      | nil => cases c
      | cons z y =>
        simp only [List.map_cons, List.cons.injEq] at c
        exact ⟨⟨h.1.1.trans (congrArg _ c.1.symm), h.1.2⟩, after_is h.2 r.2 (by simpa using l) e' c.2⟩
    · refine ⟨?_, after_is h.2 r.2 (by simpa using l) e' c⟩
      have : n' = n := by rw [h.1.1, r.1.1, eq_of_beq q, ← e 0 o rfl]; rfl
      exact this ▸ r.1

end NistP.Edge.Sym
