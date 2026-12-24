import NistP.Edge.Sym.TurnSound
import NistP.Edge.Sym.WpSound
/-!
# The executor is sound: expressions and calls
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

def Never : Jump → Array Val → Mem → Prop := fun _ _ _ => False

section
variable (E : Env) (P : Program) (X : Outside) (F : Calls)

/-- If the step is accepted, `K` holds of the states that its first state describes. -/
def Sim {α : Type} (x : SM α) (K : Ctx → (Nat → W) → α → S → Array Val → Mem → Prop) : Prop :=
  ∀ s a t, x s = some (a, t) → Le F s t ∧ ∀ Γ σ v m, Γ.Ok E P → Fine F σ t → Rel Γ σ s v m → K Γ σ a t v m

def Value (Γ : Ctx) (σ : Nat → W) (a : V) (t : S) : Val → Array Val → Mem → Prop := fun y v m => Rel Γ σ t v m ∧ a.Is Γ σ t y

def OnEnd (Γ : Ctx) (σ : Nat → W) (a : Out) (t : S) : Val → Array Val → Mem → Prop :=
  fun _ v m => Rel Γ σ t v m ∧ ∃ l, a = .next l ∧ den σ l ≠ 0
def OnJump (Γ : Ctx) (σ : Nat → W) (a : Out) (t : S) : Jump → Array Val → Mem → Prop
  | .brk, v, m => Rel Γ σ t v m ∧ ∃ l, a = .next l ∧ den σ l = 0
  | .ret y, v, m => Rel Γ σ t v m ∧ ∃ r, a = .ret r ∧ r.Is Γ σ t y
  | .cont, _, _ => False

def SimE (x : SM V) (c : Code) : Prop := Sim E P F x fun Γ σ a t v m => Wp P X c v m (Value Γ σ a t) Never
def SimS (x : SM Out) (c : Code) : Prop := Sim E P F x fun Γ σ a t v m => Wp P X c v m (OnEnd Γ σ a t) (OnJump Γ σ a t)

def Turned (b next : Code) (Q : Array Val → Mem → Prop) (v : Array Val) (m : Mem) : Prop :=
  Wp P X b v m (fun _ v m => Wp P X next v m (fun _ => Q) Never) Never

structure Ind (n : Nat) : Prop where
  expr : ∀ c, SimE E P X F (expr E n c) c
  exprs : ∀ c, Sim E P F (exprs E n c) fun Γ σ a t v m => Wps P X c v m (fun xs v m => Rel Γ σ t v m ∧ Args Γ σ t a xs) Never
  call : ∀ f args s r t, call E n f args s = some (r, t) → Le F s t ∧ ∀ (Γ : Ctx) σ v m xs, Γ.Ok E P → Fine F σ t → Rel Γ σ s v m →
    Args Γ σ s args xs → Call P X f xs m fun x m' => Value Γ σ r t x v m'
  stmt : ∀ c, SimS E P X F (stmt E n c) c
  both : ∀ a b, SimS E P X F (both E n a b) (.seq a b)
  rest : ∀ l b, Sim E P F (rest E n l b) fun Γ σ a t v m =>
    if den σ l ≠ 0 then Wp P X b v m (OnEnd Γ σ a t) (OnJump Γ σ a t) else OnJump Γ σ a t .brk v m
  loop : ∀ a b, SimS E P X F (loop E n a b) (.loop a b)
  turn : ∀ b next i k, Sim E P F (turn E n b next i k) fun Γ σ _ t =>
    Turned P X b next fun v m => Rel Γ σ t v m ∧ v.getD i .unset = .int (σ k + 1).toNat
  once : ∀ c b next i k lim s u t, once E n c b next i k lim s = some (u, t) → pureCode c = true → Le F s t ∧
    ∃ lm : Option Nat, ∀ Γ σ v m, Γ.Ok E P → Fine F σ t → Rel Γ σ s v m → ∃ due L,
      (∀ x, lm = some x → x ≠ i ∧ v.getD x .unset = .int L) ∧ due = (lm.isNone || decide ((σ k).toNat < L)) ∧
      Wp P X c v m (fun y v' m' => v' = v ∧ m' = m ∧ y.truth = some due) Never ∧
      if due then Turned P X b next (fun v m => Rel Γ σ t v m ∧ v.getD i .unset = .int (σ k + 1).toNat ∧
        ∀ x, lm = some x → v.getD x .unset = .int L) v m else Rel Γ σ t v m
  outline : ∀ c b next i, SimS E P X F (outline E n c b next i) (.loop (.seq (.ite c .unset .brk) b) next)
end

variable {E : Env} {P : Program} {X : Outside} {F : Calls} {n : Nat}

theorem faulty_some {x : S → BM (V × SV)} {s t a} (e : faulty x s = some (a, t)) {Q : (Nat → W) → V × SV → Prop}
    (h : ∀ σ, Good F σ (x s) (Q σ)) : Le F s t ∧ (∃ b f, t = { s with b, fault := f }) ∧
      ∀ σ, Fine F σ t → ∃ z, Q σ (a, z) ∧ den σ z = 0 := by
  replace e := bind_some e; obtain ⟨r, s1, e1, e⟩ := e
  replace e := bind_some e; obtain ⟨_, s2, e2, e⟩ := e
  replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
  obtain ⟨b, e3, rfl⟩ := lift_some e1
  obtain ⟨b', f, rfl, l, z⟩ := addFault_some (F := F) e2
  exact ⟨(Le.withB (h (fun _ => 0) _ _ _ e3).1).trans l, ⟨b', f, rfl⟩,
    fun σ c => ⟨r.2, (h σ _ _ _ e3).2 (l.fine σ c).1, z σ c⟩⟩

theorem lift_sim {α : Type} {x : S → BM α} {s t a} (e : lift x s = some (a, t)) {Q : (Nat → W) → α → Prop}
    (h : ∀ σ, Good F σ (x s) (Q σ)) : Le F s t ∧ (∀ Γ σ v m, Rel Γ σ s v m → Rel Γ σ t v m) ∧ ∀ σ, Fine F σ t → Q σ a := by
  obtain ⟨b, e3, rfl⟩ := lift_some e
  exact ⟨Le.withB (h (fun _ => 0) _ _ _ e3).1, fun _ _ _ _ r => r.withB b s.fault, fun σ c => (h σ _ _ _ e3).2 c.1⟩

theorem commit_sim {x : S → BM Write} {s t u} (e : commit E x s = some (u, t)) {Q : (Nat → W) → Write → Prop}
    (h : ∀ σ, Good F σ (x s) (Q σ)) (o : ∀ b w b', x s b = some (w, b') → ∃ st, objOf E s (.obj w.1 st) = some w.2.1) :
    Le F s t ∧ ∃ w, (∀ Γ σ v m, Rel Γ σ (s.after E w) v m → Rel Γ σ t v m) ∧ ∀ σ, Fine F σ t → Q σ w := by
  obtain ⟨w, b, e1, rfl⟩ := commit_some e
  obtain ⟨st, ho⟩ := o _ _ _ e1
  exact ⟨(Le.withB (h (fun _ => 0) _ _ _ e1).1).trans (after_le (s := { s with b }) ho), w,
    fun _ _ _ _ r => r.withB b s.fault, fun σ c => (h σ _ _ _ e1).2 c.1⟩

theorem commit_le {x : S → BM Write} {s t u} (e : commit E x s = some (u, t)) (h : ∀ b w b', x s b = some (w, b') → b.le b')
    (o : ∀ b w b', x s b = some (w, b') → ∃ st, objOf E s (.obj w.1 st) = some w.2.1) : Le F s t :=
  (commit_sim (Q := fun _ _ => True) e (fun _ b w b' e => ⟨h b w b' e, fun _ => trivial⟩) o).1


theorem branch_sim {α : Type} {c : SV} {a b : SM α} {join : α → α → BM α} {Ka Kb K : Ctx → (Nat → W) → α → S → Array Val → Mem → Prop}
    {Q : (Nat → W) → α → α → α → Prop} (ha : Sim E P F a Ka) (hb : Sim E P F b Kb) (hj : ∀ σ x z, Good F σ (join x z) (Q σ x z))
    (k : ∀ Γ σ x z r u t v m, Q σ x z r → (∀ v m, Rel Γ σ u v m → Rel Γ σ t v m ∧ ∀ (a : V) y, a.Is Γ σ u y → a.Is Γ σ t y) →
      (if den σ c ≠ 0 then Ka Γ σ x u v m else Kb Γ σ z u v m) → K Γ σ r t v m) : Sim E P F (branch c a b join) K := by
  intro s r t e
  obtain ⟨x, y, z, u, b1, e1, e2, e3, l1, l, h⟩ := branch_some (F := F) e (fun x y e => (ha _ _ _ e).1) (fun s x y e => (hb _ _ _ e).1)
    fun x z b r b' e => (hj (fun _ => 0) x z _ _ _ e).1
  refine ⟨l, fun Γ σ v m G f R => ?_⟩
  obtain ⟨f', h⟩ := h σ f R.nz
  refine k Γ σ x z r _ t v m ((hj σ x z _ _ _ e3).2 (f.1.mono l1)) (h Γ) ?_
  by_cases d : den σ c ≠ 0
  · simp only [d, ne_eq, not_false_eq_true, ite_true] at f' ⊢
    exact (ha _ _ _ e1).2 Γ σ v m G f' (R.yes d)
  · simp only [d, ite_false] at f' ⊢
    exact (hb _ _ _ e2).2 Γ σ v m G f' (R.no (ha _ _ _ e1).1.fresh)

theorem Value.mono {Γ σ a u t c v m} (h : Wp P X c v m (Value Γ σ a u) Never) {r : V}
    (k : ∀ v m, Rel Γ σ u v m → Rel Γ σ t v m ∧ ∀ (a : V) y, a.Is Γ σ u y → a.Is Γ σ t y)
    (q : ∀ y, a.Is Γ σ t y → r.Is Γ σ t y) : Wp P X c v m (Value Γ σ r t) Never :=
  h.mono (fun y v m h => ⟨(k v m h.1).1, q y ((k v m h.1).2 _ _ h.2)⟩) fun _ _ _ h => h

theorem branchE {c : SV} {x y : SM V} {a b : Code} (ha : SimE E P X F x a) (hb : SimE E P X F y b) :
    Sim E P F (branch c x y (mergeE c)) fun Γ σ r t v m => Wp P X (if den σ c ≠ 0 then a else b) v m (Value Γ σ r t) Never :=
  branch_sim ha hb (fun _ => mergeE_good c) fun Γ σ x z r u t v m q k h => by
    by_cases d : den σ c ≠ 0 <;> simp only [d, ne_eq, not_false_eq_true, ite_true, ite_false] at h q ⊢ <;>
      exact Value.mono h k (q Γ t)

/-- The first of several operands. -/
theorem SimE.first {x : SM V} {c : Code} (h : SimE E P X F x c) {s a t} (e : x s = some (a, t)) {Γ σ v m u}
    (G : Γ.Ok E P) (l : Le F t u) (f : Fine F σ u) (R : Rel Γ σ s v m) {Q : Val → Array Val → Mem → Prop}
    (k : ∀ y v m, Rel Γ σ t v m → a.Is Γ σ t y → Q y v m) : Wp P X c v m Q Never :=
  ((h _ _ _ e).2 Γ σ v m G (l.fine σ f) R).mono (fun y v m h => k y v m h.1 h.2) fun _ _ _ h => h

/-- A continuation that wants a value of some kind from an operand, which is known only after the next ones. -/
theorem Wp.swap {c v m} {A : Prop} {Q : Val → Array Val → Mem → Prop} (h : Wp P X c v m (fun y v m => A ∧ Q y v m) Never) :
    A ∧ Wp P X c v m Q Never := by
  obtain ⟨r, v', m', e, k⟩ := h
  cases r
  · exact k.elim
  · exact ⟨k.1, _, v', m', e, k.2⟩

theorem Wp.pull {α : Type} {c v m} {A : α → Prop} {Q : α → Val → Array Val → Mem → Prop}
    (h : Wp P X c v m (fun y v m => ∃ a, A a ∧ Q a y v m) Never) : ∃ a, A a ∧ Wp P X c v m (Q a) Never := by
  obtain ⟨r, v', m', e, k⟩ := h
  cases r
  · exact k.elim
  · obtain ⟨a, k⟩ := k; exact ⟨a, k.1, _, v', m', e, k.2⟩

theorem asNat {y v m} {k : Nat → Array Val → Mem → Prop} (h : ∃ a, y = .int a ∧ k a v m) : Nat' k y v m := by
  obtain ⟨a, rfl, h⟩ := h; exact h
theorem asPtr {y v m} {k : Ptr → Array Val → Mem → Prop} (h : ∃ a, y = .ptr a ∧ k a v m) : Ptr' k y v m := by
  obtain ⟨a, rfl, h⟩ := h; exact h

theorem pullP {α : Type} {c v m y} {A : α → Prop} {k : α → Ptr → Val → Array Val → Mem → Prop}
    (h : Wp P X c v m (fun z v m => ∃ a, A a ∧ ∃ q, y = .ptr q ∧ k a q z v m) Never) :
    ∃ a, A a ∧ Ptr' (fun q v m => Wp P X c v m (k a q) Never) y v m :=
  let ⟨a, h1, h2⟩ := Wp.pull h; ⟨a, h1, asPtr (Wp.pull h2)⟩
theorem pullN {α : Type} {c v m y} {A : α → Prop} {k : α → Nat → Val → Array Val → Mem → Prop}
    (h : Wp P X c v m (fun z v m => ∃ a, A a ∧ ∃ q, y = .int q ∧ k a q z v m) Never) :
    ∃ a, A a ∧ Nat' (fun q v m => Wp P X c v m (k a q) Never) y v m :=
  let ⟨a, h1, h2⟩ := Wp.pull h; ⟨a, h1, asNat (Wp.pull h2)⟩
theorem pull3 {α β : Type} {c v m y} {A : α → Prop} {B : β → Prop} {k : α → β → Ptr → Val → Array Val → Mem → Prop}
    (h : Wp P X c v m (fun z v m => ∃ a, A a ∧ ∃ b, B b ∧ ∃ q, y = .ptr q ∧ k a b q z v m) Never) :
    ∃ a, A a ∧ ∃ b, B b ∧ Ptr' (fun q v m => Wp P X c v m (k a b q) Never) y v m :=
  let ⟨a, h1, h2⟩ := Wp.pull h; ⟨a, h1, pullP h2⟩

theorem den_one (σ : Nat → W) : den σ (cst 1) ≠ 0 := by simp [den, cst]
theorem den_zero (σ : Nat → W) : den σ (cst 0) = 0 := rfl

theorem assume_some {v nz s t u} (e : assume v nz s = some (u, t)) : Le F s t ∧ ∀ σ, Fine F σ t → decide (den σ v ≠ 0) = nz ∧ ∀ Γ x m, Rel Γ σ s x m → Rel Γ σ t x m := by
  replace e := bind_some e; obtain ⟨a, s1, e1, e⟩ := e
  replace e := bind_some e; obtain ⟨_, s2, e2, e⟩ := e
  cases e
  have g : ∀ σ, Good F σ (bif nz then op .eqz v (cst 0) else pure v) fun r => den σ r = 0 → decide (den σ v ≠ 0) = nz := fun σ => by
    cases nz
    · exact .pure' fun h => by simp [h]
    · exact (op_good _ _ _ _).mono fun r h z => by
        rw [h] at z
        by_cases c : den σ v = 0 <;> simp_all [Isa.Op.eval, W.ofBool]
  replace e1 := lift_some e1
  obtain ⟨b1, e1, rfl⟩ := e1
  obtain ⟨b2, f2, rfl, l2, k2⟩ := addFault_some (F := F) e2
  have l1 := Le.withB (F := F) (g (fun _ => 0) _ _ _ e1).1
  refine ⟨⟨(l1.trans l2).b, (l1.trans l2).fine, Nat.le_refl _, fun r _ k => by cases r <;> exact k⟩, fun σ f => ⟨(g σ _ _ _ e1).2 (l2.fine σ f).1 (k2 σ f), fun Γ x m h => ?_⟩⟩
  exact ⟨⟨h.vars.1, fun x a e => ⟨(h.vars.2 x a e).1, (h.vars.2 x a e).2.move (Nat.le_refl _) fun r _ k => by cases r <;> exact k⟩⟩, h.size, h.frame, h.objs, h.nz⟩

theorem condAt_some {v s y t} (e : condAt E v s = some (y, t)) : s = t ∧ (∀ c, y = .inl c → ∀ {Γ σ z}, v.Is Γ σ s z → z.truth = some c) ∧ ∀ a, y = .inr a → cond v = some (.inr a) := by
  replace e := Option.map_eq_some_iff.1 e
  obtain ⟨_, e, k⟩ := e
  cases k
  refine ⟨rfl, ?_⟩
  split at e
  · obtain ⟨_, o, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨fun _ h _ _ _ k => by cases h; obtain ⟨_, rfl, _⟩ := k.2 (objOf_live o); rfl, nofun⟩
  · cases e; exact ⟨fun _ h _ _ _ k => by cases h; cases (k : _ = _); rfl, nofun⟩
  · exact ⟨fun _ h _ _ _ k => cond_inl (h ▸ e) k, fun _ h => h ▸ e⟩

theorem ite_key {x : SM V} {c a b : Code} (h : SimE E P X F x c) {s y u t} (e : x s = some (y, u)) {K : (Nat → W) → Bool}
    {Q : Ctx → (Nat → W) → Val → Array Val → Mem → Prop} {J : Ctx → (Nat → W) → Jump → Array Val → Mem → Prop}
    (l : Le F u t ∧ ∀ Γ σ v m, Γ.Ok E P → Fine F σ t → Rel Γ σ u v m → Wp P X (if K σ then a else b) v m (Q Γ σ) (J Γ σ))
    (k : ∀ Γ σ z, y.Is Γ σ u z → z.truth = some (K σ)) :
    Le F s t ∧ ∀ Γ σ v m, Γ.Ok E P → Fine F σ t → Rel Γ σ s v m → Wp P X (.ite c a b) v m (Q Γ σ) (J Γ σ) :=
  ⟨(h _ _ _ e).1.trans l.1, fun Γ σ v m G f R => Wp.ite (Wp.never (h.first e G l.1 f R fun z _ _ R h => by
    rw [k Γ σ z h, Opt_some]
    have := l.2 Γ σ _ _ G f R
    split <;> simp_all only [ite_true, ite_false, Bool.false_eq_true]))⟩

theorem glob_far {Γ σ s v m g a} {Q : Val → Array Val → Mem → Prop} (G : Γ.Ok E P) (R : Rel Γ σ s v m) (e : E.tabs.lookup g = some a)
    (k : ∀ p, Γ.Far a p → Q (.ptr p) v m) : Wp P X (.glob g) v m Q Never := by
  obtain ⟨h1, h2⟩ := G.tabs g a e
  have h3 := (R.frame g h1).1
  have hg : g < m.size := by have := R.size.2; omega
  refine Wp.glob ?_
  simp only [shape, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h3
  rw [Array.getElem?_eq_getElem hg]
  refine k _ ?_
  simp [Ctx.Far, h2, h1, Mem.extent, h3.1]

theorem far_wp {Γ σ s v m c i a} {Q : Val → Array Val → Mem → Prop} (G : Γ.Ok E P) (R : Rel Γ σ s v m) (e : farOf E s c i = some a)
    (k : ∀ p, Γ.Far a p → Q (.ptr p) v m) : Wp P X c v m Q Never := by
  cases c <;> simp only [farOf] at e <;> try cases e
  case get x =>
    cases hx : s.vars.get x with
    | none => simp [hx] at e
    | some w =>
      rw [hx] at e
      cases w <;> simp only [reduceCtorEq, Option.some.injEq] at e
      subst e
      obtain ⟨h1, p, h2, h3⟩ := R.vars.2 x _ hx
      have hx' : x < v.size := R.vars.1 ▸ h1
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hx', Option.getD_some] at h2
      refine Wp.get ?_
      rw [Array.getElem?_eq_getElem hx', h2]
      exact k p h3.1
  case glob g => cases i <;> simp only at e <;> first | cases e | exact glob_far G R e k

theorem expr_step (O : E.Ok P X F) (I : Ind E P X F n) (c : Code) : SimE E P X F (expr E (n + 1) c) c := by
  intro s r t e
  cases c <;> try simp only [expr] at e
  case unset => replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e; exact ⟨.refl _, fun _ _ _ _ _ _ R => Wp.unset ⟨R, rfl⟩⟩
  case num => replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e; exact ⟨.refl _, fun _ _ _ _ _ _ R => Wp.num ⟨R, rfl⟩⟩
  case fn => replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e; exact ⟨.refl _, fun _ _ _ _ _ _ R => Wp.fn ⟨R, rfl⟩⟩
  case glob g =>
    replace e := bind_some e; obtain ⟨o, s1, e1, e2⟩ := e
    replace e1 := some?_some e1; obtain ⟨e1, rfl⟩ := e1
    replace e2 := pure_some e2; obtain ⟨rfl, rfl⟩ := e2
    refine ⟨.refl _, fun Γ σ v m G _ R => Wp.glob ?_⟩
    obtain ⟨k, h1, h2⟩ := glob_is O G R e1
    rw [h1]; exact ⟨R, h2⟩
  case get x =>
    replace e := bind_some e; obtain ⟨o, s1, e1, e⟩ := e
    replace e1 := peek_some e1; obtain ⟨rfl, rfl⟩ := e1
    replace e := bind_some e; obtain ⟨a, s2, e2, e⟩ := e
    replace e2 := some?_some e2; obtain ⟨e2, rfl⟩ := e2
    replace e := bind_some e; obtain ⟨_, s3, e3, e4⟩ := e
    replace e3 := need_some e3; obtain ⟨e3, rfl⟩ := e3
    replace e4 := pure_some e4; obtain ⟨rfl, rfl⟩ := e4
    refine ⟨.refl _, fun Γ σ v m G _ R => Wp.get ?_⟩
    obtain ⟨a0, e0, e2⟩ := Option.bind_eq_some_iff.1 e2
    obtain ⟨h1, h2⟩ := R.vars.2 x _ e0
    replace h2 := near_is G R e2 h2
    have hx : x < v.size := R.vars.1 ▸ h1
    have := alive_set e3 h2
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hx, Option.getD_some] at this h2
    rw [Array.getElem?_eq_getElem hx, Option.filter_some, if_pos (by simpa using this)]
    exact ⟨R, h2⟩
  case set x a =>
    replace e := bind_some e; obtain ⟨y, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s2, e2, e3⟩ := e
    replace e3 := pure_some e3; obtain ⟨rfl, rfl⟩ := e3
    have l := (setVar_le (F := F) e2).1
    exact ⟨(I.expr a _ _ _ e1).1.trans l, fun Γ σ v m G f R => Wp.set ((I.expr a).first e1 G l f R fun _ _ _ R h =>
      ⟨(setVar_rel e2 R h).1, (setVar_rel e2 R h).2, h.mono l⟩)⟩
  case bin o u a b =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨y, s2, e2, e3⟩ := e
    have l2 := (I.expr b _ _ _ e2).1
    refine ⟨(I.expr a _ _ _ e1).1.trans (l2.trans (lift_sim e3 fun _ => bin_good (Γ := { m0 := #[], objs := [], blk := id, off := id }) (s := s) _ _ _ _ _).1), fun Γ σ v m G f R => ?_⟩
    obtain ⟨l3, r3, q⟩ := lift_sim e3 fun _ => bin_good (F := F) (Γ := Γ) (s := s2) _ _ _ _ _
    refine Wp.bin ((I.expr a).first e1 G (l2.trans l3) f R fun y1 _ _ R h1 => asNat (Wp.pull ?_))
    refine (I.expr b).first e2 G l3 f R fun y2 _ _ R h2 => ?_
    obtain ⟨a', b', k, rfl, rfl, q1, q2⟩ := q σ f R.nz _ _ (h1.mono l2) h2
    exact ⟨a', rfl, by simp only [Nat'_int, q1]; exact ⟨r3 _ _ _ _ R, q2.mono l3⟩⟩
  case cast u u' a =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e3⟩ := e
    refine ⟨(I.expr a _ _ _ e1).1.trans (lift_sim e3 fun _ => cast_good (Γ := { m0 := #[], objs := [], blk := id, off := id }) (s := s) _ _ _).1, fun Γ σ v m G f R => ?_⟩
    obtain ⟨l3, r3, q⟩ := lift_sim e3 fun _ => cast_good (F := F) (Γ := Γ) (s := s1) _ _ _
    refine Wp.cast ((I.expr a).first e1 G l3 f R fun y1 _ _ R h1 => ?_)
    obtain ⟨a', rfl, q1⟩ := q σ f _ h1
    exact ⟨r3 _ _ _ _ R, q1.mono l3⟩
  case step z u a b =>
    replace e := bind_some e; obtain ⟨_, s0, e0, e⟩ := e
    replace e0 := peek_some e0; obtain ⟨h0, hs⟩ := e0
    subst hs
    rw [h0] at e
    cases hw : farOf E s0 a b with
    | some w =>
      simp only [hw] at e
      replace e := bind_some e; obtain ⟨y, s2, e2, e⟩ := e
      replace e := bind_some e; obtain ⟨_, s3, e3, e⟩ := e
      replace e3 := peek_some e3; obtain ⟨rfl, rfl⟩ := e3
      replace e := some?_some e; obtain ⟨e, rfl⟩ := e
      refine ⟨(I.expr b _ _ _ e2).1, fun Γ σ v m G f R => Wp.step ?_⟩
      refine far_wp G R hw fun p hp => (I.expr b).first e2 G (.refl _) f R fun y2 _ _ R h2 => ?_
      obtain ⟨k, rfl, q1, q2, q3⟩ := farStep_is G R e hp h2
      exact ⟨q1, q2, R, q3⟩
    | none =>
    simp only [hw] at e
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨y, s2, e2, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s3, e4, e3⟩ := e
    replace e4 := need_some e4; obtain ⟨e4, rfl⟩ := e4
    have l2 := (I.expr b _ _ _ e2).1
    refine ⟨(I.expr a _ _ _ e1).1.trans (l2.trans (faulty_some e3 fun _ => step_good (Γ := { m0 := #[], objs := [], blk := id, off := id }) (s := s0) _ _ _ _).1), fun Γ σ v m G f R => ?_⟩
    obtain ⟨l3, ⟨b', f', rfl⟩, q⟩ := faulty_some e3 fun _ => step_good (F := F) (Γ := Γ) (s := s3) _ _ _ _
    refine Wp.step ((I.expr a).first e1 G (l2.trans l3) f R fun y1 _ _ R h1 => asPtr (Wp.pull ?_))
    refine (I.expr b).first e2 G l3 f R fun y2 _ _ R h2 => ?_
    obtain ⟨z, q, z0⟩ := q σ f
    obtain ⟨a', b', rfl, rfl, q1, q2, q3⟩ := q z0 (alive_live e4) _ _ (h1.mono l2) h2
    exact ⟨a', rfl, q1, q2, R.withB _ _, q3.mono l3⟩
  case narrow a b =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨y, s2, e2, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s3, e4, e3⟩ := e
    replace e4 := need_some e4; obtain ⟨e4, rfl⟩ := e4
    replace e3 := some?_some e3; obtain ⟨e3, rfl⟩ := e3
    have l2 := (I.expr b _ _ _ e2).1
    refine ⟨(I.expr a _ _ _ e1).1.trans l2, fun Γ σ v m G f R => ?_⟩
    refine Wp.narrow ((I.expr a).first e1 G l2 f R fun y1 _ _ R h1 => asPtr (Wp.pull ?_))
    refine (I.expr b).first e2 G (.refl _) f R fun y2 _ _ R h2 => ?_
    obtain ⟨a', b', rfl, rfl, q1, q2, q3⟩ := narrow_is e3 (alive_live e4) (h1.mono l2) h2
    exact ⟨a', rfl, q1, q2, R, q3⟩
  case span a =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s3, e4, e3⟩ := e
    replace e4 := need_some e4; obtain ⟨e4, rfl⟩ := e4
    replace e3 := some?_some e3; obtain ⟨e3, rfl⟩ := e3
    refine ⟨(I.expr a _ _ _ e1).1, fun Γ σ v m G f R => Wp.span ((I.expr a).first e1 G (.refl _) f R fun y1 _ _ R h1 => ?_)⟩
    obtain ⟨a', rfl, q3⟩ := span_is e3 (alive_live e4) h1
    exact ⟨R, q3⟩
  case load k a =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    cases ew : rawLoad E k x <;> rw [ew] at e
    case some w =>
      obtain ⟨rfl, rfl⟩ := pure_some e
      refine ⟨(I.expr a _ _ _ e1).1, fun Γ σ v m G f R => Wp.load ((I.expr a).first e1 G (.refl _) f R fun _ _ _ R h => ?_)⟩
      obtain ⟨p, y, rfl, q1, q2, q3⟩ := rawLoad_is O G R ew h
      exact ⟨q1, by rw [q2]; exact ⟨R, q3⟩⟩
    replace e := bind_some e; obtain ⟨_, s2, e2, e⟩ := e
    replace e2 := peek_some e2; obtain ⟨rfl, rfl⟩ := e2
    cases ep : partLoad E s2 k x <;> rw [ep] at e
    case some w =>
      have l3 := (lift_sim (F := F) e fun σ => partLoad_le ep).1
      refine ⟨(I.expr a _ _ _ e1).1.trans l3, fun Γ σ v m G f R => ?_⟩
      obtain ⟨_, r3, q⟩ := lift_sim e fun _ => partLoad_good (Γ := Γ) O G ep
      refine Wp.load ((I.expr a).first e1 G l3 f R fun _ _ _ R h => ?_)
      obtain ⟨p, y, rfl, q1, q2, q3⟩ := q σ f _ _ _ R h
      exact ⟨q1, by rw [q2]; exact ⟨r3 _ _ _ _ R, q3.mono l3⟩⟩
    replace e := bind_some e; obtain ⟨y, s2, e2, e3⟩ := e
    have l3 : Le F s2 t := by obtain ⟨b, e, rfl⟩ := lift_some e3; exact Le.withB (load_le e)
    refine ⟨(I.expr a _ _ _ e1).1.trans ((faulty_some e2 fun _ => settle_good (Γ := { m0 := #[], objs := [], blk := id, off := id }) _ _).1.trans l3), fun Γ σ v m G f R => ?_⟩
    obtain ⟨l2, ⟨b', f', rfl⟩, q2⟩ := faulty_some e2 fun _ => settle_good (F := F) (Γ := Γ) _ _
    obtain ⟨_, r3, q⟩ := lift_sim e3 fun _ => load_good O G _ _
    refine Wp.load ((I.expr a).first e1 G (l2.trans l3) f R fun y1 _ _ R h1 => ?_)
    obtain ⟨z, q2, z0⟩ := q2 σ (l3.fine σ f)
    obtain ⟨p, w, rfl, q1, q3, q4⟩ := q σ f _ _ _ (R.withB _ _) ((q2 z0 _ h1).mono l2)
    exact ⟨q1, by rw [q3]; exact ⟨r3 _ _ _ _ (R.withB _ _), q4.mono l3⟩⟩
  case store k a b =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨y, s2, e2, e⟩ := e
    replace e := bind_some e; obtain ⟨x', s3, e3, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s4, e4, e5⟩ := e
    replace e5 := pure_some e5; obtain ⟨rfl, rfl⟩ := e5
    have l2 := (I.expr b _ _ _ e2).1
    have l4 : Le F s3 t := commit_le e4 (fun _ _ _ => store_le) fun _ _ _ => store_obj
    refine ⟨(I.expr a _ _ _ e1).1.trans (l2.trans ((faulty_some e3 fun _ => settle_good (Γ := { m0 := #[], objs := [], blk := id, off := id }) _ _).1.trans l4)), fun Γ σ v m G f R => ?_⟩
    obtain ⟨l3, ⟨b', f', rfl⟩, q3⟩ := faulty_some e3 fun _ => settle_good (F := F) (Γ := Γ) _ _
    obtain ⟨_, w, r4, q⟩ := commit_sim e4 (fun _ => store_good O G _ _ _) fun _ _ _ => store_obj
    refine Wp.store ((I.expr a).first e1 G (l2.trans (l3.trans l4)) f R fun y1 _ _ R h1 => asPtr (Wp.pull ?_))
    refine (I.expr b).first e2 G (l3.trans l4) f R fun y2 _ _ R h2 => ?_
    obtain ⟨z, q3, z0⟩ := q3 σ (l4.fine σ f)
    obtain ⟨p, l, rfl, q1, q2, q4, q5⟩ := q σ f _ _ ((q3 z0 _ (h1.mono l2)).mono l3) (h2.mono l3) _ _ (R.withB _ _)
    exact ⟨p, rfl, by rw [q1]; exact ⟨q2, q4, r4 _ _ _ _ q5, h2.mono (l3.trans l4)⟩⟩
  case probe k a =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    split at e
    case h_3 => exact (fail_some e).elim
    case h_2 =>
      replace e := bind_some e; obtain ⟨_, s2, e2, e⟩ := e
      replace e2 := peek_some e2; obtain ⟨rfl, rfl⟩ := e2
      replace e := bind_some e; obtain ⟨o, s2, e3, e⟩ := e
      replace e3 := some?_some e3; obtain ⟨e3, rfl⟩ := e3
      replace e := bind_some e; obtain ⟨mm, s2, e6, e⟩ := e
      replace e6 := some?_some e6; obtain ⟨e6, rfl⟩ := e6
      replace e := bind_some e; obtain ⟨_, s2, e4, e5⟩ := e
      replace e4 := check_some e4; obtain ⟨e4, rfl⟩ := e4
      replace e5 := pure_some e5; obtain ⟨rfl, rfl⟩ := e5
      obtain rfl : k = 1 := by simpa using e4
      refine ⟨(I.expr a _ _ _ e1).1, fun Γ σ v m G f R => Wp.probe ((I.expr a).first e1 G (.refl _) f R fun y1 _ _ R h => ?_)⟩
      obtain ⟨-, -, -, -, c3, -, c4⟩ := rows_some e6
      obtain ⟨q, i, rfl, ⟨rfl, hi⟩, A⟩ := h.2 (objOf_live e3)
      obtain ⟨pl, -⟩ := objOf_rel O G R e3
      obtain ⟨d1, d2, d3⟩ := c4 _ (Nat.lt_of_le_of_lt hi c3)
      exact ⟨A.ok pl R.frame d1 (by have := pl.1; omega) d3 (.inl rfl), R, rfl⟩
    replace e := bind_some e; obtain ⟨_, s2, e2, e⟩ := e
    replace e2 := peek_some e2; obtain ⟨rfl, rfl⟩ := e2
    replace e := bind_some e; obtain ⟨o, s2, e3, e⟩ := e
    replace e3 := some?_some e3; obtain ⟨e3, rfl⟩ := e3
    replace e := bind_some e; obtain ⟨_, s2, e4, e5⟩ := e
    replace e4 := check_some e4; obtain ⟨e4, rfl⟩ := e4
    replace e5 := pure_some e5; obtain ⟨rfl, rfl⟩ := e5
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at e4
    obtain ⟨⟨⟨h4, h1⟩, h2⟩, h3⟩ := e4
    refine ⟨(I.expr a _ _ _ e1).1, fun Γ σ v m G f R => Wp.probe ((I.expr a).first e1 G (.refl _) f R fun y1 _ _ R h => ?_)⟩
    obtain ⟨q, rfl, k⟩ := probe_sound O G R e3 h1 h2 h3 h4 h
    exact ⟨k, R, rfl⟩
  case copy ov a b c =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨y, s2, e2, e⟩ := e
    replace e := bind_some e; obtain ⟨k, s0, e0, e⟩ := e
    replace e := bind_some e; obtain ⟨x', s3, e3, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s4, e4, e5⟩ := e
    replace e5 := pure_some e5; obtain ⟨rfl, rfl⟩ := e5
    have l2 := (I.expr b _ _ _ e2).1
    have l0 := (I.expr c _ _ _ e0).1
    have l4 : Le F s3 t := commit_le e4 (fun _ _ _ => copy_le) fun _ _ _ => copy_obj
    refine ⟨(I.expr a _ _ _ e1).1.trans (l2.trans (l0.trans ((faulty_some e3 fun _ => settle_good (Γ := { m0 := #[], objs := [], blk := id, off := id }) _ _).1.trans l4))),
      fun Γ σ v m G f R => ?_⟩
    obtain ⟨l3, ⟨b', f', rfl⟩, q3⟩ := faulty_some e3 fun _ => settle_good (F := F) (Γ := Γ) _ _
    obtain ⟨_, w, r4, q⟩ := commit_sim e4 (fun _ => copy_good O G _ _ _ _) fun _ _ _ => copy_obj
    refine Wp.copy ((I.expr a).first e1 G (l2.trans (l0.trans (l3.trans l4))) f R fun y1 _ _ R h1 => asPtr (Wp.pull ?_))
    refine (I.expr b).first e2 G (l0.trans (l3.trans l4)) f R fun y2 _ _ R h2 => pullP ?_
    refine (I.expr c).first e0 G (l3.trans l4) f R fun y3 _ _ R h3 => ?_
    obtain ⟨z, q3, z0⟩ := q3 σ (l4.fine σ f)
    obtain ⟨p, p', k, rfl, rfl, rfl, q1, q2, q4, q5, q6⟩ := q σ f _ _ _ (h1.mono (l2.trans (l0.trans l3)))
      ((q3 z0 _ (h2.mono l0)).mono l3) (h3.mono l3) _ _ (R.withB _ _)
    exact ⟨p, rfl, p', rfl, q1, q2, q4, q5, r4 _ _ _ _ q6, h1.mono (l2.trans (l0.trans (l3.trans l4)))⟩
  case fill a b c =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨y, s2, e2, e⟩ := e
    replace e := bind_some e; obtain ⟨k, s0, e0, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s4, e4, e5⟩ := e
    replace e5 := pure_some e5; obtain ⟨rfl, rfl⟩ := e5
    have l2 := (I.expr b _ _ _ e2).1
    have l0 := (I.expr c _ _ _ e0).1
    have l4 : Le F s0 t := commit_le e4 (fun _ _ _ => fill_le) fun _ _ _ => fill_obj
    refine ⟨(I.expr a _ _ _ e1).1.trans (l2.trans (l0.trans l4)), fun Γ σ v m G f R => ?_⟩
    obtain ⟨_, w, r4, q⟩ := commit_sim e4 (fun _ => fill_good O G _ _ _) fun _ _ _ => fill_obj
    refine Wp.fill ((I.expr a).first e1 G (l2.trans (l0.trans l4)) f R fun y1 _ _ R h1 => asPtr (Wp.pull ?_))
    refine (I.expr b).first e2 G (l0.trans l4) f R fun y2 _ _ R h2 => pullN ?_
    refine (I.expr c).first e0 G l4 f R fun y3 _ _ R h3 => ?_
    obtain ⟨p, p', k, rfl, rfl, rfl, q1, q6⟩ := q σ f _ _ _ (h1.mono (l2.trans l0)) (h2.mono l0) h3 _ _ R
    exact ⟨p, rfl, p', rfl, q1, r4 _ _ _ _ q6, h1.mono (l2.trans (l0.trans l4))⟩
  case apart a b c d =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨y, s2, e2, e⟩ := e
    replace e := bind_some e; obtain ⟨z, s3, e3, e⟩ := e
    replace e := bind_some e; obtain ⟨w, s4, e4, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s5, e5, e6⟩ := e
    replace e5 := need_some e5; obtain ⟨e5, rfl⟩ := e5
    replace e6 := pure_some e6; obtain ⟨rfl, rfl⟩ := e6
    have l2 := (I.expr b _ _ _ e2).1
    have l3 := (I.expr c _ _ _ e3).1
    have l4 := (I.expr d _ _ _ e4).1
    refine ⟨(I.expr a _ _ _ e1).1.trans (l2.trans (l3.trans l4)), fun Γ σ v m G f R => ?_⟩
    refine Wp.apart ((I.expr a).first e1 G (l2.trans (l3.trans l4)) f R fun y1 _ _ R h1 => asPtr (Wp.pull ?_))
    refine (I.expr b).first e2 G (l3.trans l4) f R fun y2 _ _ R h2 => pullN ?_
    refine (I.expr c).first e3 G l4 f R fun y3 _ _ R h3 => pull3 ?_
    refine (I.expr d).first e4 G (.refl _) f R fun y4 _ _ R h4 => ?_
    obtain ⟨p, i, q, j, rfl, rfl, rfl, rfl, k⟩ := apart_sound O G R e5 (h1.mono (l2.trans (l3.trans l4))) (h2.mono (l3.trans l4)) (h3.mono l4) h4
    exact ⟨p, rfl, i, rfl, q, rfl, k, R, rfl⟩
  case alloca a =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    split at e
    case h_2 => exact (fail_some e).elim
    have l := (birth_le (F := F) e).1
    refine ⟨(I.expr a _ _ _ e1).1.trans l, fun Γ σ v m G f R => Wp.alloca ((I.expr a).first e1 G l f R fun y1 _ _ R h => ?_)⟩
    cases h
    exact birth_rel e R
  case seq a b =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e2⟩ := e
    have l := I.expr b _ _ _ e2
    exact ⟨(I.expr a _ _ _ e1).1.trans l.1, fun Γ σ v m G f R =>
      Wp.seq ((I.expr a).first e1 G l.1 f R fun _ _ _ R _ => l.2 Γ σ _ _ G f R)⟩
  case ite c a b =>
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨y, s2, e2, e⟩ := e
    obtain ⟨rfl, k1, k2⟩ := condAt_some e2
    split at e
    · exact ite_key (I.expr c) e1 (K := fun _ => true) (I.expr a _ _ _ e) fun _ _ _ => k1 _ rfl
    · exact ite_key (I.expr c) e1 (K := fun _ => false) (I.expr b _ _ _ e) fun _ _ _ => k1 _ rfl
    · rename_i w neg
      replace e := bind_some e; obtain ⟨o, s3, e3, e⟩ := e
      replace e3 := peek_some e3; obtain ⟨-, rfl⟩ := e3
      refine ite_key (I.expr c) e1 (K := fun σ => decide (den σ w ≠ 0) != neg) ?_ fun _ _ _ => cond_inr (k2 _ rfl)
      split at e
      · rename_i nz
        replace e := bind_some e; obtain ⟨_, s4, e4, e⟩ := e
        obtain ⟨l4, k4⟩ := assume_some (F := F) e4
        have h : Le F s4 t ∧ ∀ Γ σ v m, Γ.Ok E P → Fine F σ t → Rel Γ σ s4 v m → Wp P X (if (nz != neg) = true then a else b) v m (Value Γ σ r t) Never := by
          cases d : nz != neg <;> rw [d] at e
          · exact I.expr b _ _ _ e
          · exact I.expr a _ _ _ e
        exact ⟨l4.trans h.1, fun Γ σ v m G f R => by rw [(k4 σ (h.1.fine σ f)).1]; exact h.2 Γ σ v m G f ((k4 σ (h.1.fine σ f)).2 _ _ _ R)⟩
      · cases neg
        · simpa using branchE (I.expr a) (I.expr b) _ _ _ e
        · simpa using branchE (I.expr b) (I.expr a) _ _ _ e
  case call f a =>
    replace e := bind_some e; obtain ⟨y, s0, e0, e⟩ := e
    split at e
    case h_2 => exact (fail_some e).elim
    replace e := bind_some e; obtain ⟨x, s1, e1, e2⟩ := e
    have l := I.call _ _ _ _ _ e2
    have l1 := (I.exprs a _ _ _ e1).1.trans l.1
    refine ⟨(I.expr f _ _ _ e0).1.trans l1, fun Γ σ v m G z R => Wp.call ((I.expr f).first e0 G l1 z R fun _ v m R h => ?_)⟩
    cases (h : _ = _)
    refine Tot.mono ((I.exprs a _ _ _ e1).2 Γ σ v m G (l.1.fine σ z) R) fun w v m h => ?_
    cases w
    · exact h
    · exact l.2 Γ σ v m _ G z h.1 h.2
  case scope x k al body =>
    replace e := bind_some e; obtain ⟨y, s1, e1, e⟩ := e
    split at e
    case h_2 => exact (fail_some e).elim
    replace e := bind_some e; obtain ⟨_, s2, e2, e⟩ := e
    replace e2 := peek_some e2; obtain ⟨rfl, rfl⟩ := e2
    replace e := bind_some e; obtain ⟨p, s3, e3, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s4, e4, e⟩ := e
    replace e := bind_some e; obtain ⟨o, s5, e5, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s6, e6, e⟩ := e
    replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
    have l3 := (birth_le (F := F) e3).1
    have l4 := (setVar_le (F := F) e4).1
    have l5 := I.expr body _ _ _ e5
    have l6 := pop_le (F := F) e6
    refine ⟨(I.expr k _ _ _ e1).1.trans (l3.trans (l4.trans (l5.1.trans l6))), fun Γ σ v m G f R =>
      Wp.scope ((I.expr k).first e1 G (l3.trans (l4.trans (l5.1.trans l6))) f R fun _ v m R h => ?_)⟩
    cases h
    have b := birth_rel e3 R
    have a := setVar_rel e4 b.1 b.2
    refine ⟨a.1, (l5.2 Γ σ _ _ G (l6.fine σ f) a.2).mono (fun _ _ _ h => ?_) fun j _ _ h => h⟩
    exact ⟨R.size.2 ▸ (pop_rel e6 R.size.1 h.1 G).1, R.size.2 ▸ (pop_rel e6 R.size.1 h.1 G).2 _ _ h.2⟩
  case loop a b =>
    replace e := bind_some e; obtain ⟨y, s1, e1, e⟩ := e
    split at e
    case h_2 => exact (fail_some e).elim
    replace e := bind_some e; obtain ⟨_, s2, e2, e⟩ := e
    replace e2 := check_some e2; obtain ⟨e2, rfl⟩ := e2
    replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
    obtain rfl := eq_of_beq e2
    have h := I.stmt _ _ _ _ e1
    refine ⟨h.1, fun Γ σ v m G f R => (Wp.loopEnd (h.2 Γ σ v m G f R)).mono (fun _ _ _ z => ⟨z.2.1, z.1⟩) fun j _ _ z => ?_⟩
    cases j with
    | cont => exact z
    | ret => obtain ⟨_, _, z, _⟩ := z; cases z
    | brk => obtain ⟨_, _, q, d⟩ := z; cases q; exact den_one σ d
  all_goals exact (fail_some e).elim

theorem exprs_step (I : Ind E P X F n) (c : Code) : Sim E P F (exprs E (n + 1) c) fun Γ σ a t v m =>
    Wps P X c v m (fun xs v m => Rel Γ σ t v m ∧ Args Γ σ t a xs) Never := by
  intro s r t e
  cases c <;> simp only [exprs] at e <;> try exact (fail_some e).elim
  · replace e := pure_some e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨.refl _, fun _ _ _ _ _ _ R => Wp.nil ⟨R, rfl, fun _ h => nomatch h⟩⟩
  · rename_i a b
    replace e := bind_some e; obtain ⟨x, s1, e1, e⟩ := e
    replace e := bind_some e; obtain ⟨_, s2, e2, e⟩ := e
    replace e2 := need_some e2; obtain ⟨e2, rfl⟩ := e2
    replace e := bind_some e; obtain ⟨y, s3, e3, e4⟩ := e
    replace e4 := pure_some e4; obtain ⟨rfl, rfl⟩ := e4
    have l := I.exprs b _ _ _ e3
    refine ⟨(I.expr a _ _ _ e1).1.trans l.1, fun Γ σ v m G f R => Wp.arg ((I.expr a).first e1 G l.1 f R fun y1 _ _ R h =>
      ⟨alive_set e2 h, Tot.mono (l.2 Γ σ _ _ G f R) fun z v m k => ?_⟩)⟩
    cases z
    · exact k
    · refine ⟨k.1, congrArg (· + 1) k.2.1, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h.mono l.1
      · exact k.2.2 z hz

theorem call_step (O : E.Ok P X F) (I : Ind E P X F n) {f args s r t} (e : call E (n + 1) f args s = some (r, t)) :
    Le F s t ∧ ∀ (Γ : Ctx) σ v m xs, Γ.Ok E P → Fine F σ t → Rel Γ σ s v m →
      Args Γ σ s args xs → Call P X f xs m fun x m' => Value Γ σ r t x v m' := by
  simp only [call] at e
  cases c : E.sums.any (·.name == f) <;> simp only [c, cond_true, cond_false] at e
  case true => exact ⟨bySums_le e, fun Γ σ v m xs G f R A => bySums_sound O G O.sums e f R A⟩
  replace e := bind_some e; obtain ⟨G0, s0, e0, e⟩ := e
  replace e0 := some?_some e0; obtain ⟨e0, rfl⟩ := e0
  replace e := bind_some e; obtain ⟨rules, s1, e1, e⟩ := e
  replace e := bind_some e; obtain ⟨old, s2, e2, e⟩ := e
  replace e := bind_some e; obtain ⟨o, s3, e3, e⟩ := e
  replace e := bind_some e; obtain ⟨_, s4, e4, e⟩ := e
  obtain ⟨⟨b, rfl, l1⟩, sub⟩ := prepare_some e1
  obtain ⟨l2, rfl⟩ := enter_le (F := F) e2
  have l3 := I.stmt _ _ _ _ e3
  have l4 := leave_le (F := F) e4
  have key : ∀ z, applyRules E args z rules s4 = some (r, t) → (∀ l, o = .next l → l = cst 1 ∧ z = .void) → (∀ y, o = .ret y → z = y) →
      Le F s0 t ∧ ∀ (Γ : Ctx) σ v m xs, Γ.Ok E P → Fine F σ t → Rel Γ σ s0 v m →
        Args Γ σ s0 args xs → Call P X f xs m fun x m' => Value Γ σ r t x v m' := fun z e h1 h2 => by
    have l5 := applyRules_le (F := F) e
    refine And.intro ((Le.withB l1).trans (l2.trans (l3.1.trans (l4.trans l5)))) fun (Γ : Ctx) σ v m xs G fi R A => ?_
    have A1 : Args Γ σ { s0 with b } args xs := ⟨A.1, fun x h => (A.2 x h).mono (Le.withB (F := F) l1)⟩
    have R1 : Rel Γ σ { s0 with b } v m := R.withB b s0.fault
    obtain ⟨n1, n2, R2⟩ := enter_rel e2 R1 A.1 A1.2
    have f4 := l5.fine σ fi
    have f3 := l4.fine σ f4
    have A4 : Args Γ σ s4 args xs := ⟨A.1, fun x h => (A1.2 x h).mono (l2.trans (l3.1.trans l4))⟩
    have ok : ∀ u ∈ rules, u.1.Ok F ∧ ∀ a ∈ u.2, ∃ n, a.Is σ n := fun u hu =>
      ⟨O.rules _ (sub u hu), prepare_sound O G e1 (l2.fine σ (l3.1.fine σ f3)).1 R A u hu⟩
    show Call P X _ xs m fun x m' => Value Γ σ r t x v m'
    refine Call.enter (O.funcs ▸ e0) n1 n2 ((l3.2 Γ σ _ _ G f3 R2).mono (fun _ v' m' h => ?_) fun j v' m' h => ?_)
    · obtain ⟨R3, l, rfl, _⟩ := h
      obtain ⟨_, rfl⟩ := h1 l rfl
      exact applyRules_sound O G ok e fi (leave_rel e4 R1 (l2.trans l3.1) R3 G).1 A4 rfl
    · cases j with
      | cont => exact h
      | brk =>
        obtain ⟨_, l, rfl, h⟩ := h
        obtain ⟨rfl, _⟩ := h1 l rfl
        exact den_one σ h
      | ret y =>
        obtain ⟨R3, l, rfl, h⟩ := h
        obtain rfl := h2 l rfl
        have := leave_rel e4 R1 (l2.trans l3.1) R3 G
        exact applyRules_sound O G ok e fi this.1 A4 (this.2 _ _ h)
  split at e
  · exact key _ e (fun _ h => by cases h) fun _ h => by cases h; rfl
  · replace e := bind_some e; obtain ⟨_, s5, e5, e⟩ := e
    replace e5 := check_some e5; obtain ⟨e5, rfl⟩ := e5
    exact key _ e (fun _ h => by cases h; exact ⟨eq_of_beq e5, rfl⟩) fun _ h => by cases h

end NistP.Edge.Sym
