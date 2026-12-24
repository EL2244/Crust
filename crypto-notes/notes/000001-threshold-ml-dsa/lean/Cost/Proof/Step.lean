import Cost.Proof.Sim
import Cost.Proof.List
/-! # Steps that refuse and keep a state

The games write their steps in ExceptT over StateT. St reads such steps as they stand. It takes how the state is held
before the step and gives how it is held after, since lists and counters grow. A potential Φ on states spreads costs. -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {Q α β ε σ X : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {Φ : σ → ℕ} {S S₀ S₁ S₂ S' : Rep σ}
  {re : Rep ε} {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' : ℕ}

abbrev Steps (ε σ : Type) (R : Q → Type) := ExceptT ε (StateT σ (Prog Q R))
/-- From v and a state that S holds, the code c plays the step m. It ends on a pair of the outcome and the state. -/
class St (E : Library) (δ : ℝ≥0∞) (J : Port Q R) (Φ : σ → ℕ) (re : Rep ε) (v : Val) (S : Rep σ) (m : Steps ε σ R α)
    (r : outParam (Rep α)) (S' : outParam (Rep σ)) (c : outParam Code) (n : outParam ℕ) : Prop where
  out : ∀ s t, S s t → Sim δ J (fun a (y : Val × ℕ) g => outcome re r a.1 y.1.fst ∧ S' a.2 y.1.snd ∧
    y.2 + g + Φ a.2 ≤ n + Φ s) (m.run.run s) (run E c (pair v t))
theorem outcome_mono {r₁ : Rep α} (h : ∀ a w, r a w → r₁ a w) : ∀ {x w}, outcome re r x w → outcome re r₁ x w
  | .error _, _, u => u | .ok _, _, u => ⟨u.1, h _ _ u.2⟩
theorem St.mono {m : Steps ε σ R α} (h : St E δ J Φ re v S m r S' c n) {r₁ : Rep α} (hS : ∀ s t, S₀ s t → S s t)
    (hr : ∀ a w, r a w → r₁ a w) (hS' : ∀ s t, S' s t → S₁ s t) (hn : n ≤ n') : St E δ J Φ re v S₀ m r₁ S₁ c n' :=
  ⟨fun s t h₀ => (h.out s t (hS s t h₀)).mono fun _ _ _ ⟨a, b, c⟩ => ⟨outcome_mono hr a, hS' _ _ b, by omega⟩⟩

/-! ## Marks on the potential -/
/-- S holds the state, whose potential is at least that of a. So a state made from a may be set. -/
def noLess (Φ : σ → ℕ) (S : Rep σ) (a : σ) : Rep σ := fun s t => S s t ∧ Φ a ≤ Φ s
/-- S₀ is S without its marks. -/
class Bare (S : Rep σ) (S₀ : outParam (Rep σ)) : Prop where out : ∀ s t, S s t → S₀ s t
instance (priority := 500) : Bare S S := ⟨fun _ _ => id⟩
instance {a : σ} [h : Bare S S₀] : Bare (noLess Φ S a) S₀ := ⟨fun _ _ u => h.out _ _ u.1⟩
/-- S' is the relation found under a binder, without the marks that read the bound variable. -/
class Drop (g : X → Rep σ) (S' : outParam (Rep σ)) : Prop where out : ∀ x s t, g x s t → S' s t
instance (priority := 500) {g : X → Rep σ} {a : X → σ} [h : Drop g S'] : Drop (fun x => noLess Φ (g x) (a x)) S' :=
  ⟨fun x _ _ u => h.out x _ _ u.1⟩
instance : Drop (fun _ : X => S) S := ⟨fun _ _ _ => id⟩
instance (priority := 400) {a : σ} [h : Join S₁ S₂ S'] : Join (noLess Φ S₁ a) S₂ S' := ⟨fun _ _ u => h.left _ _ u.1, h.right⟩
instance (priority := 400) {a : σ} [h : Join S₁ S₂ S'] : Join S₁ (noLess Φ S₂ a) S' := ⟨h.left, fun _ _ u => h.right _ _ u.1⟩
class NoRise (a b : ℕ) : Prop where out : a ≤ b
instance {a : ℕ} : NoRise a a := ⟨le_rfl⟩
/-- The potential of x is at most that of each state that S holds. -/
class Settable (Φ : σ → ℕ) (S : Rep σ) (x : σ) : Prop where out : ∀ s t, S s t → Φ x ≤ Φ s
instance (priority := 500) {a x : σ} [h : Settable Φ S x] : Settable Φ (noLess Φ S a) x := ⟨fun _ _ u => h.out _ _ u.1⟩
instance {a x : σ} [h : NoRise (Φ x) (Φ a)] : Settable Φ (noLess Φ S a) x := ⟨fun _ _ u => h.out.trans u.2⟩
instance {x : σ} {k : ℕ} : Settable (fun _ => k) S x := ⟨fun _ _ _ => le_rfl⟩

/-! ## Rules -/
/-- The result of c on the first part, under a tag, beside the state. -/
abbrev tagged (k : ℕ) (c : Code) : Code := .pair (.pair (.num k) (.comp c .fst)) .snd
theorem run_tagged {k m : ℕ} {w : Val} (t : Val) (h : run E c v = pure (w, m)) :
    run E (tagged k c) (pair v t) = pure (pair (pair (num k) w) t, k.size + 1 + (1 + m + 1) + 1 + 1 + 1) := by
  simp only [run]
  change Prog.bind (Prog.bind (Prog.bind (run E c v) _) _) _ = _
  rw [h]; rfl
instance St.pure {a : α} [h : Ev E v a r c n] : St E δ J Φ re v S (pure a) r S (tagged 1 c) (n + 7) := ⟨fun s t hS => by
  obtain ⟨w, m, h1, h2, h3⟩ := h.out
  exact run_tagged t h1 ▸ .ret ⟨⟨rfl, h2⟩, hS, by simp only [Nat.size_one]; omega⟩⟩
instance St.throw {e : ε} {r₀ : Rep ε} [h : Ev E v e r₀ c n] [u : Sub r₀ re] :
    St E δ J Φ re v S (throw e : Steps ε σ R α) never S (tagged 0 c) (n + 7) := ⟨fun s t hS => by
  obtain ⟨w, m, h1, h2, h3⟩ := h.out
  exact run_tagged t h1 ▸ .ret ⟨⟨rfl, u.out _ _ h2⟩, hS, by simp only [Nat.size_zero]; omega⟩⟩
instance St.get [b : Bare S S₀] : St E δ J Φ re v S get S₀ S (.pair (.pair (.num 1) .snd) .snd) 6 :=
  ⟨fun s t hS => .ret ⟨⟨rfl, b.out _ _ hS⟩, hS, by simp⟩⟩
instance St.set {x : σ} [h : Ev E v x S₁ c n] [u : Settable Φ S x] :
    St E δ J Φ re v S (set x) any (noLess Φ S₁ x) (.pair (.pair (.num 1) .id) (.comp c .fst)) (n + 7) := ⟨fun s t hS => by
  obtain ⟨w, m, h1, h2, h3⟩ := h.out
  simp only [run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (run E c v) _) _)
  rw [h1]
  exact .ret ⟨⟨rfl, trivial⟩, ⟨h2, le_rfl⟩, by have := u.out s t hS; simp only [Nat.size_one]; omega⟩⟩
/-- modify, where the potential may fall by d, which pays for d steps. -/
theorem St.paid {f : σ → σ} {d : ℕ} (h : ∀ z : Held S, Ev E (pair v z.w) (f z.a) S₁ c n)
    (u : ∀ s t, S s t → Φ (f s) + d ≤ Φ s) (hn : n + 5 ≤ n' + d) :
    St E δ J Φ re v S (modify f) any S₁ (.pair (.pair (.num 1) .id) c) n' := ⟨fun s t hS => by
  obtain ⟨w, m, h1, h2, h3⟩ := (h ⟨s, t, hS⟩).out
  simp only [run]
  change Sim _ _ _ _ (Prog.bind (run E c (pair v t)) _)
  rw [h1]
  exact .ret ⟨⟨rfl, trivial⟩, h2, by have := u s t hS; simp only [Nat.size_one]; omega⟩⟩
instance St.modify {f : σ → σ} {g : Held S₀ → Rep σ} [b : Bare S S₀] [h : ∀ z : Held S₀, Ev E (pair v z.w) (f z.a) (g z) c n]
    [e : Const g S₁] [u : ∀ s, NoRise (Φ (f s)) (Φ s)] :
    St E δ J Φ re v S (modify f) any S₁ (.pair (.pair (.num 1) .id) c) (n + 5) := by
  obtain rfl := e.out
  exact (St.paid (d := 0) h (fun s _ _ => (u s).out) le_rfl).mono b.out (fun _ _ => id) (fun _ _ => id) le_rfl
instance St.lift {p : Prog Q R α} [h : Ex E δ J v p r c n] : St E δ J Φ re v S (liftM p) r S (tagged 1 c) (n + 7) :=
  ⟨fun s t hS => by
    refine ((h.out.maps (·, s) _).maps (fun x : α × σ => (Except.ok x.1, x.2)) _).right _ ?_
    rintro _ _ g ⟨_, _, ⟨a, y, ⟨h1, h2⟩, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨⟨rfl, h1⟩, hS, by simp only [Nat.size_one]; omega⟩⟩
/-- After c, the code c' runs on the input with the value and on the new state, unless c refused. -/
abbrev andThen (c c' : Code) : Code := .comp (.ite (.comp .fst (.comp .fst .snd))
  (.comp c' (.pair (.pair (.comp .fst .fst) (.comp .snd (.comp .fst .snd))) (.comp .snd .snd))) .snd) (.pair .id c)
/-- The rule for bind, for any statements on the two parts. -/
theorem Sim.andThen {m : Steps ε σ R α} {k : α → Steps ε σ R β} {s t} {P : Except ε α × σ → Val × ℕ → ℕ → Prop}
    {T : Except ε β × σ → Val × ℕ → ℕ → Prop} (h : Sim δ J P (m.run.run s) (run E c (pair v t)))
    (no : ∀ e s' y g, P (.error e, s') y g → y.1.fst.fst = num 0 ∧ T (.error e, s') (y.1, y.2 + 10) g)
    (yes : ∀ a s' y g, P (.ok a, s') y g → y.1.fst.fst ≠ num 0 ∧ Sim δ J (fun b z g' => T b (z.1, y.2 + z.2 + 23) (g + g'))
      ((k a).run.run s') (run E c' (pair (pair v y.1.fst.snd) y.1.snd))) :
    Sim δ J T ((m >>= k).run.run s) (run E (Cost.andThen c c') (pair v t)) := by
  refine Sim.bind (k := fun p : Except ε α × σ => ExceptT.bindCont k p.1 p.2) (h.right' _) ?_
  rintro ⟨a, s'⟩ _ g ⟨y, hP, rfl⟩
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if y.1.fst.fst = num 0 then _ else _) _) _)
  cases a with
  | error e =>
    rw [if_pos (no e s' y g hP).1]
    refine .ret ?_
    change T (.error e, s') (y.1, 1 + y.2 + 1 + (1 + 1 + 1 + 1 + 1 + 1 + 1) + 1) g
    rw [show 1 + y.2 + 1 + (1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = y.2 + 10 by omega]; exact (no e s' y g hP).2
  | ok a =>
    rw [if_neg (yes a s' y g hP).1]
    refine (((yes a s' y g hP).2.right' _).right' _).right _ ?_
    rintro b _ g' ⟨_, ⟨z, h3, rfl⟩, rfl⟩
    convert h3 using 2
    simp only; omega
theorem St.bind' {m : Steps ε σ R α} {k : α → Steps ε σ R β} (h : St E δ J Φ re v S m r S₁ c n)
    (h' : ∀ z : Held r, St E δ J Φ re (pair v z.w) S₁ (k z.a) r' S' c' n') (j : ∀ s t, S₁ s t → S' s t) :
    St E δ J Φ re v S (m >>= k) r' S' (andThen c c') (n + n' + 23) := ⟨fun s t hS => Sim.andThen (h.out s t hS)
  (fun e s' y g ⟨h1, h2, h3⟩ => ⟨h1.1, h1, j _ _ h2, by simp only at *; omega⟩) fun a s' y g ⟨h1, h2, h3⟩ =>
    ⟨by rw [h1.1]; simp, ((h' ⟨a, _, h1.2⟩).out s' _ h2).mono fun b z g' ⟨h4, h5, h6⟩ => ⟨h4, h5, by simp only at *; omega⟩⟩⟩
instance St.bind {m : Steps ε σ R α} {k : α → Steps ε σ R β} {f : Held r → Rep β} {g : Held r → Rep σ}
    [h : St E δ J Φ re v S m r S₁ c n] [h' : ∀ z : Held r, St E δ J Φ re (pair v z.w) S₁ (k z.a) (f z) (g z) c' n']
    [e : Const f r'] [d : Drop g S₂] [j : Join S₁ S₂ S'] :
    St E δ J Φ re v S (m >>= k) r' S' (andThen c c') (n + n' + 23) := by
  obtain rfl := e.out
  exact h.bind' (fun z => (h' z).mono (fun _ _ => id) (fun _ _ => id) (fun _ _ u => j.right _ _ (d.out z _ _ u)) le_rfl) j.left
/-- A read of the state marks it, so that a state made from the value may be set. -/
instance St.read {k : σ → Steps ε σ R β} {f : Held S₀ → Rep β} {g : Held S₀ → Rep σ} [b : Bare S S₀]
    [h' : ∀ z : Held S₀, St E δ J Φ re (pair v z.w) (noLess Φ S z.a) (k z.a) (f z) (g z) c' n'] [e : Const f r']
    [d : Drop g S'] : St E δ J Φ re v S (MonadState.get >>= k) r' S' (.comp c' (.pair .id .snd)) (n' + 4) := by
  obtain rfl := e.out
  refine ⟨fun s t hS => ((h' ⟨s, t, b.out _ _ hS⟩).out s t ⟨hS, le_rfl⟩).right _ ?_⟩
  exact fun a y g ⟨h1, h2, h3⟩ => ⟨h1, d.out _ _ _ h2, by simp only at *; omega⟩
instance St.map {m : Steps ε σ R α} {f : α → β} {g : Held r → Rep β} [h : St E δ J Φ re v S m r S₁ c n]
    [h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) (g z) c' n'] [e : Const g r'] :
    St E δ J Φ re v S (f <$> m) r' S₁ (andThen c (tagged 1 c')) (n + (n' + 7) + 23) := by
  obtain rfl := e.out
  exact (h.bind' (k := fun a => Pure.pure (f a)) (fun z => St.pure (h := h' z)) fun _ _ => id :)
instance St.dite {P : Prop} {_ : Decidable P} {b : ℕ} {m : P → Steps ε σ R β} {m' : ¬ P → Steps ε σ R β} {r₁ r₂ : Rep β}
    {f : PLift P → Rep β} {f' : PLift (¬ P) → Rep β} {g : PLift P → Rep σ} {g' : PLift (¬ P) → Rep σ}
    [h : Ev E v P (sized b) c n] [h' : ∀ e : PLift P, St E δ J Φ re v S (m e.down) (f e) (g e) c' n']
    [h'' : ∀ e : PLift (¬ P), St E δ J Φ re v S (m' e.down) (f' e) (g' e) c'' n''] [e : Const f r₁] [e' : Const f' r₂]
    [d : Drop g S₁] [d' : Drop g' S₂] [j : Join r₁ r₂ r'] [j' : Join S₁ S₂ S'] :
    St E δ J Φ re v S (dite P m m') r' S' (.ite (.comp c .fst) c' c'') (n + 2 + max n' n'' + 1) := ⟨fun s t hS => by
  obtain rfl := e.out; obtain rfl := e'.out
  refine Sim.test (evAfter h rfl) (fun k hk hP => ?_) fun k hk hP => ?_
  · rw [dif_pos hP]
    exact ((h' ⟨hP⟩).out s t hS).mono fun a y _ ⟨h1, h2, h3⟩ =>
      ⟨outcome_mono j.left h1, j'.left _ _ (d.out _ _ _ h2), by simp only; omega⟩
  · rw [dif_neg hP]
    exact ((h'' ⟨hP⟩).out s t hS).mono fun a y _ ⟨h1, h2, h3⟩ =>
      ⟨outcome_mono j.right h1, j'.right _ _ (d'.out _ _ _ h2), by simp only; omega⟩⟩
instance St.ite {P : Prop} {_ : Decidable P} {b : ℕ} {m m' : Steps ε σ R β} {r₁ r₂ : Rep β} [h : Ev E v P (sized b) c n]
    [h' : St E δ J Φ re v S m r₁ S₁ c' n'] [h'' : St E δ J Φ re v S m' r₂ S₂ c'' n''] [j : Join r₁ r₂ r'] [j' : Join S₁ S₂ S'] :
    St E δ J Φ re v S (if P then m else m') r' S' (.ite (.comp c .fst) c' c'') (n + 2 + max n' n'' + 1) :=
  St.dite (m := fun _ => m) (m' := fun _ => m') (f := fun _ => r₁) (f' := fun _ => r₂) (g := fun _ => S₁) (g' := fun _ => S₂)
/-- A test on an option. The input gains the value on the branch for some. -/
abbrev orElse' (c t e : Code) : Code := .comp (.ite .snd
  (.comp t (.pair (.pair (.comp .fst .fst) (.comp .snd .snd)) (.comp .snd .fst))) (.comp e .fst)) (.pair .id (.comp c .fst))
instance St.elim {o : Option α} {m : Steps ε σ R β} {k : α → Steps ε σ R β} {f : Held r → Rep β} {g : Held r → Rep σ}
    {r₁ r₂ : Rep β} [h : Ev E v o (maybe r) c n] [h' : St E δ J Φ re v S m r₁ S₁ c' n']
    [h'' : ∀ z : Held r, St E δ J Φ re (pair v z.w) S (k z.a) (f z) (g z) c'' n''] [e : Const f r₂] [d : Drop g S₂]
    [j : Join r₁ r₂ r'] [j' : Join S₁ S₂ S'] :
    St E δ J Φ re v S (o.elim m k) r' S' (orElse' c c'' c') (n + max n' n'' + 19) := ⟨fun s t hS => by
  obtain rfl := e.out
  obtain ⟨w, i, h1, hr, hn⟩ := h.out
  rw [run, run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run E c v) _) _) _)
  rw [h1]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if w = num 0 then _ else _) _) _)
  cases o with
  | none =>
    rw [if_pos (show w = num 0 from hr)]
    refine (((h'.out s t hS).right' _).right' _).right _ ?_
    rintro b _ g' ⟨_, ⟨y, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    exact ⟨outcome_mono j.left h1, j'.left _ _ h2, by simp only at *; omega⟩
  | some a =>
    rw [if_neg (by rintro rfl; exact absurd hr.1 (by simp [Val.fst]))]
    refine ((((h'' ⟨a, w.snd, hr.2⟩).out s t hS).right' _).right' _).right _ ?_
    rintro b _ g' ⟨_, ⟨y, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    exact ⟨outcome_mono j.right h1, j'.right _ _ (d.out _ _ _ h2), by simp only at *; omega⟩⟩
end Cost
