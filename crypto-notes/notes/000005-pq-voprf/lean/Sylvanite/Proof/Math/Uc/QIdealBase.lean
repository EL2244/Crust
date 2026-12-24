import Sylvanite.Proof.Math.Uc.QIdealLow
/-! The environment's calls in both worlds: the relation, and the simple calls. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {K : Kit S O}
  {M : Model Q R} {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] {X : Final.Simulator M (rom Q' R') Leak} {lim : ℕ∞} {α β γ : Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {v : Bool} {T : Triple → O}

variable (K T) in
noncomputable def evW (c : (Wr K).M.Prog β) (u : Tr Q R) : PMF (β × Tr Q R) := (c.sim (up K) u).eval T

@[simp] theorem evW_pure (a : β) (u) : evW K T (.pure a) u = PMF.pure (a, u) := rfl
@[simp] theorem evW_pure' (a : β) (u) : evW K T (pure a) u = PMF.pure (a, u) := rfl
@[simp] theorem evW_bind (c : (Wr K).M.Prog β) (k : β → (Wr K).M.Prog γ) (u) :
    evW K T (c >>= k) u = (evW K T c u).bind fun o => evW K T (k o.1) o.2 := by simp [evW]
@[simp] theorem evW_map (c : (Wr K).M.Prog β) (k : β → γ) (u) :
    evW K T (k <$> c) u = (evW K T c u).map fun o => (k o.1, o.2) := by simp [evW]
@[simp] theorem evW_read (n : Point) (u : Tr Q R) :
    evW K T (read n) u = PMF.pure (T (back n), u.1, n :: u.2) := rfl

theorem evW_sim (q) (s) (u : Tr Q R) : evW K T (sim (lifted (W := Wr K) K X) q s) u =
    (exU K T ((lifted (W := Wr K) K X).step q s.1) s.2 u).map fun o => ((o.1.1.1, o.1.1.2, o.1.2), o.2) := by
  rw [sim, evW_map]; rfl

/-- A call that the core answers. -/
theorem evW_core {q : SimQ} {c : Core S} {n : Inner (O := O) X}
    (e : (lifted (W := Wr K) K X).step (.inr q) (c, n) = onInner K X q (c, n)) (F : Fn) (u : Tr Q R) :
    evW K T (sim (lifted (W := Wr K) K X) (.inr q) ((c, n), F)) u =
      (exU K T ((core (M := M) K q c).sim (lowH K X) n) F u).map
        fun o => ((o.1.1.1.1, (o.1.1.1.2, o.1.1.2), o.1.2), o.2) := by
  rw [evW_sim, e, onInner_eq, exU_map, PMF.map_comp]; rfl

theorem evS_run (q : SimQ) (o : Outer S) (s : PSt X) : evS K X T (o.run K q) s =
    (evS K X T (wrap lowReal (core (M := M) K q o.core) o.low) s).map
      fun a => ((a.1.1.1, { o with core := a.1.1.2, low := a.1.2 }), a.2) := evS_map ..

@[simp] theorem sim_low (q : Low) (n : Inner (O := O) X) :
    (low (M := M) q).sim (lowH K X) n = lowIdeal (S := S) X q n := sim_ask ..
@[simp] theorem wrap_low (q : Low) (l) : wrap lowReal (low (M := M) (Leak := Leak) q) l = lowReal q l :=
  wrap_call ..

def exS (c : Core S) (i : ℕ) (t : Bytes) : ℕ := S.nOut * cntS c i t

variable (T) in
/-- The outcome of one call from `o`, `s`: a flag, an announced point that is not new, more purchases than tickets,
or equal answers and related states. -/
def Good (o : Outer S) (s : PSt X) (x : (β × Outer S) × PSt X)
    (y : (β × ((Core S × Inner (O := O) X) × Fn)) × Tr Q R) : Prop :=
  x.1.2.Bad = true ∨ Meet s.1.1 s.1.2.2 o.low.2 x.1.2.low.2 ∨ DM S (exS x.1.2.core) x.1.2.low.2 x.2 ∨
    (x.1.1 = y.1.1 ∧ y.1.2.1.1 = x.1.2.core ∧
      RM S T (exS x.1.2.core) x.1.2.low.2 x.1.2.f x.2 y.1.2.1.2 y.1.2.2 y.2)

variable (K X T lim v) in
/-- The call is answered alike. -/
def Answered (q : Call fun _ : Q => False) : Prop :=
  ∀ (o : Outer S) (s : PSt X) n F u, o.Bad = false → Inv₀ o s.1.1 s.1.2.2 →
    RM S T (exS o.core) o.low.2 o.f s n F u → Lift (Good T o s) 0 (evS K X T (outer K lim q o) s)
      (evW K T (functionality S (lifted (W := Wr K) K X) v lim q ((o.core, n), F)) u)

variable {ex : ℕ → Bytes → ℕ} {hs : List Triple} {f₀ F : Fn} {s : PSt X} {n : Inner (O := O) X}
  {u : Tr Q R}

theorem RM.fn (h : RM S T ex hs f₀ s n F u) : ∃ tk, F = { f₀ with tickets := tk } := ⟨_, h.2.fn⟩

/-- Other books with the same corrupt keys and tickets. -/
theorem RM.set (h : RM S T ex hs f₀ s n F u) {f₁ F₁ : Fn} (hc : f₁.corrupt = f₀.corrupt)
    (hF : F₁ = { f₁ with tickets := F.tickets }) : RM S T ex hs f₁ s n F₁ u :=
  ⟨h.1, { h.2 with fn := by rw [hF], corF := hc ▸ h.2.corF, tick := by rw [hF]; exact h.2.tick }⟩

variable (S T) in
/-- After a program of the core. -/
def LR (ex : ℕ → Bytes → ℕ) (hs : List Triple) (f₀ : Fn) (l : Bytes × List Triple)
    (o : (β × Bytes × List Triple) × PSt X) (o' : ((β × Inner (O := O) X) × Fn) × Tr Q R) : Prop :=
  o.1.2 = l ∧ (DM S ex hs o.2 ∨ (o.1.1 = o'.1.1.1 ∧ RM S T ex hs f₀ o.2 o'.1.1.2 o'.1.2 o'.2))

theorem low_upkeep (h : RM S T ex hs f₀ s n F u) (i l) : Lift (LR S T ex hs f₀ l) 0
    (evS K X T (wrap lowReal (low (.upkeep i)) l) s) (exU K T ((low (.upkeep i)).sim (lowH K X) n) F u) := by
  erw [wrap_low, sim_low, evS_map, evS_srv, PMF.map_comp]
  refine Lift.map_left (Lift.mono (RM.step h (.inr (.upkeep i))) ?_ le_rfl)
  exact fun _ _ e => ⟨rfl, e.imp_right fun e => ⟨e.1, e.2 _⟩⟩

theorem low_key (h : RM S T ex hs f₀ s n F u) (src l) : Lift (LR S T ex hs f₀ l) 0
    (evS K X T (wrap lowReal (low (.key src)) l) s) (exU K T ((low (.key src)).sim (lowH K X) n) F u) := by
  erw [wrap_low, sim_low, evS_map, evS_srv, PMF.map_comp, exU_map]
  refine Lift.map_iff (Lift.mono (RM.step h (.inr (.key src))) ?_ le_rfl)
  exact fun _ _ e => ⟨rfl, e.imp_right fun e => ⟨e.1, (e.2 False).1,
    { (e.2 False).2 with keys := congrArg (· + 1) (e.2 False).2.keys }⟩⟩

theorem Rel.corrupt {b f g u} (r : Rel S T ex hs f₀ b f g F u) (i : ℕ) :
    Rel S T ex hs { f₀ with corrupt := i :: f₀.corrupt } { b with corrupt := i :: b.corrupt } f
      { g with book := { g.book with corrupt := i :: g.book.corrupt } }
      { F with corrupt := i :: F.corrupt } u :=
  { r with
    cor := fun j => by simp [r.cor]
    fn := by rw [r.fn]
    corF := fun j => by simp [r.corF]
    hid' := fun p a c => r.hid' p a fun d => c (.tail _ d)
    cached := fun p a a' c => r.cached p a a' fun d => c (.tail _ d)
    tick := fun j c => r.tick j fun d => c (.tail _ d)
    trace := fun m a => (r.trace m a).mono (fun _ => .tail _) (fun _ a => a) (fun _ a => a)
      fun _ a => a }

theorem low_corrupt (h : RM S T ex hs f₀ s n F u) {i} (lt : i < s.1.1.keys) (l) :
    Lift (LR S T ex hs { f₀ with corrupt := i :: f₀.corrupt } l) 0
    (evS K X T (wrap lowReal (low (.corrupt i)) l) s)
    (exU K T ((low (.corrupt i)).sim (lowH K X) n) { F with corrupt := i :: F.corrupt } u) := by
  erw [wrap_low, sim_low, evS_map, evS_srv, PMF.map_comp]
  have e₁ : ∀ a, S.note s.1.1 (.corrupt i) a = { s.1.1 with corrupt := i :: s.1.1.corrupt } :=
    fun _ => if_pos lt
  have e₂ : S.note n.2.book (.corrupt i) none = { n.2.book with corrupt := i :: n.2.book.corrupt } :=
    if_pos (h.2.keys ▸ lt)
  simp only [Scheme.idealCallO, lowIdeal, e₁, e₂, Function.comp_def]
  have r : RM S T ex hs { f₀ with corrupt := i :: f₀.corrupt }
      (({ s.1.1 with corrupt := i :: s.1.1.corrupt }, s.1.2), s.2.1, False)
      (n.book X { n.2.book with corrupt := i :: n.2.book.corrupt })
      { F with corrupt := i :: F.corrupt } u := ⟨h.1, h.2.corrupt i⟩
  refine Lift.map_left (Lift.mono (RM.step r (.inr (.corrupt i))) ?_ le_rfl)
  exact fun _ _ e => ⟨rfl, e.imp_right fun e => ⟨e.1, e.2 _⟩⟩

theorem alike_upkeep (i) : Answered K X lim v T (.upkeep i) := by
  intro o s n F u hb hi h
  obtain ⟨tk, rfl⟩ := h.fn
  simp only [outer, functionality]
  split_ifs
  · exact .pure (.inr (.inr (.inr ⟨rfl, rfl, h⟩)))
  rw [evS_run, evW_core rfl]
  simp only [core, wrap_map, sim_map, evS_map, exU_map, PMF.map_comp]
  refine Lift.map_iff ((low_upkeep h i _).mono ?_ le_rfl)
  rintro ⟨⟨a, _⟩, a'⟩ c ⟨rfl, e⟩
  exact .inr (.inr (e.imp_right fun e => ⟨e.1, rfl, e.2⟩))

theorem alike_key (src) : Answered K X lim v T (.key src) := by
  intro o s n F u hb hi h
  obtain ⟨tk, rfl⟩ := h.fn
  simp only [outer, functionality, evS_map, evW_bind]
  rw [evS_run, evW_core rfl]
  simp only [core, wrap_map, sim_map, evS_map, exU_map, PMF.map_comp, PMF.bind_map, Function.comp_def,
    evW_pure']
  refine Lift.map_iff ((low_key h src _).mono ?_ le_rfl)
  rintro ⟨⟨⟨l, k⟩, _⟩, a'⟩ ⟨⟨⟨_, n'⟩, F'⟩, u'⟩ ⟨rfl, e | ⟨rfl, r⟩⟩
  · exact .inr (.inr (.inl e))
  obtain ⟨tk', rfl⟩ := r.fn
  cases k with
  | none => exact .inr (.inr (.inr ⟨rfl, rfl, r.set rfl rfl⟩))
  | some k =>
    by_cases fl : some k.2 ∈ o.f.keys ∨ some k.2 ∈ o.f.held ∨ o.f.named.lookup k.1 ≠ none
    · exact .inl (by simp only [Outer.Bad, Option.any_some, decide_eq_true fl, Bool.or_true, Bool.true_or])
    have : decide (some k.2 ∉ o.f.keys ∧ some k.2 ∉ o.f.held ∧ o.f.named.lookup k.1 = none) = true :=
      decide_eq_true (by tauto)
    simp only [Good, Option.filter_some, this, if_true]
    exact .inr (.inr (.inr ⟨trivial, trivial, r.set rfl rfl⟩))

theorem alike_corrupt (i) : Answered K X lim v T (.corrupt i) := by
  intro o s n F u hb hi h
  obtain ⟨tk, rfl⟩ := h.fn
  simp only [outer, functionality]
  split_ifs with e
  · exact .pure (.inr (.inr (.inr ⟨rfl, rfl, h⟩)))
  have lt : i < s.1.1.keys := by
    rw [hi.nkeys]; by_contra a; exact e (by rw [List.getElem?_eq_none (not_lt.1 a)]; rfl)
  rw [evS_run, evW_core rfl]
  simp only [core, wrap_map, sim_map, evS_map, exU_map, PMF.map_comp]
  refine Lift.map_iff ((low_corrupt h lt _).mono ?_ le_rfl)
  rintro ⟨⟨a, _⟩, a'⟩ c ⟨rfl, e⟩
  exact .inr (.inr (e.imp_right fun e => ⟨e.1, rfl, e.2⟩))

theorem touch_bad {o : Outer S} {p} (h : p ∈ o.low.2) : (o.touch p).Bad = true := by
  simp [Outer.Bad, Outer.touch, h]

theorem Rel.own {b f g u} {p : Triple} (h : Rel S T ex hs f₀ b f g F u) (hp : p ∉ hs)
    (e : p ∈ b.given ∨ p ∈ b.tested) : Rel S T ex hs f₀ b f g F ((.own p.1, p.2) :: u) :=
  h.cons ⟨p, .inl ⟨rfl, fun a => hp (h.hid p a), .inr (.inr e)⟩⟩

theorem alike_value (i t x) : Answered K X lim v T (.value i t x) := by
  intro o s n F u hb hi h
  obtain ⟨tk, rfl⟩ := h.fn
  simp only [outer, functionality]
  split_ifs with e
  · exact .pure (.inr (.inr (.inr ⟨rfl, rfl, h⟩)))
  rw [evS_map]
  refine Lift.map_left ?_
  by_cases hp : (i, t, x) ∈ o.low.2
  · exact Lift.of_forall fun _ _ _ _ => .inl (touch_bad hp)
  rw [evS_srv, evW_bind, evW_sim]
  refine Lift.map_left ?_
  simp only [Scheme.idealCallO, exP_bind, exU_map, PMF.map_comp, PMF.bind_map, Function.comp_def]
  refine zero_add (0 : ℝ≥0∞) ▸ (RM.step h _).bind ?_
  rintro a - c - (e | ⟨e, r⟩)
  · refine Lift.of_forall fun y hy _ _ => .inr (.inr (.inl ?_))
    split_ifs at hy <;> simp [PMF.pure_map] at hy <;> subst hy <;> exact e
  have r' := (r False).2.book (b' := S.note s.1.1 (.value i t x) ([], none)) rfl rfl rfl rfl
    (List.subset_cons_self ..) fun _ a => a
  rw [← e]
  split_ifs
  · exact .pure (.inr (.inr (.inr ⟨rfl, rfl, (r False).1, r'⟩)))
  · simp only [exP_map, exP_read, evW_map, evW_read, PMF.pure_map]
    exact .pure (.inr (.inr (.inr ⟨rfl, rfl, (r False).1, r'.own (p := (i, t, x)) hp (.inl (.head _))⟩)))

theorem alike_check (i t x y) : Answered K X lim v T (.check i t x y) := by
  intro o s n F u hb hi h
  obtain ⟨tk, rfl⟩ := h.fn
  simp only [outer, functionality]
  split_ifs with e
  · exact .pure (.inr (.inr (.inr ⟨rfl, rfl, h⟩)))
  rw [evS_map]
  refine Lift.map_left ?_
  by_cases hp : (i, t, x) ∈ o.low.2
  · exact Lift.of_forall fun _ _ _ _ => .inl (touch_bad hp)
  rw [evS_srv, evW_bind, evW_sim]
  refine Lift.map_left ?_
  simp only [Scheme.idealCallO, exP_bind, exU_map, PMF.map_comp, PMF.bind_map, Function.comp_def,
    exP_read, PMF.pure_bind, exP_map]
  refine zero_add (0 : ℝ≥0∞) ▸ (RM.step h _).bind ?_
  rintro a - c - (e | ⟨e, r⟩)
  · refine Lift.of_forall fun y hy _ _ => .inr (.inr (.inl ?_))
    obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact e.grow (step_used d hd)
  have r' : RM S T (exS o.core) o.low.2 o.f
      (({ s.1.1 with tested := (i, t, x) :: s.1.1.tested }, a.1.2), a.2, False) c.1.1.2 c.1.2 c.2 :=
    ⟨(r False).1, (r False).2.book rfl rfl rfl rfl (fun _ a => a) (List.subset_cons_self ..)⟩
  have r'' : RM S T (exS o.core) o.low.2 o.f
      (({ s.1.1 with tested := (i, t, x) :: s.1.1.tested }, a.1.2), a.2, False) c.1.1.2 c.1.2
      (c.2.1, (.own i, t, x) :: c.2.2) := ⟨r'.1, r'.2.own (p := (i, t, x)) hp (.inr (.head _))⟩
  rw [← e]
  rcases a.1.1.2 with _ | _ <;>
    simp only [Bool.false_eq_true, if_false, if_true, evW_bind, evW_map, evW_read, evW_pure', PMF.pure_map,
      PMF.pure_bind] <;> erw [evW_sim, exU_map, PMF.map_comp, PMF.map_comp]
  · refine Lift.map_iff (Lift.mono (RM.step r' (.inr (.verdict i t x.length y.length false))) ?_ le_rfl)
    exact fun _ _ e => .inr (.inr (e.imp_right fun e => ⟨congrArg (·, _) e.1, rfl, e.2 _⟩))
  · refine Lift.map_iff (Lift.mono (RM.step r'' (.inr (.verdict i t x.length y.length (decide (K.bytes (T (i, t, x)) = y))))) ?_ le_rfl)
    exact fun _ _ e => .inr (.inr (e.imp_right fun e => ⟨congrArg (·, _) e.1, rfl, e.2 _⟩))

theorem alike_load (l) : Answered K X lim v T (.cli (.load l)) := by
  intro o s n F u hb hi h
  obtain ⟨tk, rfl⟩ := h.fn
  simp only [outer, functionality, evS_map, evW_bind]
  rw [evS_run, evW_core rfl]
  simp only [core, wrap_map, sim_map, evS_map, exU_map, PMF.map_comp, PMF.bind_map, Function.comp_def,
    evW_pure']
  refine Lift.map_iff (((Mild.alone _).lift o.low h).mono ?_ le_rfl)
  rintro ⟨⟨⟨⟨lk, k⟩, cl⟩, _⟩, a'⟩ ⟨⟨⟨_, n'⟩, F'⟩, u'⟩ ⟨rfl, e | ⟨rfl, r⟩⟩
  · exact .inr (.inr (.inl e))
  obtain ⟨tk', rfl⟩ := r.fn
  cases k with
  | none => exact .inr (.inr (.inr ⟨rfl, rfl, r.set rfl rfl⟩))
  | some k =>
    by_cases fl : (o.f.wanted l).all (· = k) = true
    swap
    · exact .inl (by simp only [Outer.Bad, Option.any_some, fl]; simp)
    have : (Fn.wanted { o.f with tickets := tk' } l).all (· = k) = true := by cases l <;> exact fl
    simp only [Good, Option.filter_some, this, if_true]
    exact .inr (.inr (.inr ⟨trivial, trivial, r.set rfl rfl⟩))

end Sylvanite.Final.Uc.Wrap
