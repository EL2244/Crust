import Common.MLDSA
import Cost.Statement.Machine
import Common.Laws
/-! # Judgements for proofs on cost

Nothing here is trusted. A proof picks how each value of a reduction is held, by any relation r. Ev reads a term of the
reduction as it stands and finds code and a bound on steps, by instances. Ex does the same for programs. -/
noncomputable section
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {Q α β γ : Type} {R : Q → Type}

abbrev Rep (α : Type) := α → Val → Prop
/-- The value's own code, of at most b bits. -/
def sized [Data α] (b : ℕ) : Rep α := fun a w => w = code a ∧ w.size ≤ b
def both (r : Rep α) (r' : Rep β) : Rep (α × β) := fun x w => r x.1 w.fst ∧ r' x.2 w.snd
def maybe (r : Rep α) : Rep (Option α) := fun o w => o.elim (w = num 0) fun a => w.fst = num 1 ∧ r a w.snd
/-- A function, held as a table on the codes of its points. An empty cell reads 0. -/
def table [Data α] (r : Rep β) : Rep (α → β) := fun f w => ∀ a, r (f a) (w.get (code a).path)
/-- w holds a. -/
class Has (r : outParam (Rep α)) (a : α) (w : Val) : Prop where out : r a w
/-- A bound variable with the value that holds it. Instance search reads no hypothesis under a binder, so a rule binds
this triple in place of a variable and a hypothesis. -/
structure Held (r : Rep α) where (a : α) (w : Val) (ok : r a w)
instance Held.has {r : Rep α} (z : Held r) : Has r z.a z.w := ⟨z.ok⟩
/-- The relation found under a binder does not read the bound variable. -/
class Const {X : Type} (f : X → β) (r : outParam β) : Prop where out : f = fun _ => r
instance {X : Type} {r : β} : Const (fun _ : X => r) r := ⟨rfl⟩
def any : Rep α := fun _ _ => True
/-- What a refusal gives in place of a value. -/
def never : Rep α := fun _ _ => False
/-- A number up to N. -/
def upto (N : ℕ) : Rep ℕ := fun x w => w = num x ∧ x ≤ N
/-- What r holds, r' holds too. -/
class Sub (r r' : Rep α) : Prop where out : ∀ x w, r x w → r' x w
instance (priority := 500) {r : Rep α} : Sub r r := ⟨fun _ _ => id⟩
/-- r holds what either r₁ or r₂ holds. -/
class Join (r₁ r₂ : Rep α) (r : outParam (Rep α)) : Prop where (left : ∀ x w, r₁ x w → r x w) (right : ∀ x w, r₂ x w → r x w)
instance (priority := 500) {r : Rep α} : Join r r r := ⟨fun _ _ => id, fun _ _ => id⟩
instance {r : Rep α} : Join r never r := ⟨fun _ _ => id, fun _ _ h => h.elim⟩
instance {r : Rep α} : Join never r r := ⟨fun _ _ h => h.elim, fun _ _ => id⟩
/-- Values with one code are equal. -/
class Inj (α : Type) [Data α] : Prop where out : Function.Injective (code : α → Val)
/-- The code has at most s bits. -/
class Sized (c : Code) (s : outParam ℕ) : Prop where out : c.size ≤ s
/-- Some code of at most s bits meets P. A proved definition names its code by this. -/
def Made (s : ℕ) (P : Code → Prop) : Prop := ∃ c, P c ∧ c.size ≤ s
def Made.code {s : ℕ} {P : Code → Prop} (h : Made s P) : Code := h.choose
theorem Made.spec {s : ℕ} {P : Code → Prop} (h : Made s P) : P h.code := h.choose_spec.1
instance {s : ℕ} {P : Code → Prop} {h : Made s P} : Sized h.code s := ⟨h.choose_spec.2⟩
/-- From v, the code c gives a value that holds e, in at most n steps, with no draw and no call. -/
class Ev (E : Library) (v : Val) (e : α) (r : outParam (Rep α)) (c : outParam Code) (n : outParam ℕ) : Prop where
  out : ∃ w m, run E c v = pure (w, m) ∧ r e w ∧ m ≤ n

/-- How calls and replies are held, and what a call is charged. -/
structure Port (Q : Type) (R : Q → Type) where
  (call : Q → Val ⊕ ℕ × Val → Prop) (reply : (x : Q) → R x → Val → Prop) (fee : Q → ℕ)
/-- Each path of the second program, on any answers and draws, is a path of the first. -/
inductive Covers : Prog Q R α → Prog Q R α → Prop
  | ret (a : α) : Covers (.ret a) (.ret a)
  | ask (x : Q) {k k' : R x → Prog Q R α} : (∀ r, Covers (k r) (k' r)) → Covers (.ask x k) (.ask x k')
  | left {β : Type} {l : PMF β} {k p} (b : β) : Covers (k b) p → Covers (.draw l k) p
  | right {β : Type} {l : PMF β} {k p} : (∀ b, Covers p (k b)) → Covers p (.draw l k)
/-- Alike, where the second program has no path of its own. -/
structure Akin (p p' : Prog Q R α) : Prop where (alike : Alike p p') (covers : Covers p p')
/-- The program makes no call, on any draws. -/
def Mute : Prog Q R α → Prop | .ret _ => True | .draw _ k => ∀ b, Mute (k b) | .ask .. => False
class Silent (p : Prog Q R α) : Prop where out : Mute p
section
variable {Q' σ : Type} {R' : Q' → Type} {p p' : Prog Q R α}
theorem Covers.bind_right {f f' : α → Prog Q R β} (h : ∀ a, Covers (f a) (f' a)) : ∀ p : Prog Q R α, Covers (p.bind f) (p.bind f')
  | .ret a => h a | .draw _ k => .right fun b => .left b (bind_right h (k b)) | .ask x k => .ask x fun r => bind_right h (k r)
theorem Covers.refl : ∀ p : Prog Q R α, Covers p p
  | .ret a => .ret a | .draw _ k => .right fun b => .left b (refl (k b)) | .ask x k => .ask x fun r => refl (k r)
theorem Covers.bind_left (h : Covers p p') (f : α → Prog Q R β) : Covers (p.bind f) (p'.bind f) := by
  induction h with
  | ret a => exact .refl _
  | ask x _ ih => exact .ask x ih
  | left b _ ih => exact .left b ih
  | right _ ih => exact .right ih
theorem Covers.serve_left (h : Covers p p') (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Covers (p.serve g s) (p'.serve g s) := by
  induction h generalizing s with
  | ret a => exact .refl _
  | ask x _ ih => exact .bind_right (fun r : _ × σ => ih r.1 r.2) _
  | left b _ ih => exact .left b (ih s)
  | right _ ih => exact .right fun b => ih b s
theorem Covers.via (h : Covers p p') (g : (x : Q) → Prog Q' R' (R x)) : Covers (p.via g) (p'.via g) := by
  induction h with
  | ret a => exact .refl _
  | ask x _ ih => exact .bind_right ih _
  | left b _ ih => exact .left b ih
  | right _ ih => exact .right ih
theorem Covers.leaves (h : Covers p p') {P : α → Prop} : Leaves P p → Leaves P p' := by
  induction h with
  | ret a => exact id
  | ask x _ ih => exact fun u r => ih r (u r)
  | left b _ ih => exact fun u => ih (u b)
  | right _ ih => exact fun u b => ih b u
theorem Covers.mute (l : PMF α) : ∀ {p : Prog Q R α}, Mute p → Covers (sample l) p
  | .ret a, _ => .left a (.ret a) | .draw _ _, h => .right fun b => mute l (h b)
theorem Akin.refl (p : Prog Q R α) : Akin p p := ⟨.refl p, .refl p⟩
theorem Akin.bind_left (h : Akin p p') (f : α → Prog Q R β) : Akin (p.bind f) (p'.bind f) := ⟨h.1.bind_left f, h.2.bind_left f⟩
theorem Akin.fmap (h : Akin p p') (f : α → β) : Akin (f <$> p) (f <$> p') := h.bind_left _
theorem Akin.serve_left (h : Akin p p') (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Akin (p.serve g s) (p'.serve g s) :=
  ⟨h.1.serve_left g s, h.2.serve_left g s⟩
theorem Mute.bind {f : α → Prog Q R β} (h : ∀ a, Mute (f a)) : ∀ {p : Prog Q R α}, Mute p → Mute (p.bind f)
  | .ret a, _ => h a | .draw _ _, u => fun b => bind h (u b)
instance {a : α} : Silent (pure a : Prog Q R α) := ⟨trivial⟩
instance {a : α} : Silent (.ret a : Prog Q R α) := ⟨trivial⟩
instance {l : PMF α} : Silent (sample l : Prog Q R α) := ⟨fun _ => trivial⟩
instance {f : α → Prog Q R β} [u : Silent p] [h : ∀ a, Silent (f a)] : Silent (p >>= f) := ⟨Mute.bind (fun a => (h a).out) u.out⟩
instance {f : α → β} [u : Silent p] : Silent (f <$> p) := ⟨Mute.bind (f := fun a => .ret (f a)) (fun _ => trivial) u.out⟩
instance silent_each : ∀ {n : ℕ} {f : Fin n → Prog Q R α} [∀ i, Silent (f i)], Silent (each n f)
  | 0, _, _ => ⟨trivial⟩
  | _ + 1, _, h => ⟨Mute.bind (fun _ => Mute.bind (f := fun _ => .ret _) (fun _ => trivial) (silent_each (f := fun _ => _)).out) (h 0).out⟩
end
/-- The run m plays p. The last argument of P sums the charges for calls, and b for a draw whose law may be off
by δ b. -/
inductive Sim (δ : ℝ≥0∞) (J : Port Q R) : (α → γ → ℕ → Prop) → Prog Q R α → Run γ → Prop
  | ret {P a y} : P a y 0 → Sim δ J P (.ret a) (.ret y)
  | ask {P x u k k'} : J.call x u → (∀ r w, J.reply x r w → Sim δ J (fun a y g => P a y (g + J.fee x)) (k r) (k' w)) →
      Sim δ J P (.ask x k) (.ask u k')
  | draw {P} {β β' : Type} {l : PMF β} {k k'} (C : PMF (β × β')) (b : ℕ) :
      (∀ s, l.toOuterMeasure s ≤ (C.map Prod.fst).toOuterMeasure s + δ * b) →
      (∀ z ∈ C.support, Sim δ J (fun a y g => P a y (g + b)) (k z.1) (k' z.2)) →
      Sim δ J P (.draw l k) (.draw (C.map Prod.snd) k')
  | alike {P p p' m m'} : Akin p p' → Alike m m' → Sim δ J P p' m' → Sim δ J P p m
/-- From v, the code c plays p, in at most n steps and charges. -/
class Ex (E : Library) (δ : ℝ≥0∞) (J : Port Q R) (v : Val) (p : Prog Q R α) (r : outParam (Rep α)) (c : outParam Code)
    (n : outParam ℕ) : Prop where
  out : Sim δ J (fun a (y : Val × ℕ) g => r a y.1 ∧ y.2 + g ≤ n) p (run E c v)
end Cost
