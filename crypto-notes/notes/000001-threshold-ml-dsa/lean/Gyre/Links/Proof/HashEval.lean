import Gyre.Links.Proof.HashGrow
import Common.Tools.Prog
/-! # Code that draws nothing, evaluated on fixed tables -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type}

/-- The answers of the ideal service to calls that change nothing. -/
def peek {π : Primitives} (z : Seeds p.N π) (b : Book p.N π) : (x : Service p.N π) → x.Reply
  | .verify i m s => if i ∈ p.C then ∃ k ∈ b.enrolled i, π.checks k.1 m s else π.checks (z.id i).1 m s ∧ (i, m) ∈ b.signed
  | .decaps l c => if l ∈ p.C then 0 else (uniformKey p.C True z l c).getD (π.opens (z.kem l).2 c)
  | .enrol .. => () | .sign .. => none | .link .. => none
def reads {π : Primitives} (o : Bool) : Service p.N π → Prop | .verify .. => True | .decaps .. => o | _ => False
theorem svc_reads {π : Primitives} (z : Seeds p.N π) (b : Book p.N π) {o} {x : Service p.N π} (h : reads o x) :
    svc z x b = .pure (peek z b x, b) := by
  cases x <;> simp only [reads] at h
  · simp [svc, service, serveWith, peek, fixed, Prog.pure_eq]
  · rename_i l c
    simp only [svc, service, serveWith, peek]
    split_ifs
    · rfl
    · cases uniformKey p.C True z l c <;> rfl
/-- The calls of an oracle that anyone may make. -/
class Open (Z : Type) where ok : Z → Prop
instance {π : Primitives} : Open (In p π) := ⟨fun x => ∀ n i j e, x ≠ .nonce n i j e⟩
instance {π : Primitives} : Open (Links.In p π) := ⟨fun _ => True⟩
/-- The code draws nothing, and calls the oracle, verification and, if `o`, decapsulation. -/
def Calm {π : Primitives} {Z : Type} [Open Z] {V : Z → Type} (o : Bool) : Prog (Service p.N π ⊕ Z) (Two Service.Reply V) α → Prop
  | .ret _ => True | .draw .. => False
  | .ask (.inl x) k => reads o x ∧ ∀ r, Calm o (k r) | .ask (.inr x) k => Open.ok x ∧ ∀ r, Calm o (k r)
namespace Calm
variable {π : Primitives} {Z : Type} [Open Z] {V : Z → Type} {o : Bool}
theorem pure (a : α) : Calm (p := p) (π := π) (V := V) o (Pure.pure a) := trivial
theorem bind {c : Prog (Service p.N π ⊕ Z) (Two Service.Reply V) α} {f : α → Prog _ _ β} (h : Calm o c) (hf : ∀ a, Calm o (f a)) :
    Calm o (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw => exact False.elim h
  | ask x k ih => rcases x with x | x; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem map {c : Prog (Service p.N π ⊕ Z) (Two Service.Reply V) α} (f : α → β) (h : Calm o c) : Calm o (f <$> c) :=
  h.bind fun _ => trivial
theorem each {n : ℕ} {f : Fin n → Prog (Service p.N π ⊕ Z) (Two Service.Reply V) α} (h : ∀ i, Calm o (f i)) : Calm o (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem elim {γ : Type} {a : Option γ} {c : Prog (Service p.N π ⊕ Z) (Two Service.Reply V) α} {f} (h : Calm o c) (hf : ∀ x, Calm o (f x)) :
    Calm o (a.elim c f) := by cases a; exacts [h, hf _]
theorem ite {q : Prop} [Decidable q] {c c' : Prog (Service p.N π ⊕ Z) (Two Service.Reply V) α} (h : Calm o c) (h' : Calm o c') :
    Calm o (if q then c else c') := by split_ifs <;> assumption
theorem foldlM {γ : Type} {f : α → γ → Prog (Service p.N π ⊕ Z) (Two Service.Reply V) α} (h : ∀ a x, Calm o (f a x)) (l : List γ) (a : α) :
    Calm o (l.foldlM f a) := by
  induction l generalizing a with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact (h a x).bind ih
theorem mapM {γ : Type} {f : γ → Prog (Service p.N π ⊕ Z) (Two Service.Reply V) α} (h : ∀ x, Calm o (f x)) (l : List γ) :
    Calm o (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => trivial
theorem weak {c : Prog (Service p.N π ⊕ Z) (Two Service.Reply V) α} (h : Calm false c) : Calm true c := by
  induction c with
  | ret a => trivial
  | draw => exact False.elim h
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨by cases x <;> simp_all [reads, Calm], fun r => ih r (h.2 r)⟩
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Calm

variable {π : Primitives} [Inhabited π.kem.CT] (g : Tables p π) (z z' : Seeds p.N π)
/-- The result and the record after code with digests. -/
def ev (b : Book p.N π) : Code p π α → Rec p π → α × Rec p π
  | .ret a, r => (a, r)
  | .draw l k, r => ev b (k l.support_nonempty.some) r
  | .ask (.inl x) k, r => ev b (k (peek z b x)) r
  | .ask (.inr x) k, r => ev b (k (val g (r.1.before x) x)) (r.next g x)
/-- The result of code below. -/
def evR (b : Book p.N π.bare) : Links.Code p π.bare α → α
  | .ret a => a
  | .draw l k => evR b (k l.support_nonempty.some)
  | .ask (.inl x) k => evR b (k (peek (lower z) b x))
  | .ask (.inr x) k => evR b (k (g.1 x))
abbrev law1 (c : Code p π α) (u : Book p.N π × Rec p π) := lawWith (host1 g z) c u
abbrev lawR (c : Links.Code p π.bare α) (b : Book p.N π.bare) := lawWith (fixedly g.1 (svc (lower z))) c b
variable {g z z'}
theorem law1_calm {o} {c : Code p π α} (h : Calm o c) (b r) : law1 g z c (b, r) = .pure ((ev g z b c r).1, b, (ev g z b c r).2) := by
  induction c generalizing r with
  | ret a => rfl
  | draw => exact False.elim h
  | ask x k ih =>
    rcases x with x | x
    · simp only [law1, lawWith, host1, svc_reads z b h.1, PMF.pure_map, PMF.pure_bind]; exact ih _ (h.2 _) r
    · simp only [law1, lawWith, host1, PMF.pure_bind]; exact ih _ (h.2 _) _
theorem lawR_calm {o} {c : Links.Code p π.bare α} (h : Calm o c) (b) : lawR g z c b = .pure (evR g z b c, b) := by
  induction c with
  | ret a => rfl
  | draw => exact False.elim h
  | ask x k ih =>
    rcases x with x | x
    · simp only [lawR, lawWith, fixedly, svc_reads (lower z) b h.1, PMF.pure_bind]; exact ih _ (h.2 _)
    · simp only [lawR, lawWith, fixedly, PMF.pure_bind]; exact ih _ (h.2 _)
section Rules
variable (b : Book p.N π) (b₀ : Book p.N π.bare)
@[simp] theorem ev_pure (a : α) (r) : ev g z b (pure a) r = (a, r) := rfl
@[simp] theorem ev_bind (c : Code p π α) (f : α → Code p π β) (r) : ev g z b (c >>= f) r = ev g z b (f (ev g z b c r).1) (ev g z b c r).2 := by
  induction c generalizing r with
  | ret a => rfl
  | draw l k ih => exact ih _ r
  | ask x k ih => rcases x with x | x <;> exact ih _ _
@[simp] theorem ev_map (f : α → β) (c : Code p π α) (r) : ev g z b (f <$> c) r = (f (ev g z b c r).1, (ev g z b c r).2) :=
  ev_bind b c (fun a => pure (f a)) r
theorem ev_ask (x : In p π) (r) : ev g z b (ask x) r = (val g (r.1.before x) x, r.next g x) := rfl
@[simp] theorem ev_use (x : Service p.N π) (r) : ev g z b (use x) r = (peek z b x, r) := rfl
@[simp] theorem ev_hash (x : Node p π) (r) : ev g z b (hash x) r = (g.2 (.hash x), r.next g (.hash x)) := rfl
theorem ev_quiet {r : Rec p π} (h : r.1.entries.length < 2 ^ 300) {x : In p π} (q : x.loud = false) :
    ev g z b (ask x) r = (val g r.1 x, r) := by
  rw [ev_ask, next_quiet h q]; cases x <;> first | rfl | simp [In.loud] at q
theorem ev_each {n : ℕ} {f : Fin n → Code p π α} {r} {v : Fin n → α} (h : ∀ i, ev g z b (f i) r = (v i, r)) :
    ev g z b (each n f) r = (v, r) := by
  induction n with
  | zero => exact Prod.ext (funext fun i => i.elim0) rfl
  | succ n ih =>
    rw [each_succ]; simp only [ev_bind, h 0, ih (v := fun i => v i.succ) fun i => h i.succ, ev_pure]
    exact Prod.ext (Fin.cons_self_tail v) rfl
@[simp] theorem evR_pure (a : α) : evR g z b₀ (pure a) = a := rfl
@[simp] theorem evR_bind (c : Links.Code p π.bare α) (f : α → Links.Code p π.bare β) : evR g z b₀ (c >>= f) = evR g z b₀ (f (evR g z b₀ c)) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask x k ih => rcases x with x | x <;> exact ih _
@[simp] theorem evR_map (f : α → β) (c : Links.Code p π.bare α) : evR g z b₀ (f <$> c) = f (evR g z b₀ c) :=
  evR_bind b₀ c fun a => pure (f a)
@[simp] theorem evR_ask (x : Links.In p π.bare) : evR g z b₀ (Links.ask x) = g.1 x := rfl
@[simp] theorem evR_use (x : Service p.N π.bare) : evR g z b₀ (Links.use x) = peek (lower z) b₀ x := rfl
@[simp] theorem evR_each {n : ℕ} (f : Fin n → Links.Code p π.bare α) : evR g z b₀ (each n f) = fun i => evR g z b₀ (f i) := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih => rw [each_succ]; simp only [evR_bind, ih, evR_pure]; exact Fin.cons_self_tail fun i => evR g z b₀ (f i)
/-- Along any code the record grows, and it is bad or good. -/
theorem ev_good (hK : Keeps) (c : Code p π α) {r : Rec p π} :
    Grows r.1 (ev g z b c r).2.1 ∧ (∀ y ∈ r.2.log, y ∈ (ev g z b c r).2.2.log) ∧ (r.2.bad → (ev g z b c r).2.2.bad) ∧
      (Good g r → ¬ (ev g z b c r).2.2.bad → Good g (ev g z b c r).2) := by
  induction c generalizing r with
  | ret a => exact ⟨.refl _, fun _ h => h, id, fun h _ => h⟩
  | draw l k ih => exact ih _
  | ask x k ih =>
    rcases x with x | x
    · exact ih _
    · obtain ⟨a, l, b', c'⟩ := ih (val g (r.1.before x) x) (r := r.next g x)
      exact ⟨(next_grows hK r x).trans a, fun y h => l y (next_log hK r x y h), fun h => b' (next_bad hK r x h),
        fun h nb => c' (next_good hK h x fun hb => nb (b' hb)) nb⟩
/-- A loop whose steps leave facts that last. -/
theorem ev_each_post (hK : Keeps) {n : ℕ} {f : Fin n → Code p π α} {P : Fin n → α → Rec p π → Prop} {I : Rec p π → Prop}
    (hI : ∀ r r', I r → Grows r.1 r'.1 → (∀ y ∈ r.2.log, y ∈ r'.2.log) → I r')
    (hP : ∀ i a r r', P i a r → Grows r.1 r'.1 → (∀ y ∈ r.2.log, y ∈ r'.2.log) → P i a r')
    (h : ∀ i r, Good g r → I r → ¬ (ev g z b (f i) r).2.2.bad → P i (ev g z b (f i) r).1 (ev g z b (f i) r).2)
    {r} (hr : Good g r) (hi : I r) (nb : ¬ (ev g z b (each n f) r).2.2.bad) :
    ∀ i, P i ((ev g z b (each n f) r).1 i) (ev g z b (each n f) r).2 := by
  induction n generalizing r with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    rw [each_succ] at nb ⊢
    simp only [ev_bind, ev_pure] at nb ⊢
    obtain ⟨a₁, l₁, -, c₁⟩ := ev_good (g := g) (z := z) b hK (f 0) (r := r)
    obtain ⟨a₂, l₂, b₂, -⟩ := ev_good (g := g) (z := z) b hK (each n fun i => f i.succ) (r := (ev g z b (f 0) r).2)
    have n₁ := fun hb => nb (b₂ hb)
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hP _ _ _ _ (h 0 r hr hi n₁) a₂ l₂
    · exact ih (P := fun i => P i.succ) (fun i => hP i.succ) (fun i => h i.succ) (c₁ hr n₁) (hI _ _ hi a₁ l₁) nb i
end Rules
end Gyre.Links.Hashed
