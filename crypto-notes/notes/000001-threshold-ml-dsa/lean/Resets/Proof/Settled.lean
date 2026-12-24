import Resets.Statement.Guarded
import Common.Tools.Coupled
import Common.Tools.OracleTable
/-! # Programs whose calls were all answered before, and runs that may go bad -/
noncomputable section
namespace Resets
open Classical Function Common
open scoped ENNReal
variable {O α β σ σ' : Type} {RO : O → Type}

/-- Each call on the program's path has a settled answer in the state, and the path ends in the value. -/
def Settled (h : (x : O) → σ → PMF (RO x × σ)) (s : σ) : Prog O RO α → α → Prop
  | .ret a, b => a = b
  | .draw .., _ => False
  | .ask x k, b => ∃ v, h x s = .pure (v, s) ∧ Settled h s (k v) b
variable {h : (x : O) → σ → PMF (RO x × σ)}
theorem Settled.law {s : σ} {p : Prog O RO α} {a : α} (e : Settled h s p a) : lawWith h p s = .pure (a, s) := by
  induction p with
  | ret b => exact congrArg (fun b => PMF.pure (b, s)) e
  | draw => exact e.elim
  | ask x k ih => obtain ⟨v, e1, e2⟩ := e; simp only [lawWith, e1, PMF.pure_bind]; exact ih v e2
/-- Settled answers of `s` stay settled in `s'`. -/
def Keeps (h : (x : O) → σ → PMF (RO x × σ)) (s s' : σ) : Prop := ∀ y v, h y s = .pure (v, s) → h y s' = .pure (v, s')
theorem Keeps.refl (s : σ) : Keeps h s s := fun _ _ e => e
theorem Settled.mono {s s' : σ} (k : Keeps h s s') {p : Prog O RO α} {a : α} (e : Settled h s p a) : Settled h s' p a := by
  induction p with
  | ret b => exact e
  | draw => exact e.elim
  | ask x f ih => obtain ⟨v, e1, e2⟩ := e; exact ⟨v, k x v e1, ih v e2⟩
variable {E : Env O RO}
theorem Repeats.keeps (R : Repeats E) (p : Prog O RO α) (s : E.σ) :
    ∀ r ∈ (lawWith E.answer p s).support, Keeps E.answer s r.2 :=
  lawWith_inv (Inv := Keeps E.answer s) (fun x t ht r hr y v e => (R x t r hr).2 y v (ht y v e)) p (Keeps.refl s)
theorem Repeats.settled (R : Repeats E) {p : Prog O RO α} (n : NoDraw p) (s : E.σ) :
    ∀ r ∈ (lawWith E.answer p s).support, Settled E.answer r.2 p r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; simp only [lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
  | draw => exact n.elim
  | ask x k ih =>
    intro r hr
    simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    exact ⟨u.1, R.keeps _ _ r hr x u.1 (R x s u hu).1, ih u.1 (n u.1) u.2 r hr⟩

/-- Each value of the first law is related to every value. -/
theorem coupled_of_support {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (e : ∀ a ∈ p.support, ∀ b, Rel a b) :
    Coupled Rel 1 0 p p' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  exact mean_le p fun a ha => le_mean p' fun b _ => hF a b (e a ha b)
/-- Two maps of one law. -/
theorem coupled_maps {γ : Type} {Rel : α → β → Prop} (p : PMF γ) (f : γ → α) (g : γ → β)
    (e : ∀ c ∈ p.support, Rel (f c) (g c)) : Coupled Rel 1 0 (p.map f) (p.map g) := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_map, mean_map]
  exact mean_mono p fun c hc => hF _ _ (e c hc)
/-- Two hosts that agree until the first goes bad. -/
theorem coupled_run {Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')}
    {Inv : σ → σ' → Prop} {Bad : σ → Prop}
    (agree : ∀ x s t, Inv s t → Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r.2) 1 0 (h x s) (h' x t))
    (stay : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (p : Prog Q R α) {s : σ} {t : σ'} (hs : Inv s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inl ⟨rfl, hs⟩)
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r.2)
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b hs
    simpa [lawWith] using this
  | ask x k ih =>
    have := (agree x s t hs).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2 ∨ Bad r.2)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with ⟨e1, e2⟩ | b
        · have := ih r.1 e2; rwa [e1] at this ⊢
        · exact coupled_of_support _ fun a ha _ => .inr (lawWith_inv (Inv := Bad) stay _ b a ha)
    simpa [lawWith] using this

theorem repeats_fixed (g : (x : O) → RO x) : Repeats (Env.fixed g) := fun x s r hr => by
  obtain rfl : r = (g x, ()) := (PMF.mem_support_pure_iff _ _).1 hr
  exact ⟨rfl, fun _ _ e => e⟩
theorem repeats_random (ν : (x : O) → PMF (RO x)) : Repeats (Env.random ν) := fun x (T : Tab RO) (r : RO x × Tab RO) hr => by
  obtain ⟨e1, e2⟩ := mem_ro ν hr
  have has : r.2 x = some r.1 := by rw [e1, update_self]
  refine ⟨ro_some ν has, fun y v (e : ro ν y T = PMF.pure (v, T)) => ro_some ν ?_⟩
  have : (v, T) ∈ (ro ν y T).support := by rw [e]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  have e' : T y = some v := (congrFun (mem_ro ν this).1 y).trans (update_self ..)
  by_cases c : y = x
  · subst c; rw [has, e2 v e']
  · rw [e1, update_of_ne c, e']
end Resets
