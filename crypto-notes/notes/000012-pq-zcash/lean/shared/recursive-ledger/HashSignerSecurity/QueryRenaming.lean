import HashSignerSecurity.HiddenSetPerQuery
import HashSignerSecurity.ForgeryProofFrame
import HashSignerSecurity.RomLens
/-! Renaming of queries, with free evaluations answered from the history; restriction lenses. -/
open Finset BigOperators Classical Function
namespace HashSigs.QuantumForgery
variable {Q A Q' A' O Ω : Type} {R' : Reg Q' A'} (g : Q' → Q) (φ : Q' → A → A') (F : Ω → Q → A)
  (free : Hs Q' A' → Q' → Prop) [Nonempty Ω]
def Cons {Q A : Type} (f : Q → A) (θ : Hs Q A) : Prop := ∀ e ∈ θ, e.2 = f e.1
noncomputable def guess (θ : Hs Q A) (q : Q') : A' :=
  φ q (F (Classical.epsilon fun w => Cons (F w) θ) (g q))
noncomputable def elim : Prog R' O → Hs Q' A' → Hs Q A → Prog (R'.map g φ) O
  | .done o, _, _ => .done o
  | .meas n K hK nx, η, θ => .meas n K hK fun i => elim (nx i) η θ
  | .qry p, η, θ => .qry (elim p η θ)
  | .ask q nx, η, θ =>
    if free η q then elim (nx (guess g φ F θ q)) ((q, guess g φ F θ q) :: η) θ
    else .ask (g q) fun a => elim (nx (φ q a)) ((q, φ q a) :: η) ((g q, a) :: θ)
theorem nq_elim (p : Prog R' O) (η θ q) (h : nq p q) : nq (elim g φ F free p η θ) q := by
  induction p generalizing η θ q with
  | done o => trivial
  | meas n K hK nx ih => exact fun i => ih i _ _ _ (h i)
  | qry p ih => obtain ⟨q', e, h⟩ := h; exact ⟨q', e, ih _ _ _ h⟩
  | ask y nx ih =>
    rw [elim]; split_ifs
    · exact ih _ _ _ _ (h _)
    · exact fun a => ih _ _ _ _ (h _)
theorem nc_elim (ev : Q → Prop) (p : Prog R' O) (η θ c)
    (h : ncH (fun η q => ev (g q) ∧ ¬ free η q) p η c) : nc ev (elim g φ F free p η θ) c := by
  induction p generalizing η θ c with
  | done o => trivial
  | meas n K hK nx ih => exact fun i => ih i _ _ _ (h i)
  | qry p ih => exact ih _ _ _ h
  | ask y nx ih =>
    obtain ⟨c', e, h⟩ := h
    rw [elim]
    by_cases k : free η y
    · rw [if_pos k]; simp only [k, not_true, and_false, if_false, add_zero] at e
      exact e ▸ ih _ _ _ _ (h _)
    · rw [if_neg k]; simp only [k, not_false_iff, and_true] at e
      exact ⟨c', e, fun a => ih _ _ _ _ (h _)⟩
def Tied (ev : Q → Prop) (η : Hs Q' A') (θ : Hs Q A) : Prop :=
  ∀ q, ¬ ev q → (asked θ q ↔ ∃ q', asked η q' ∧ g q' = q)
theorem prob_elim (ev : Q → Prop) (h0 : ∀ η q, free η q → ev (g q))
    (h1 : ∀ η q w w', free η q → Cons (fun q => φ q (F w (g q))) η → Cons (fun q => φ q (F w' (g q))) η →
      (∀ y, asked η y → ¬ ev (g y) → F w (g y) = F w' (g y)) → φ q (F w (g q)) = φ q (F w' (g q)))
    (w : Ω) (E' : O → Hs Q' A' → Prop) (E : O → Hs Q A → Prop)
    (hE : ∀ o η θ, Tied g ev η θ → E' o η → E o θ) (p : Prog R' O) (η θ) (ψ : R'.St)
    (i1 : Tied g ev η θ) (i2 : ∀ w', Cons (F w') θ → Cons (fun q => φ q (F w' (g q))) η) (i3 : Cons (F w) θ) :
    prob (fun _ q => φ q (F w (g q))) E' p η ψ ≤
      prob (R := R'.map g φ) (fun _ => F w) E (elim g φ F free p η θ) θ ψ := by
  induction p generalizing η θ ψ with
  | done o => exact mul_le_mul_of_nonneg_right (ind_mono (hE o η θ i1)) (by positivity)
  | meas n K hK nx ih => exact sum_le_sum (s := univ) fun i _ => ih i _ _ (K i ψ) i1 i2 i3
  | qry p ih =>
    have := ih η θ (orc (fun q => φ q (F w (g q))) ψ) i1 i2 i3
    simp only [prob, elim, tot, mass, Pi.zero_apply, zero_mul, sum_const_zero, zero_add] at this ⊢
    exact this
  | ask y nx ih =>
    rw [elim]
    by_cases k : free η y
    · have gs : ∀ w', Cons (F w') θ → guess g φ F θ y = φ y (F w' (g y)) := fun w' c => by
        have c0 := Classical.epsilon_spec (p := fun w => Cons (F w) θ) ⟨w', c⟩
        refine h1 η y _ _ k (i2 _ c0) (i2 _ c) fun z a b => ?_
        obtain ⟨v, m⟩ := (i1 _ b).2 ⟨z, a, rfl⟩
        exact (c0 _ m).symm.trans (c _ m)
      have := ih (guess g φ F θ y) ((y, guess g φ F θ y) :: η) θ ψ (fun q n => by
        rw [i1 q n]
        simp only [asked_cons]
        refine ⟨fun ⟨z, a, b⟩ => ⟨z, .inr a, b⟩, ?_⟩
        rintro ⟨z, rfl | a, b⟩
        · exact absurd (b ▸ h0 _ _ k) n
        · exact ⟨z, a, b⟩) (fun w' c => List.forall_mem_cons.2 ⟨gs w' c, i2 w' c⟩) i3
      rw [if_pos k]
      rw [gs w i3] at this ⊢
      simpa only [prob, tot, Pi.zero_apply, zero_mul, zero_add] using this
    · have := ih (φ y (F w (g y))) ((y, φ y (F w (g y))) :: η) ((g y, F w (g y)) :: θ) ψ (fun q n => by
        simp only [asked_cons, i1 q n]
        constructor
        · rintro (a | ⟨z, a, b⟩)
          · exact ⟨y, .inl rfl, a⟩
          · exact ⟨z, .inr a, b⟩
        · rintro ⟨z, rfl | a, b⟩
          · exact .inl b
          · exact .inr ⟨z, a, b⟩)
        (fun w' c => List.forall_mem_cons.2 ⟨congrArg (φ y) (List.forall_mem_cons.1 c).1,
          i2 w' (List.forall_mem_cons.1 c).2⟩) (List.forall_mem_cons.2 ⟨rfl, i3⟩)
      rw [if_neg k]
      simpa only [prob, tot, Pi.zero_apply, zero_mul, zero_add] using this
end HashSigs.QuantumForgery
namespace HashSigs
/-- Overwrite f on the range of e. -/
noncomputable def put {I J Y : Type} (e : I → J) (f : J → Y) (v : I → Y) : J → Y :=
  ovr (fun i x => e i = x) v f
theorem put_at {I J Y : Type} {e : I → J} (h : Injective e) (f : J → Y) (v : I → Y) (i) :
    put e f v (e i) = v i := ovr_at (Rel := fun i x => e i = x) rfl fun _ k => h k
theorem put_put {I J Y : Type} {e : I → J} (h : Injective e) (f : J → Y) (v : I → Y) :
    put e (put e f v) (fun i => f (e i)) = f := by
  funext x
  by_cases k : ∃ i, e i = x
  · obtain ⟨i, rfl⟩ := k; exact put_at h _ _ i
  · rw [put, ovr_off (not_exists.1 k), put, ovr_off (not_exists.1 k)]
theorem put_congr {I J Y : Type} {e : I → J} (f : J → Y) {v v' : I → Y} {x}
    (h : ∀ i, e i = x → v' i = v i) : put e f v' x = put e f v x :=
  ovr_congr (fun _ => Iff.rfl) h rfl
end HashSigs
