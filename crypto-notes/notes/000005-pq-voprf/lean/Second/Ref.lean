import Aeneas
/-! The relation between the two translations, and the proof rules that Second/Tactic.lean applies. -/
open Aeneas Aeneas.Std Result ControlFlow

namespace Second

/-- Whenever a returns v, b returns some w related to v. -/
def Ref {α β : Type} (R : α → β → Prop) (a : Result α) (b : Result β) : Prop :=
  ∀ v, a = ok v → ∃ w, b = ok w ∧ R v w

/-- The statement proved for each function: whatever Aeneas's translation returns, the second one returns. -/
def Agree {α : Type} (aeneas second : Result α) : Prop := ∀ v, aeneas = ok v → second = ok v

theorem agree {α} {a b : Result α} (h : Ref (fun v w => v = w) a b) : Agree a b := fun v hv => by
  obtain ⟨w, hw, rfl⟩ := h v hv; exact hw

variable {α β γ δ : Type} {R : α → β → Prop}

theorem bind_eq_ok {m : Result γ} {k : γ → Result α} {v} (h : m >>= k = ok v) : ∃ x, m = ok x ∧ k x = ok v := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis i c => simp at h
  | div => simp at h

theorem ret {v w} (h : R v w) : Ref R (ok v) (ok w) := fun _ hv => ⟨w, rfl, by cases Result.ok_injective hv; exact h⟩
theorem failL {e b} : Ref R (fail e) b := fun _ hv => by simp at hv
theorem failBindL {e} {k : γ → Result α} {b} : Ref R (fail e >>= k) b := fun _ hv => by simp at hv
theorem tailL {a b} (h : Ref R (a >>= ok) b) : Ref R a b := by
  have : a >>= ok = a := bind_pure a
  rwa [this] at h
theorem tailR {a b} (h : Ref R a (b >>= ok)) : Ref R a b := by
  have : b >>= ok = b := bind_pure b
  rwa [this] at h
theorem okL {x : γ} {k b} (h : Ref R (k x) b) : Ref R (ok x >>= k) b := by simpa using h
theorem assocL {m : Result γ} {f : γ → Result δ} {k b} (h : Ref R (m >>= fun x => f x >>= k) b) : Ref R (m >>= f >>= k) b := by
  simpa using h
theorem assocR {m : Result γ} {f : γ → Result δ} {k a} (h : Ref R a (m >>= fun x => f x >>= k)) : Ref R a (m >>= f >>= k) := by
  simpa using h
theorem bindL {m : Result γ} {k b} (h : ∀ x, m = ok x → Ref R (k x) b) : Ref R (m >>= k) b := fun v hv => by
  obtain ⟨x, hx, hk⟩ := bind_eq_ok hv; exact h x hx v hk
theorem bindR {m : Result γ} {x k a} (hm : m = ok x) (h : Ref R a (k x)) : Ref R a (m >>= k) := by simpa [hm] using h
theorem iteL {c} [Decidable c] {x y : Result γ} {k b} (hp : c → Ref R (x >>= k) b) (hn : ¬c → Ref R (y >>= k) b) :
    Ref R ((if c then x else y) >>= k) b := by split <;> simp_all
theorem posL {c} [Decidable c] {x y : Result γ} {k b} (hc : c) (h : Ref R (x >>= k) b) :
    Ref R ((if c then x else y) >>= k) b := by simpa [hc] using h
theorem negL {c} [Decidable c] {x y : Result γ} {k b} (hc : ¬c) (h : Ref R (y >>= k) b) :
    Ref R ((if c then x else y) >>= k) b := by simpa [hc] using h
theorem posR {c} [Decidable c] {x y : Result γ} {k a} (hc : c) (h : Ref R a (x >>= k)) :
    Ref R a ((if c then x else y) >>= k) := by simpa [hc] using h
theorem negR {c} [Decidable c] {x y : Result γ} {k a} (hc : ¬c) (h : Ref R a (y >>= k)) :
    Ref R a ((if c then x else y) >>= k) := by simpa [hc] using h
theorem split (c : Prop) {a b} (hp : c → Ref R a b) (hn : ¬c → Ref R a b) : Ref R a b := by
  by_cases h : c <;> simp_all
theorem congrL {a a' b} (e : a = a') (h : Ref R a' b) : Ref R a b := e ▸ h
theorem congrR {a b b'} (e : b = b') (h : Ref R a b') : Ref R a b := e ▸ h

/-- Both sides meet again after m and n: the result of m is g of the result of n. -/
theorem join {m : Result γ} {n : Result δ} {k l} (g : δ → γ) (h : Ref (fun v w => v = g w) m n)
    (hk : ∀ w, Ref R (k (g w)) (l w)) : Ref R (m >>= k) (n >>= l) := fun v hv => by
  obtain ⟨x, hx, hkx⟩ := bind_eq_ok hv
  obtain ⟨w, hw, rfl⟩ := h x hx
  simpa [hw] using hk w v hkx

/-- The same, with the rest checked at each place where m and n end. -/
theorem inline {m : Result γ} {n : Result δ} {k l} (h : Ref (fun v w => Ref R (k v) (l w)) m n) :
    Ref R (m >>= k) (n >>= l) := fun v hv => by
  obtain ⟨x, hx, hkx⟩ := bind_eq_ok hv
  obtain ⟨w, hw, h⟩ := h x hx
  simpa [hw] using h v hkx

def Step {σ τ : Type} (f : τ → σ) (R : α → β → Prop) : ControlFlow σ α → ControlFlow τ β → Prop
  | cont a, cont b => a = f b
  | done a, done b => R a b
  | _, _ => False

theorem stepCont {σ τ : Type} {f : τ → σ} {a b} (h : a = f b) : Step f R (cont a) (cont b) := h
theorem stepDone {σ τ : Type} {f : τ → σ} {a b} (h : R a b) : Step f R (done a) (done b) := h

open Lean.Order Aeneas.Data.Coinductive in
unseal Result in
theorem admissible_ok (P : α → Prop) : admissible fun x : Result α => ∀ v, x = ok v → P v := by
  intro c hc h v hv
  by_cases hm : c (ok v)
  · exact h _ hm v rfl
  · have : CCPO.csup hc ⊑ (div : Result α) := csup_le hc fun y hy => by
      have := le_csup hc hy
      rw [hv] at this
      have := (ITree.le_unfold (E := RustEffect) y (ok v)).mp this
      rcases this with rfl | ⟨r, rfl, e⟩ | ⟨i, _, _, _, e, _⟩
      · exact PartialOrder.rel_refl
      · cases Result.ok_injective e; exact absurd hy hm
      · exact absurd e ok_not_vis
    rw [hv] at this
    exact absurd (ITree.le_div_is_div (E := RustEffect) _ this) ok_not_div

open Lean.Order in
theorem loops {σ τ : Type} (f : τ → σ) {p : σ → Result (ControlFlow σ α)} {q : τ → Result (ControlFlow τ β)} {s t}
    (hs : s = f t) (h : ∀ t, Ref (Step f R) (p (f t)) (q t)) : Ref R (loop p s) (loop q t) := by
  subst hs
  suffices H : ∀ s v, loop p s = ok v → ∀ t, s = f t → ∃ w, loop q t = ok w ∧ R v w from fun v hv => H _ v hv t rfl
  generalize hL : loop q = L
  delta loop
  refine fix_induct _ (fun (k : σ → Result α) => ∀ s v, k s = ok v → ∀ t, s = f t → ∃ w, L t = ok w ∧ R v w) ?_ ?_
  · exact admissible_pi_apply _ (fun s => admissible_ok _)
  · intro k ih s v hv t ht
    subst ht hL
    obtain ⟨r, hr, hk⟩ := bind_eq_ok (m := p (f t)) hv
    obtain ⟨r', hr', hs⟩ := h t r hr
    rw [loop.eq_def, hr']
    cases r <;> cases r'
    · simpa using ih _ v hk _ hs
    · exact hs.elim
    · exact hs.elim
    · cases Result.ok_injective hk; exact ⟨_, by simp, hs⟩

end Second
