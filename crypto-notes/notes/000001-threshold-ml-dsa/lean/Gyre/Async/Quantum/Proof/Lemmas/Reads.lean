import Mathlib
namespace Quantum
open Classical Function
variable {ι : Type} {X : ι → Type} {α : Type} {β γ δ : Sort _}

def Rd {β : Sort _} : ℕ → (((i : ι) → X i) → β) → Prop
  | 0, f => ∀ τ τ', f τ = f τ'
  | n + 1, f => (∀ τ τ', f τ = f τ') ∨ ∃ i, ∀ a, Rd n fun τ => f (update τ i a)

namespace Rd
variable {n m : ℕ}
theorem of_all {f : ((i : ι) → X i) → β} (h : ∀ τ τ', f τ = f τ') : Rd n f := by
  cases n
  exacts [h, .inl h]
theorem const (b : β) : Rd n fun _ : (i : ι) → X i => b := of_all fun _ _ => rfl
theorem succ : ∀ {n} {f : ((i : ι) → X i) → β}, Rd n f → Rd (n + 1) f
  | 0, _, h => .inl h
  | _ + 1, _, h => h.imp id fun ⟨i, h⟩ => ⟨i, fun a => succ (h a)⟩
theorem mono {f : ((i : ι) → X i) → β} (h : Rd n f) (l : n ≤ m) : Rd m f := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.succ
theorem read (i : ι) : Rd 1 fun τ : (i : ι) → X i => τ i := .inr ⟨i, fun a _ _ => by simp⟩
theorem factor : ∀ {n} {a : ((i : ι) → X i) → β} {f : ((i : ι) → X i) → γ}, Rd n a → (∀ τ τ', a τ = a τ' → f τ = f τ') → Rd n f
  | 0, _, _, h, e => fun τ τ' => e _ _ (h τ τ')
  | _ + 1, _, _, h, e => h.imp (fun h τ τ' => e _ _ (h τ τ')) fun ⟨i, h⟩ => ⟨i, fun v => factor (h v) fun _ _ => e _ _⟩
theorem comp {a : ((i : ι) → X i) → β} (g : β → γ) (h : Rd n a) : Rd n fun τ => g (a τ) :=
  h.factor fun _ _ e => congrArg g e
theorem put : ∀ {n} {f : ((i : ι) → X i) → β}, Rd n f → ∀ j b, Rd n fun τ => f (update τ j b)
  | 0, _, h, _, _ => fun _ _ => h _ _
  | n + 1, f, h, j, b => by
    rcases h with h | ⟨i, h⟩
    · exact .inl fun _ _ => h _ _
    by_cases e : i = j
    · subst e; exact (h b).succ
    · exact .inr ⟨i, fun a => by simpa only [update_comm e] using put (h a) j b⟩
theorem app : ∀ {n} {a : ((i : ι) → X i) → β} (f : ((i : ι) → X i) → β → γ), Rd n a →
    (∀ τ₀, Rd m fun τ => f τ (a τ₀)) → Rd (n + m) fun τ => f τ (a τ)
  | n, a, f, h, k => by
    have flat (h : ∀ τ τ', a τ = a τ') : Rd (n + m) fun τ => f τ (a τ) := by
      by_cases e : Nonempty ((i : ι) → X i)
      · obtain ⟨t⟩ := e
        simpa only [fun τ => h τ t] using (k t).mono (Nat.le_add_left _ _)
      · exact of_all fun τ => absurd ⟨τ⟩ e
    match n, h with
    | 0, h => exact flat h
    | n + 1, .inl h => exact flat h
    | n + 1, .inr ⟨i, h⟩ =>
      rw [Nat.add_right_comm]
      exact .inr ⟨i, fun v => app (fun τ => f (update τ i v)) (h v) fun τ₀ => (k _).put i v⟩
theorem given {a : ((i : ι) → X i) → β} {f : ((i : ι) → X i) → γ} (g : ((i : ι) → X i) → ((i : ι) → X i) → γ) (ha : Rd n a)
    (hg : ∀ t₀, Rd m (g t₀)) (e : ∀ t t₀, a t = a t₀ → f t = g t₀ t) : Rd (n + m) f := by
  have := app (fun t x => if h : ∃ t₀, a t₀ = x then g (choose h) t else f t) ha fun t₀ => by
    simp only [dif_pos (⟨t₀, rfl⟩ : ∃ t, a t = a t₀)]; exact hg _
  refine (funext fun t => ?_ : _ = f) ▸ this
  have h : ∃ t₀, a t₀ = a t := ⟨t, rfl⟩
  rw [dif_pos h]; exact (e t _ (choose_spec h).symm).symm
theorem comp₂ {a : ((i : ι) → X i) → β} {b : ((i : ι) → X i) → γ} (g : β → γ → δ) (ha : Rd n a) (hb : Rd m b) :
    Rd (n + m) fun τ => g (a τ) (b τ) := app (fun τ x => g x (b τ)) ha fun _ => hb.comp _
theorem pair {β γ : Type _} {a : ((i : ι) → X i) → β} {b : ((i : ι) → X i) → γ} (ha : Rd n a) (hb : Rd m b) :
    Rd (n + m) fun τ => (a τ, b τ) := comp₂ Prod.mk ha hb
theorem map {β : Type _} {f : ((i : ι) → X i) → α → β} {L : List α} {k : ℕ} (h : ∀ a ∈ L, Rd n fun τ => f τ a) (l : L.length ≤ k) :
    Rd (k * n) fun τ => L.map (f τ) := by
  refine mono (n := L.length * n) ?_ (Nat.mul_le_mul_right _ l)
  clear l
  induction L with
  | nil => exact const _
  | cons a L ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact comp₂ List.cons (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
theorem list {β : Type _} {f : ((i : ι) → X i) → α → β} {L : List α} {k : ℕ} {g : ((i : ι) → X i) → γ}
    (h : ∀ a ∈ L, Rd n fun τ => f τ a) (l : L.length ≤ k) (e : ∀ τ τ', (∀ a ∈ L, f τ a = f τ' a) → g τ = g τ') : Rd (k * n) g :=
  (map h l).factor fun τ τ' u => e τ τ' (List.map_inj_left.1 u)
theorem pi {k : ℕ} {β : Type _} {f : ((i : ι) → X i) → Fin k → β} (h : ∀ a, Rd n fun τ => f τ a) : Rd (k * n) f :=
  list (L := List.finRange k) (fun a _ => h a) (by simp) fun _ _ e => funext fun a => e a (List.mem_finRange a)
theorem bind₀ {α β : Type _} {o : Option α} {g : ((i : ι) → X i) → α → Option β}
    (h : ∀ y, o = some y → Rd m fun τ => g τ y) : Rd m fun τ => o.bind (g τ) := by
  cases o with
  | none => exact const _
  | some y => exact h y rfl
theorem cond {b : ((i : ι) → X i) → Bool} {x y : ((i : ι) → X i) → β} (hb : Rd n b) (hx : Rd m x) (hy : Rd m y) :
    Rd (n + m) fun τ => if b τ = true then x τ else y τ := by
  refine app (fun τ (v : Bool) => if v = true then x τ else y τ) hb fun τ₀ => ?_
  cases b τ₀
  exacts [by simpa using hy, by simpa using hx]
theorem ite {p : Prop} [Decidable p] {x y : ((i : ι) → X i) → β} (hx : p → Rd n x) (hy : ¬ p → Rd n y) :
    Rd n fun τ => if p then x τ else y τ := by
  by_cases e : p
  exacts [by simpa [e] using hx e, by simpa [e] using hy e]
theorem along {ι' : Type} {X' : ι' → Type} {φ : ((i : ι') → X' i) → (i : ι) → X i} (hφ : ∀ i, Rd 1 fun g => φ g i) :
    ∀ {n} {f : ((i : ι) → X i) → β}, Rd n f → Rd n fun g => f (φ g)
  | 0, _, h => fun _ _ => h _ _
  | n + 1, f, h => by
    rcases h with h | ⟨i, h⟩
    · exact .inl fun _ _ => h _ _
    have := app (a := fun g => φ g i) (fun g v => f (update (φ g) i v)) (hφ i) fun g₀ => along hφ (h (φ g₀ i))
    simpa only [update_eq_self, Nat.add_comm 1] using this
theorem whole {L : List ι} (hL : ∀ i, i ∈ L) (f : ((i : ι) → X i) → β) : Rd L.length f := by
  have := list (L := L) (f := fun τ i => (⟨i, τ i⟩ : (i : ι) × X i)) (g := f) (fun i _ => (read i).comp _) le_rfl
    fun τ τ' e => congrArg f (funext fun i => eq_of_heq (Sigma.mk.inj (e i (hL i))).2)
  simpa using this
end Rd
end Quantum
