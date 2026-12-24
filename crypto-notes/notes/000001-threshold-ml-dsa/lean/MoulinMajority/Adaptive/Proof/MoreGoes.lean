import Common.Hops.Statement.Layers
import Common.Tools.Prog
/-! # Runs of machines that draw nothing, call by call -/
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Function Common
variable {C Q κ σ β γ : Type} {A : C → Type} {R : Q → Type}

/-- The calls of a run, each with its answer and the next state of the host. -/
abbrev Talk (A : C → Type) (κ : Type) := List (Σ c, A c × κ)
/-- The program makes the calls τ and returns b, while the host B goes from l to l'. -/
inductive Goes (B : (c : C) → κ → PMF (A c × κ)) : Prog C A β → κ → Talk A κ → β → κ → Prop
  | ret (b l) : Goes B (.ret b) l [] b l
  | ask {c k l a l₁ τ b l'} : (a, l₁) ∈ (B c l).support → Goes B (k a) l₁ τ b l' → Goes B (.ask c k) l (⟨c, a, l₁⟩ :: τ) b l'
variable {B : (c : C) → κ → PMF (A c × κ)} {l l' l₁ : κ} {τ : Talk A κ} {p : Prog C A β} {a b : β}

theorem goes_ret : Goes B (.ret a) l τ b l' ↔ τ = [] ∧ b = a ∧ l' = l :=
  ⟨fun h => by cases h; exact ⟨rfl, rfl, rfl⟩, fun ⟨h, h', h''⟩ => by subst h h' h''; exact .ret _ _⟩
theorem goes_pure : Goes B (pure a : Prog C A β) l τ b l' ↔ τ = [] ∧ b = a ∧ l' = l := goes_ret
theorem Goes.bind {f : β → Prog C A γ} {τ' c} (h : Goes B p l τ a l₁) (h' : Goes B (f a) l₁ τ' c l') : Goes B (p >>= f) l (τ ++ τ') c l' := by
  induction h with
  | ret => exact h'
  | ask m _ ih => exact .ask m (ih h')
theorem goes_bind {f : β → Prog C A γ} {c} : Goes B (p >>= f) l τ c l' ↔
    ∃ τ₁ τ₂ a l₁, τ = τ₁ ++ τ₂ ∧ Goes B p l τ₁ a l₁ ∧ Goes B (f a) l₁ τ₂ c l' := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, _, e, h, h'⟩ => e ▸ h.bind h'⟩
  induction p generalizing l τ with
  | ret a => exact ⟨[], τ, a, l, rfl, .ret _ _, h⟩
  | draw => cases h
  | ask x k ih =>
    cases h with
    | ask m h =>
      obtain ⟨τ₁, τ₂, a, l₁, e, h₁, h₂⟩ := ih _ h
      exact ⟨_ :: τ₁, τ₂, a, l₁, by rw [e]; rfl, .ask m h₁, h₂⟩
theorem goes_map {f : β → γ} {c} : Goes B (f <$> p) l τ c l' ↔ ∃ a, Goes B p l τ a l' ∧ c = f a := by
  show Goes B (p >>= fun a => pure (f a)) l τ c l' ↔ _
  rw [goes_bind]
  constructor
  · rintro ⟨τ₁, τ₂, a, l₁, e, h, h'⟩
    obtain ⟨rfl, rfl, rfl⟩ := goes_pure.1 h'
    exact ⟨a, by simpa [e] using h, rfl⟩
  · rintro ⟨a, h, rfl⟩
    exact ⟨τ, [], a, l', by simp, h, .ret _ _⟩
theorem Goes.map (f : β → γ) (h : Goes B p l τ a l') : Goes B (f <$> p) l τ (f a) l' := goes_map.2 ⟨a, h, rfl⟩
theorem goes_call {c : C} {a : A c} : Goes B (call c) l τ a l' ↔ τ = [⟨c, a, l'⟩] ∧ (a, l') ∈ (B c l).support := by
  constructor
  · intro h
    cases h with
    | ask m h => cases h; exact ⟨rfl, m⟩
  · rintro ⟨rfl, m⟩; exact .ask m (.ret _ _)
theorem Goes.unique {b' l''} (h : Goes B p l τ b l') (h' : Goes B p l τ b' l'') : b' = b ∧ l'' = l' := by
  induction h with
  | ret => cases h'; exact ⟨rfl, rfl⟩
  | ask _ _ ih => cases h' with | ask _ h' => exact ih h'
theorem Goes.mem (h : Goes B p l τ b l') : (b, l') ∈ (lawWith B p l).support := by
  induction h with
  | ret => simp [lawWith]
  | ask m _ ih => simp only [lawWith, PMF.mem_support_bind_iff]; exact ⟨_, m, ih⟩

/-- A machine answers moves by programs that call a host. -/
abbrev Machine (R : Q → Type) (A : C → Type) (σ : Type) := (x : Q) → σ → Prog C A (R x × σ)
/-- Moves with their replies and calls. -/
abbrev Story (R : Q → Type) (A : C → Type) (κ : Type) := List (Σ x, R x × Talk A κ)
/-- The machine M goes from one state to another along a story. -/
inductive Runs (B : (c : C) → κ → PMF (A c × κ)) (M : Machine R A σ) : σ × κ → Story R A κ → σ × κ → Prop
  | nil (z) : Runs B M z [] z
  | cons {z x r τ s l H z'} : Goes B (M x z.1) z.2 τ (r, s) l → Runs B M (s, l) H z' → Runs B M z (⟨x, r, τ⟩ :: H) z'
/-- The machine beside its host. -/
def beside (B : (c : C) → κ → PMF (A c × κ)) (M : Machine R A σ) (x : Q) (z : σ × κ) : PMF (R x × σ × κ) :=
  (lawWith B (M x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
variable {M : Machine R A σ} {z z' z'' : σ × κ} {H : Story R A κ}
theorem Runs.snoc {x r s} (h : Runs B M z H z') (h' : Goes B (M x z'.1) z'.2 τ (r, s) l) : Runs B M z (H ++ [⟨x, r, τ⟩]) (s, l) := by
  induction h with
  | nil => exact .cons h' (.nil _)
  | cons g _ ih => exact .cons g (ih h')
theorem Runs.unique (h : Runs B M z H z') (h' : Runs B M z H z'') : z'' = z' := by
  induction h with
  | nil => cases h'; rfl
  | cons g _ ih =>
    cases h' with
    | cons g' h' =>
      obtain ⟨e, rfl⟩ := g.unique g'
      cases e; exact ih h'
/-- An invariant of single moves holds along a run. -/
theorem Runs.keeps {I : σ × κ → Prop} (h : Runs B M z H z') (step : ∀ e ∈ H, ∀ z s l, I z → Goes B (M e.1 z.1) z.2 e.2.2 (e.2.1, s) l → I (s, l))
    (h₀ : I z) : I z' := by
  induction h with
  | nil => exact h₀
  | cons g _ ih => exact ih (fun e he => step e (List.mem_cons_of_mem _ he)) (step _ List.mem_cons_self _ _ _ h₀ g)
end MoulinMajority.Adaptive.More
