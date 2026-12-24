-- Counterpart under static corruption: `MoulinMajority.Proof.RunNatBase`.
import MoulinMajority.Adaptive.Counted.Proof.Code.Base
import MoulinMajority.Adaptive.Counted.Proof.Code.RunPlan
import MoulinMajority.Adaptive.Static.Proof.Programs.Rules
import MoulinMajority.Proof.RunNatBase
open Moulin
namespace MoulinMajority.Adaptive
attribute [local instance] Bad.none
open Finset Shared.Games Moulin.Proof
variable {S T α β γ δ : Type}

theorem Program.bind_done (a : α) (f : α → Program S β) : (done a >>= f) = f a := rfl
theorem Program.bind_fail (f : α → Program S β) : ((fail : Program S α) >>= f) = .fail := rfl
theorem Program.bind_step (c : List (Relation S)) (k : List (Fp × S) → Program S α) (f : α → Program S β) :
    (step c k >>= f) = .step c fun r => k r >>= f := rfl
theorem Program.map_eq (f : α → β) (p : Program S α) : (f <$> p) = (p >>= fun a => .done (f a)) := rfl

section
variable (g : S → T)

@[simp] theorem maps_done {R : β → γ → Prop} (a : β) (b : γ) :
    (Program.done a : Program S β).Maps g R (.done b) ↔ R a b := by simp [Program.Maps]
@[simp] theorem maps_fail {R : β → γ → Prop} : (Program.fail : Program S β).Maps g R (.fail : Program T γ) := by
  simp [Program.Maps]
theorem maps_step {R : β → γ → Prop} (c : List (Relation S)) (k : List (Fp × S) → Program S β) (c' : List (Relation T))
    (k' : List (Fp × T) → Program T γ) : (Program.step c k).Maps g R (.step c' k') ↔
    c' = c.map (Relation.map g) ∧ ∀ r : List (Fp × S), (k r).Maps g R (k' (r.map fun z => (z.1, g z.2))) := by
  simp [Program.Maps]

theorem Program.Maps.cases {R : β → γ → Prop} {p : Program S β} {q : Program T γ} (h : p.Maps g R q) :
    (∃ a b, p = .done a ∧ q = .done b ∧ R a b) ∨ (p = .fail ∧ q = .fail) ∨
    ∃ c k k', p = .step c k ∧ q = .step (c.map (Relation.map g)) k' ∧
      ∀ r : List (Fp × S), (k r).Maps g R (k' (r.map fun z => (z.1, g z.2))) := by
  cases p <;> cases q <;> simp_all [Maps]

theorem maps_bind {R : α → γ → Prop} {R' : β → δ → Prop} {f : α → Program S β} {f' : γ → Program T δ}
    (hf : ∀ a b, R a b → (f a).Maps g R' (f' b)) (p : Program S α) :
    ∀ q : Program T γ, p.Maps g R q → (p >>= f).Maps g R' (q >>= f') := by
  induction p with
  | done a => intro q hq; cases q <;> simp_all [Program.Maps, Program.bind_done]
  | fail => intro q hq; cases q <;> simp_all [Program.Maps, Program.bind_fail]
  | step c k ih =>
    intro q hq; cases q with
    | step c' k' => rw [maps_step] at hq; rw [Program.bind_step, Program.bind_step, maps_step]; exact ⟨hq.1, fun r => ih r _ (hq.2 r)⟩
    | _ => simp [Program.Maps] at hq

theorem maps_pure {R : β → γ → Prop} {a : β} {b : γ} (h : R a b) : (pure a : Program S β).Maps g R (pure b) := by
  simpa [pure] using h

theorem maps_map {R : α → γ → Prop} {R' : β → δ → Prop} {f : α → β} {f' : γ → δ} (hf : ∀ a b, R a b → R' (f a) (f' b))
    {p : Program S α} {q : Program T γ} (h : p.Maps g R q) : (f <$> p).Maps g R' (f' <$> q) := by
  rw [Program.map_eq, Program.map_eq]; exact maps_bind g (fun a b hab => (maps_done g _ _).2 (hf a b hab)) p q h

theorem maps_par {R₁ : α → γ → Prop} {R₂ : β → δ → Prop} (p₁ : Program S α) :
    ∀ (p₂ : Program S β) (q₁ : Program T γ) (q₂ : Program T δ), p₁.Maps g R₁ q₁ → p₂.Maps g R₂ q₂ →
      (p₁.par p₂).Maps g (fun a b => R₁ a.1 b.1 ∧ R₂ a.2 b.2) (q₁.par q₂) := by
  induction p₁ with
  | done a =>
    intro p₂ q₁ q₂ h₁ h₂
    cases q₁ <;> simp [Program.Maps] at h₁
    simp only [Program.par]
    exact maps_map g (fun x y hxy => ⟨h₁, hxy⟩) h₂
  | fail =>
    intro p₂ q₁ q₂ h₁ h₂
    cases q₁ <;> simp [Program.Maps] at h₁
    cases p₂ <;> cases q₂ <;> simp_all [Program.par, Program.Maps]
  | step c k ih =>
    intro p₂ q₁ q₂ h₁ h₂
    cases q₁ with
    | step c₁ k₁ =>
      rw [maps_step] at h₁
      obtain ⟨rfl, h₁⟩ := h₁
      rcases Program.Maps.cases g h₂ with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨c', m, m', rfl, rfl, h₃⟩
      · simp only [Program.par]
        exact maps_map g (fun x y hxy => ⟨hxy, hab⟩) ((maps_step g _ _ _ _).2 ⟨rfl, h₁⟩)
      · simp [Program.par]
      · simp only [Program.par]
        rw [maps_step]
        refine ⟨by simp, fun r => ?_⟩
        have e₁ : (r.map fun z => (z.1, g z.2)).take (c.map (Relation.map g)).length = (r.take c.length).map fun z => (z.1, g z.2) := by
          simp [List.map_take]
        have e₂ : (r.map fun z => (z.1, g z.2)).drop (c.map (Relation.map g)).length = (r.drop c.length).map fun z => (z.1, g z.2) := by
          simp [List.map_drop]
        rw [e₁, e₂]
        exact ih _ _ _ _ (h₁ _) (h₃ _)
    | _ => simp [Program.Maps] at h₁

theorem maps_need (p : Prop) : (need p : Program S Unit).Maps g (fun _ _ => True) (need p) := by
  unfold need; split_ifs <;> simp [pure, Program.Maps]
end

section
variable [AddCommGroup S] [Module Fp S] [One S] [AddCommGroup T] [Module Fp T] [One T] (g : S →ₗ[Fp] T)

omit [One S] [One T] in
theorem maps_claims (mask : Option Bool) (n : ℕ) (p : Pairs S) (v : ℕ → S) (p' : Pairs T) (v' : ℕ → T)
    (hp : p' = p.map fun x => (g ∘ x.1, g ∘ x.2)) (hv : ∀ i, v' i = g (v i)) :
    (openRelations mask n p v).Maps g (fun a b => ∀ i, b i = ((a i).1, g (a i).2)) (openRelations mask n p' v') := by
  unfold openRelations
  rw [maps_step]
  refine ⟨?_, fun r => ?_⟩
  · subst hp; simp [Relation.map, hv, Function.comp_def]
  · rw [show (pure fun i => (r.map fun z => (z.1, g z.2)).getD i 0 : Program T _) = .done _ from rfl]
    rw [show (pure fun i => r.getD i 0 : Program S _) = .done _ from rfl, maps_done]
    intro i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases r[i]? <;> simp [Prod.zero_eq_mk]
end
end MoulinMajority.Adaptive
