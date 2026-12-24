import LowerBounds.Votes.Statement.Certificate
/-! What an observer knows, and the tests of likely secrets. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

namespace Alg
variable {I O α : Type}
@[simp] theorem run_ret (G : I → O) (a : α) : run G (ret a : Alg I O α) = a := rfl
@[simp] theorem run_ask (G : I → O) (i : I) (k : O → Alg I O α) : run G (ask i k) = run G (k (G i)) := rfl
@[simp] theorem asked_ret (G : I → O) (a : α) : asked G (ret a : Alg I O α) = [] := rfl
@[simp] theorem asked_ask (G : I → O) (i : I) (k : O → Alg I O α) :
    asked G (ask i k) = i :: asked G (k (G i)) := rfl
@[simp] theorem bound_ret (n : ℕ) (a : α) : Bound n (ret a : Alg I O α) := by unfold Bound; trivial
theorem bound_ask {n : ℕ} {i : I} {k : O → Alg I O α} : Bound n (ask i k) ↔ ∃ m, n = m + 1 ∧ ∀ o, Bound m (k o) := by
  rw [Bound]
theorem bound_ask_succ {n : ℕ} {i : I} {k : O → Alg I O α} (h : ∀ o, Bound n (k o)) : Bound (n + 1) (ask i k) :=
  bound_ask.2 ⟨n, rfl, h⟩
end Alg

variable {Ω Party S X Pub : Type} [Fintype Ω] {m : ℕ}

namespace World
variable (W : World Ω Party S X Pub m)

def mass (E : Finset Ω) : ℝ := ∑ ω ∈ E, W.w ω

def Det (E : Finset Ω) (a : Fin m) : Prop := ∀ ω ∈ E, ∀ ω' ∈ E, W.x a ω = W.x a ω'

def Good (θ : ℝ) (E : Finset Ω) (p : Fin m × X) : Prop :=
  ¬ W.Det E p.1 ∧ (∃ ω ∈ E, W.x p.1 ω = p.2) ∧
    θ * W.mass E ≤ W.mass (E.filter fun ω => W.x p.1 ω = p.2)

def Closed (θ : ℝ) (E : Finset Ω) : Prop := ∀ p, ¬ W.Good θ E p

def cand (θ : ℝ) (E : Finset Ω) : Option (Fin m × X) :=
  if h : ∃ p, W.Good θ E p then some h.choose else none

def cstep (θ : ℝ) (E : Finset Ω) (ω : Ω) : Finset Ω :=
  match W.cand θ E with
  | some p => E.filter fun ω' => (W.x p.1 ω' = p.2 ↔ W.x p.1 ω = p.2)
  | none => E

def addSt (E : Finset Ω) (i : Party) (ω : Ω) : Finset Ω := E.filter fun ω' => W.st i ω' = W.st i ω

def firstU (E : Finset Ω) : Option (Fin m) :=
  if h : ∃ a, ¬ W.Det E a then
    some ((univ.filter fun a => ¬ W.Det E a).min' ⟨h.choose, by simpa using h.choose_spec⟩)
  else none

theorem cand_some {θ : ℝ} {E : Finset Ω} {p : Fin m × X} (h : W.cand θ E = some p) : W.Good θ E p := by
  unfold cand at h
  split_ifs at h with h0
  · cases h; exact h0.choose_spec

theorem cand_none {θ : ℝ} {E : Finset Ω} (h : W.cand θ E = none) : W.Closed θ E := by
  unfold cand at h
  split_ifs at h with h0
  intro p hp; exact h0 ⟨p, hp⟩

theorem closed_cand {θ : ℝ} {E : Finset Ω} (h : W.Closed θ E) : W.cand θ E = none := by
  unfold cand; rw [dif_neg]; rintro ⟨p, hp⟩; exact h p hp

theorem firstU_some {E : Finset Ω} {a : Fin m} (h : W.firstU E = some a) : ¬ W.Det E a ∧
    ∀ b, b < a → W.Det E b := by
  unfold firstU at h
  split_ifs at h with h0
  cases h
  refine ⟨by simpa using min'_mem (univ.filter fun a => ¬ W.Det E a) _, fun b hb => ?_⟩
  by_contra hn
  exact absurd hb (not_lt.2 (min'_le _ _ (by simpa using hn)))

theorem firstU_none {E : Finset Ω} (h : W.firstU E = none) : ∀ a, W.Det E a := by
  unfold firstU at h
  split_ifs at h with h0
  push_neg at h0; exact h0

theorem firstU_none_of {E : Finset Ω} (h : ∀ a, W.Det E a) : W.firstU E = none := by
  unfold firstU; rw [dif_neg]; push_neg; exact h

theorem cstep_lt {θ : ℝ} {E : Finset Ω} {p : Fin m × X} (h : W.cand θ E = some p) (ω : Ω) :
    (W.cstep θ E ω).card < E.card := by
  obtain ⟨hnd, ⟨ω3, h3, hx3⟩, -⟩ := W.cand_some h
  unfold cstep; rw [h]
  apply card_lt_card
  rw [filter_ssubset]
  by_cases hω : W.x p.1 ω = p.2
  · by_contra hall
    push_neg at hall
    apply hnd
    intro u hu u' hu'
    have e1 := (hall u hu).2 hω
    have e2 := (hall u' hu').2 hω
    rw [e1, e2]
  · exact ⟨ω3, h3, by simp [hx3, hω]⟩

theorem addSt_lt {E : Finset Ω} {a : Fin m} (h : ¬ W.Det E a) (ω : Ω) :
    (W.addSt E (W.own a) ω).card < E.card := by
  apply card_lt_card
  unfold addSt
  rw [filter_ssubset]
  by_contra hall
  push_neg at hall
  apply h
  intro u hu u' hu'
  exact W.own_det a u u' ((hall u hu).trans (hall u' hu').symm)

theorem cstep_subset (θ : ℝ) (E : Finset Ω) (ω : Ω) : W.cstep θ E ω ⊆ E := by
  unfold cstep; split <;> simp

theorem mem_cstep {θ : ℝ} {E : Finset Ω} {ω : Ω} (hω : ω ∈ E) : ω ∈ W.cstep θ E ω := by
  unfold cstep; split <;> simp [hω]

end World
end
end LowerBounds.Votes.Cert
