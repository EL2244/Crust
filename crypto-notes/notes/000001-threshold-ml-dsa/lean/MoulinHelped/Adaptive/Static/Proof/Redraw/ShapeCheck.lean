-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.ShapeCheck`.
import MoulinHelped.Adaptive.Static.Proof.FlowStageDefs
import MoulinHelped.Adaptive.Static.Proof.Redraw.Plan
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup}
namespace Shape

theorem check_done {P : Plan} {t : Task G} {out : Outputs Affine} {r₃ : Broadcast G} {l : List OpenedRelation} {γ : List (Got G)} {κ : PrepResult G}
    (h : P.checkStage t out r₃ l γ = some (.inr κ)) : ∃ r₀ τ₂ r₁ τ₄ r₂, (∀ e ∈ Icc 1 P.k2, r₂ ≠ (e : Kp)) ∧ κ = P.ended t out r₃ ∧
      ∀ j σ, P.checkStage t out r₃ l (γ.take j) = some (.inl σ) → σ = .c1 l ∨ j = 1 ∧ σ = .c2 l r₀ ∨ σ = .c3 l r₀ τ₂ ∨
        j = 3 ∧ σ = .c4 l r₀ τ₂ r₁ ∨ σ = .c5 l r₀ τ₂ r₁ τ₄ ∨ σ = .c6 l r₀ τ₂ r₁ τ₄ r₂ ∨ ∃ e κ', σ = .lock e κ' := by
  rcases γ with _ | ⟨g₀, γ⟩
  · simp [Plan.checkStage] at h
  rcases e₀ : t.coinOf g₀ with _ | r₀
  · simp [Plan.checkStage, e₀] at h
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, γ⟩⟩
  · simp [Plan.checkStage, e₀] at h
  · simp [Plan.checkStage, e₀] at h
  rcases e₂ : t.coinOf g₂ with _ | r₁
  · simp [Plan.checkStage, e₀, e₂] at h
  rcases γ with _ | ⟨g₃, _ | ⟨g₄, γ⟩⟩
  · simp [Plan.checkStage, e₀, e₂] at h
  · simp [Plan.checkStage, e₀, e₂] at h
  rcases e₄ : t.coinOf g₄ with _ | r₂
  · simp [Plan.checkStage, e₀, e₂, e₄] at h
  by_cases far : ∀ e ∈ Icc 1 P.k2, r₂.1 ≠ (e : Kp)
  swap
  · simp only [Plan.checkStage, e₀, e₂, e₄, Option.elim_some, if_neg far] at h; cases h
  rcases γ with _ | ⟨g₅, γ⟩
  · simp only [Plan.checkStage, e₀, e₂, e₄, Option.elim_some, if_pos far] at h; cases h
  refine ⟨r₀, sumsOf g₁, r₁.1, sumsOf g₃, r₂.1, far, ?_, fun j σ hσ => ?_⟩
  · simp only [Plan.checkStage, e₀, e₂, e₄, Option.elim_some, if_pos far] at h
    rcases e₅ : fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (g₅.2 j) with _ | v
    · simp [e₅] at h
    · simp only [e₅, Option.elim_some] at h
      split_ifs at h <;> cases h
      rfl
  · rcases j with _ | _ | _ | _ | _ | _ | j <;>
      simp only [List.take_succ_cons, List.take_zero, Plan.checkStage, e₀, e₂, e₄, Option.elim_some, if_pos far,
        Option.some.injEq, Sum.inl.injEq] at hσ
    all_goals try (subst hσ; simp)
    rcases e₅ : fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (g₅.2 j) with _ | v
    · simp [e₅] at hσ
    · simp only [e₅, Option.elim_some] at hσ
      split_ifs at hσ <;> cases hσ
      simp

theorem padded_of {t : Task G} {i : Party G} {o o' : PartyState G} {m n N : ℕ} {x x' y y' : ℕ → Moulin.Fp} (hn : n ≤ N)
    (hx : ∀ k < n, x k = y k) (hx' : ∀ k < n, x' k = y' k) (h : o.padded t i m N y = o'.padded t i m N y') :
    o.padded t i m n x = o'.padded t i m n x' := by
  funext k
  by_cases hk : k < n
  · have e := congrArg Prod.fst (congrFun h k)
    simp only [PartyState.padded, cut, if_pos (hk.trans_le hn), Pi.add_apply, Pi.smul_apply, ofP, smul_eq_mul, Prod.fst_add,
      Prod.fst_mul] at e
    simp only [PartyState.padded, cut, if_pos hk, Pi.add_apply, Pi.smul_apply, ofP, smul_eq_mul, Prod.fst_add, Prod.fst_mul,
      hx k hk, hx' k hk, e, Nat.not_lt_zero, if_false]
  · simp only [PartyState.padded, cut, if_neg hk, Nat.not_lt_zero, if_false]

variable {y : Course} {P : Plan} {d : Transcript G} {j : Party G} {o o' : PartyState G} (h : y.Agree P d j o o')
include h
theorem body_c1 (n : ℕ) : (P.sentAt d.task j n (.c1 y.seen)).body o = (P.sentAt d.task j n (.c1 y.seen)).body o' := by
  have e : P.coin (P.dealt d.task j o) 0 = P.coin (P.dealt d.task j o') 0 := h.coins.1 0 (by omega)
  simp only [Plan.sentAt, listSent, e, h.coins.2]
theorem body_c3 (n : ℕ) (a b c) : (P.sentAt d.task j n (.c3 a b c)).body o = (P.sentAt d.task j n (.c3 a b c)).body o' := by
  have e : P.coin (P.dealt d.task j o) 1 = P.coin (P.dealt d.task j o') 1 := h.coins.1 1 (by omega)
  simp only [Plan.sentAt, listSent, e]
theorem body_c5 (n : ℕ) (a b c f g) : (P.sentAt d.task j n (.c5 a b c f g)).body o = (P.sentAt d.task j n (.c5 a b c f g)).body o' := by
  have e : P.coin (P.dealt d.task j o) 2 = P.coin (P.dealt d.task j o') 2 := h.coins.1 2 (by omega)
  simp only [Plan.sentAt, listSent, e]
theorem body_c6 (n : ℕ) : (P.sentAt d.task j n (.c6 y.seen y.r₀ y.τ₂ y.r₁ y.τ₄ y.r₂)).body o =
    (P.sentAt d.task j n (.c6 y.seen y.r₀ y.τ₂ y.r₁ y.τ₄ y.r₂)).body o' := by
  simp only [Plan.sentAt, listSent, h.kept]
  by_cases hj : j ∈ d.task.dealers
  · have e : P.ends (P.dealt d.task j o) y.seen y.r₀.1 y.τ₂ y.r₁ y.τ₄ y.r₂ = P.ends (P.dealt d.task j o') y.seen y.r₀.1 y.τ₂ y.r₁ y.τ₄ y.r₂ :=
      (h.ends hj).1
    rw [e, (h.ends hj).2]
  · simp only [List.mem_toFinset, hj, if_false]
theorem body_c2 (hS : P.Sized) (hl : y.flights.length ≤ 21) {n : ℕ} (hn : n = y.flights.length + 4) :
    (P.sentAt d.task j n (.c2 y.seen y.r₀)).body o = (P.sentAt d.task j n (.c2 y.seen y.r₀)).body o' := by
  subst hn
  have := hS.2.2.2
  simp only [Plan.sentAt]
  rw [padded_of (N := 2 ^ 21) (by simp only [Plan.second]; omega) _ _ (h.sums (y.flights.length + 4) (by omega))] <;>
    exact fun k hk => by rw [Course.term, if_pos rfl, if_pos (show k < 16 * P.k1 - 16 from hk)]; rfl
theorem body_c4 (hS : P.Sized) (hl : y.flights.length ≤ 21) {n : ℕ} (hn : n = y.flights.length + 6) :
    (P.sentAt d.task j n (.c4 y.seen y.r₀ y.τ₂ y.r₁)).body o = (P.sentAt d.task j n (.c4 y.seen y.r₀ y.τ₂ y.r₁)).body o' := by
  subst hn
  have := hS.2.2.2
  simp only [Plan.sentAt]
  rw [padded_of (N := 2 ^ 21) (by simp only [Plan.fourth]; omega) _ _ (h.sums (y.flights.length + 6) (by omega))] <;>
    exact fun k hk => by
      rw [Course.term, if_neg (by omega), if_pos rfl, if_pos (by simp only [Plan.fourth] at hk; omega)]; rfl
theorem padded_flight {n : ℕ} {l} (hn : y.flights[n - 3]? = some l) (hl : y.flights.length ≤ 21) (hw : l.length ≤ 2 ^ 21) :
    (o.padded d.task j n l.length fun k => l[k]?.elim 0 (onPoints (P.eval d.task j o))) =
      o'.padded d.task j n l.length fun k => l[k]?.elim 0 (onPoints (P.eval d.task j o')) := by
  have lt : n - 3 < y.flights.length := (List.getElem?_eq_some_iff.1 hn).1
  refine padded_of hw ?_ ?_ (h.sums n (by omega)) <;>
    exact fun k _ => by rw [Course.term, if_neg (by omega), if_neg (by omega), List.getD_eq_getElem?_getD, hn]; rfl
end Shape
end MoulinHelped.Adaptive
