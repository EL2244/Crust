-- Counterpart under static corruption: `MoulinHelped.Proof.FlowStStage`.
import MoulinHelped.Adaptive.Static.Proof.FlowStCheck
import MoulinHelped.Adaptive.Static.Proof.FlowStShows
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {β : Type} {P : Plan} {t : Task G}
attribute [local simp] PartySteps.st_fly_after_cons PartySteps.st_done_after PartySteps.st_fail_after PartySteps.st_after_nil PartySteps.stShape_fly' PartySteps.stShape_fail' PartySteps.stShape_done'

theorem reach_append_inl {p : Program Affine β} {cur : Bool → ℕ} {seen : List OpenedRelation} {γ γ' : List (Got G)} {b : β} {s : List OpenedRelation}
    (h : reach p cur seen γ = some (.inl (b, s, γ'))) (δ : List (Got G)) : reach p cur seen (γ ++ δ) = some (.inl (b, s, γ' ++ δ)) := by
  induction γ generalizing p cur seen with
  | nil =>
    cases p with
    | done b' => simp only [reach, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [reach]
    | fail => simp [reach] at h
    | step c k => simp [reach] at h
  | cons g γ ih =>
    cases p with
    | done b' => simp only [reach, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [reach]
    | fail => simp [reach] at h
    | step c k => exact ih h
theorem reach_take_inl {p : Program Affine β} {cur : Bool → ℕ} {seen : List OpenedRelation} {γ γ' : List (Got G)} {b : β} {s : List OpenedRelation}
    (h : reach p cur seen γ = some (.inl (b, s, γ'))) (m : ℕ) (hm : γ.length - γ'.length ≤ m) :
    reach p cur seen (γ.take m) = some (.inl (b, s, γ'.take (m - (γ.length - γ'.length)))) := by
  induction γ generalizing p cur seen m with
  | nil =>
    cases p with
    | done b' => simp only [reach, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [reach]
    | fail => simp [reach] at h
    | step c k => simp [reach] at h
  | cons g γ ih =>
    cases p with
    | done b' => simp only [reach, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [reach]
    | fail => simp [reach] at h
    | step c k =>
      have hl := reach_length (γ := γ) h
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp only [List.length_cons] at hm; omega⟩
      simp only [List.take_succ_cons]
      rw [show m + 1 - ((g :: γ).length - γ'.length) = m - (γ.length - γ'.length) by simp only [List.length_cons]; omega]
      exact ih h m (by simp only [List.length_cons] at hm; omega)

variable (P t)
def Plan.CheckOk (g₀ g₂ g₄ g₅ : Got G) : Prop := ∃ r₀ r₁ r₂ v, t.coinOf g₀ = some r₀ ∧ t.coinOf g₂ = some r₁ ∧ t.coinOf g₄ = some r₂ ∧
  (∀ e ∈ Icc 1 P.k2, r₂.1 ≠ (e : Kp)) ∧ (fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (g₅.2 j)) = some v ∧
  (wide (v 0)).1 * (wide (skip (8, 0) (v 0))).1 = (wide (skip (16, 0) (v 0))).1 ∧ (fit G.point t.parties t.f fun j => cut (8, 16) (g₅.2 j)).isSome
variable {P t}
theorem checkStage_long (out : Outputs Affine) (r : Broadcast G) (l : List OpenedRelation) (g₀ g₁ g₂ g₃ g₄ g₅ : Got G) (γ : List (Got G)) :
    P.checkStage t out r l (g₀ :: g₁ :: g₂ :: g₃ :: g₄ :: g₅ :: γ) = if P.CheckOk t g₀ g₂ g₄ g₅ then
      some (if γ = [] then .inl (.lock t.parties (P.ended t out r)) else .inr (P.ended t out r)) else none := by
  simp only [Plan.checkStage]
  by_cases hok : P.CheckOk t g₀ g₂ g₄ g₅
  · rw [if_pos hok]
    obtain ⟨r₀, r₁, r₂, v, h0, h2, h4, hc, hv, hp, ho⟩ := hok
    simp only [h0, h2, h4, Option.elim, if_pos hc, hv, hp, ho, and_self, if_true]
    cases γ <;> rfl
  · rw [if_neg hok]
    rcases h0 : t.coinOf g₀ with _ | r₀
    · rfl
    rcases h2 : t.coinOf g₂ with _ | r₁
    · rfl
    rcases h4 : t.coinOf g₄ with _ | r₂
    · rfl
    simp only [Option.elim]
    by_cases hc : ∀ e ∈ Icc 1 P.k2, r₂.1 ≠ (e : Kp)
    · rw [if_pos hc]
      rcases hv : fit G.point t.dealers.toFinset t.f (fun j => skip (8, 16) (g₅.2 j)) with _ | v
      · rfl
      simp only [Option.elim]
      rw [if_neg]
      rintro ⟨hp, ho⟩; exact hok ⟨r₀, r₁, r₂, v, h0, h2, h4, hc, hv, hp, ho⟩
    · rw [if_neg hc]
theorem checkStage_short {out : Outputs Affine} {r : Broadcast G} {l : List OpenedRelation} {γ : List (Got G)} (hγ : γ.length < 6) :
    ∀ x, P.checkStage t out r l γ = some x → ∃ σ, x = .inl σ ∧ ∀ e κ, σ ≠ .lock e κ := by
  rcases γ with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, _ | ⟨g₄, _ | ⟨g₅, γ⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hγ <;> (try omega) <;> simp only [Plan.checkStage]
  · simp
  · cases t.coinOf g₀ <;> simp
  · cases t.coinOf g₀ <;> simp
  · cases t.coinOf g₀ <;> cases t.coinOf g₂ <;> simp
  · cases t.coinOf g₀ <;> cases t.coinOf g₂ <;> simp
  · cases t.coinOf g₀ <;> cases t.coinOf g₂ <;> cases t.coinOf g₄ <;> simp only [Option.elim] <;> (try split) <;> simp
theorem st_exists_six {γ : List (Got G)} (h : 6 ≤ γ.length) :
    ∃ g₀ g₁ g₂ g₃ g₄ g₅ γ', γ = g₀ :: g₁ :: g₂ :: g₃ :: g₄ :: g₅ :: γ' := by
  rcases γ with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, _ | ⟨g₄, _ | ⟨g₅, γ⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨_, _, _, _, _, _, _, rfl⟩
theorem checkStage_lock {out : Outputs Affine} {r : Broadcast G} {l : List OpenedRelation} {γ : List (Got G)} {e : Finset (Party G)} {κ : PrepResult G}
    (h : P.checkStage t out r l γ = some (.inl (.lock e κ))) : (∃ g₀ g₁ g₂ g₃ g₄ g₅, γ = [g₀, g₁, g₂, g₃, g₄, g₅] ∧
      P.CheckOk t g₀ g₂ g₄ g₅) ∧ e = t.parties ∧ κ = P.ended t out r := by
  by_cases hl : γ.length < 6
  · obtain ⟨σ, hσ, hn⟩ := checkStage_short hl _ h
    cases hσ; exact absurd rfl (hn e κ)
  obtain ⟨g₀, g₁, g₂, g₃, g₄, g₅, γ', rfl⟩ := st_exists_six (not_lt.1 hl)
  rw [checkStage_long] at h
  split at h
  · rcases γ' with _ | ⟨g, γ'⟩
    · simp only [if_true, Option.some.injEq, Sum.inl.injEq, Stage.lock.injEq] at h
      exact ⟨⟨_, _, _, _, _, _, rfl, by assumption⟩, h.1.symm, h.2.symm⟩
    · simp at h
  · simp at h
theorem checkStage_inr {out : Outputs Affine} {r : Broadcast G} {l : List OpenedRelation} {γ : List (Got G)} {κ : PrepResult G}
    (h : P.checkStage t out r l γ = some (.inr κ)) : ∃ g₀ g₁ g₂ g₃ g₄ g₅ γ', γ = g₀ :: g₁ :: g₂ :: g₃ :: g₄ :: g₅ :: γ' ∧
      γ' ≠ [] ∧ P.CheckOk t g₀ g₂ g₄ g₅ ∧ κ = P.ended t out r := by
  by_cases hl : γ.length < 6
  · obtain ⟨σ, hσ, -⟩ := checkStage_short hl _ h
    cases hσ
  obtain ⟨g₀, g₁, g₂, g₃, g₄, g₅, γ', rfl⟩ := st_exists_six (not_lt.1 hl)
  rw [checkStage_long] at h
  split at h
  · rcases γ' with _ | ⟨g, γ'⟩
    · simp at h
    · simp only [reduceCtorEq, if_false, Option.some.injEq, Sum.inr.injEq] at h
      exact ⟨_, _, _, _, _, _, _, rfl, by simp, by assumption, h.symm⟩
  · simp at h
end MoulinHelped.Adaptive
