-- Counterpart under static corruption: `MoulinMajority.Proof.FlowStShows`.
import MoulinMajority.Adaptive.Static.Proof.FlowStBasic
import MoulinMajority.Adaptive.Static.Proof.FlowStageDefs
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {β : Type}
attribute [local simp] PartySteps.st_fly_after_cons PartySteps.st_done_after PartySteps.st_fail_after PartySteps.st_after_nil

theorem st_assign_length (c : List (Relation Affine)) (n : Bool → ℕ) : (assign c n).1.length = c.length := by
  induction c generalizing n with
  | nil => rfl
  | cons a l ih => simp [assign, ih]
theorem reach_length {p : Program Affine β} {cur : Bool → ℕ} {seen : List OpenedRelation} {γ γ' : List (Got G)} {b : β} {s : List OpenedRelation}
    (h : reach p cur seen γ = some (.inl (b, s, γ'))) : γ'.length ≤ γ.length := by
  induction γ generalizing p cur seen with
  | nil => cases p <;> simp_all [reach]
  | cons g γ ih =>
    cases p with
    | done b' => simp only [reach, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
    | fail => simp [reach] at h
    | step c k => simp only [reach] at h; have := ih h; simp only [List.length_cons]; omega
variable (P : Plan) (t : Task G) (i : Party G)
def showSent (c : List (Relation Affine)) (cur : Bool → ℕ) (n : ℕ) (x : PartyState G → Message G) : Outgoing G (PartyState G) :=
  let l := List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1
  { body := fun o => { x o with sum := o.padded t i n l.length fun j => l[j]?.elim 0 (onPoints (P.eval t i o)) } }
variable {P t i} {f : β × List OpenedRelation × ℕ → PreCommit G (PrepResult G)}

theorem shows_after (p : Program Affine β) (cur : Bool → ℕ) (seen : List OpenedRelation) (n : ℕ) (x : PartyState G → Message G) (γ : List (Got G)) :
    (reach p cur seen γ = none → (P.openings t i p cur seen n x >>= f).after γ = .fail) ∧
    (∀ c cur' s, reach p cur seen γ = some (.inr (c, cur', s)) →
      ∃ k, (P.openings t i p cur seen n x >>= f).after γ = .send (showSent P t i c cur' (n + γ.length) (if γ = [] then x else fun _ => {})) k) ∧
    (∀ b s γ', reach p cur seen γ = some (.inl (b, s, γ')) →
      (P.openings t i p cur seen n x >>= f).after γ = (f (b, s, n + (γ.length - γ'.length))).after γ') := by
  induction γ generalizing p cur seen n x with
  | nil =>
    cases p with
    | done b => refine ⟨by simp [reach], by simp [reach], fun b' s γ' h => ?_⟩; simp only [reach, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    | fail => exact ⟨fun _ => rfl, by simp [reach], by simp [reach]⟩
    | step c k =>
      refine ⟨by simp [reach], fun c' cur' s h => ?_, by simp [reach]⟩
      simp only [reach, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, rfl⟩
  | cons g γ ih =>
    cases p with
    | done b => refine ⟨by simp [reach], by simp [reach], fun b' s γ' h => ?_⟩; simp only [reach, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp; rfl
    | fail => exact ⟨fun _ => by simp [Plan.openings]; rfl, by simp [reach], by simp [reach]⟩
    | step c k =>
      have e : (P.openings t i (.step c k) cur seen n x >>= f).after (g :: γ) = (P.openings t i (k (results c cur ((List.range c.length).map fun j => (g.1.sum j).1)))
          (assign c cur).2 (seen ++ (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1).zip ((List.range c.length).map fun j => (g.1.sum j).1)) (n + 1) (fun _ => {}) >>= f).after γ := by
        have hl : (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1).length = c.length := by
          simp [st_assign_length]
        simp only [Plan.openings, hl]; rfl
      obtain ⟨h1, h2, h3⟩ := ih (k (results c cur ((List.range c.length).map fun j => (g.1.sum j).1))) (assign c cur).2 _ (n + 1) fun _ => {}
      refine ⟨fun h => e.trans (h1 h), fun c' cur' s h => ?_, fun b s γ' h => ?_⟩
      · obtain ⟨k', hk⟩ := h2 c' cur' s h
        refine ⟨k', e.trans (hk.trans ?_)⟩
        simp only [List.length_cons, reduceCtorEq, if_false, ite_self]; congr 2; omega
      · have := reach_length (γ := γ) h
        rw [e, h3 b s γ' h, show n + 1 + (γ.length - γ'.length) = n + ((g :: γ).length - γ'.length) by
          simp only [List.length_cons]; omega]
end MoulinMajority.Adaptive
