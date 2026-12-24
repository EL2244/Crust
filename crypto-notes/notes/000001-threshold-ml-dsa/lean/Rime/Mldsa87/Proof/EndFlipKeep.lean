import Rime.Mldsa87.Proof.EndFlipPeek
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (g : (z : Cell ρ T) → z.Ans Cn)

def Inv (s : State ρ T) : Prop :=
  (∀ tk d, s.slots tk = some d → d.a.fits → d.a.lead ∈ d.a.H) ∧ (∀ tk, s.slots tk = none → ∀ i, s.used tk i = none) ∧
  ∀ tk d mu k, s.slots tk = some d → (pk g ((vw O g d tk mu).x k)).isSome → d.All (g (.coins (some d, tk, mu))) k →
    (∀ j ∈ d.a.H, s.used tk j = some (some mu)) → s.lost ∨ (vw O g d tk mu).x k ∈ s.given

theorem inv_keep (x : Call ρ T) (s : State ρ T) (h : Inv O g s) (r) (hr : r ∈ (fixed g (answer O .plain x s)).support) :
    Inv O g r.2 := by
  obtain ⟨h1, h0, h2⟩ := h
  by_cases px : ∃ tk mu i, x = .peek tk mu i
  swap
  · push Not at px
    obtain ⟨l, u, gv, sl, nw⟩ := other_support O g x px s r hr
    have back (tk) (e : r.2.slots tk = none) : s.slots tk = none := by
      by_contra n; rw [sl tk n] at e; exact n e
    refine ⟨fun tk d e f => ?_, fun tk e i => by rw [u]; exact h0 tk (back tk e) i, fun tk d mu k e p a all => ?_⟩
    · by_cases n : s.slots tk = none
      · exact nw tk d e n f
      · rw [sl tk n] at e; exact h1 tk d e f
    · by_cases n : s.slots tk = none
      · have f := a.1
        have := all _ (nw tk d e n f)
        rw [u, h0 tk n] at this; cases this
      · rw [sl tk n] at e; rw [u] at all; rw [l, gv]; exact h2 tk d mu k e p a all
  obtain ⟨tk, mu, i, rfl⟩ := px
  rcases peek_support O g s tk mu i r hr with e | ⟨d, hd, -, -, hi, -, e | e | ⟨G, e, hG⟩⟩
  · rw [e]; exact ⟨h1, h0, h2⟩
  · rw [e]
    refine ⟨h1, fun tk' n j => ?_, fun tk' d' mu' k e' p a all => ?_⟩
    · have : tk' ≠ tk := fun c => by rw [c, hd] at n; cases n
      simp only [mark, update_of_ne this]; exact h0 tk' n j
    · by_cases c : tk' = tk
      · subst c; rw [hd] at e'; cases e'
        have := all i hi; simp [mark] at this
      · simp only [mark, update_of_ne c] at all; exact h2 tk' d' mu' k e' p a all
  · rw [e]; exact ⟨h1, h0, fun _ _ _ _ _ _ _ _ => .inl rfl⟩
  · rw [e]
    refine ⟨h1, fun tk' n j => ?_, fun tk' d' mu' k e' p a all => ?_⟩
    · have : tk' ≠ tk := fun c => by rw [c, hd] at n; cases n
      simp only [mark, update_of_ne this]; exact h0 tk' n j
    · by_cases c : tk' = tk
      · subst c; rw [hd] at e'; cases e'
        by_cases m : mu' = mu
        · subst m; exact .inr (List.mem_append_left _ (hG k ⟨p, a, all⟩))
        · have := all i hi
          simp only [mark, update_self, Option.some.injEq] at this
          exact absurd this.symm m
      · simp only [mark, update_of_ne c] at all
        exact (h2 tk' d' mu' k e' p a all).imp id fun m => List.mem_append_right _ m
end Rime.Mldsa87.Ideal.Flipping
