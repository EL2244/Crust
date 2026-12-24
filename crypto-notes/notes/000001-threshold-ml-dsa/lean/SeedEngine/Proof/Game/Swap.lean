import SeedEngine.Proof.Game.SwapUser
import SeedEngine.Proof.Game.SwapAdv
import SeedEngine.Proof.Game.SwapJudge
import SeedEngine.Proof.Game.SwapReveal
import SeedEngine.Proof.Game.SwapWorld
import SeedEngine.Proof.Game.SwapBridge
/-! The two modes of the helper give one distribution up to a foul. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

namespace Swap
theorem step (ok : G.Ok) (hX : X.Ok M) : (c : Ext G) → Step X M c
  | .inl (.inl c) => step_usr ok hX c
  | .inl (.inr c) => by
    by_cases h : ∀ i n o, c ≠ .judge i n o
    · exact step_plain ok hX c h
    · push Not at h
      obtain ⟨i, n, o, rfl⟩ := h
      exact step_judge ok hX i n o
  | .inr (.sides k) => step_sides ok hX k
  | .inr (.reveal rid S v z ask) => step_reveal ok hX rid S v z ask
  | .inr (.world rid test) => step_world ok hX rid test

theorem among_all {Ω : Type} [Fintype Ω] [Nonempty Ω] {t : Ω → Prop} (h : ∀ w, t w) : among t = unif Ω :=
  ext_mean fun φ => by
    have k := mul_mean_given (unif Ω) t φ
    rwa [← mean_ind, mean_congr _ fun w _ => ind_pos (h w), mean_const, one_mul,
      mean_congr (unif Ω) fun w _ => if_pos (h w)] at k
end Swap
open Swap

theorem swap (ok : G.Ok) (hX : X.Ok M) {α : Type} (p : Plays G α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (runInner X M true p) (fun r => ind (¬ r.2.1.foul) * g r.1) ≤ mean (runInner X M false p) (fun r => g r.1) := by
  have hl (ω : Omega G) : Left M (plug (Vault.first blankΩ) ω) := fun _ _ h => nomatch h
  have hr (ω : Omega G) : Right M (plug (Vault.first blankΩ) ω) := fun _ _ h => nomatch h
  have hi : Inv X M (Vault.first blankΩ) :=
    ⟨⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ _ _ h => nomatch h⟩,
      fun _ _ => ⟨rfl, fun _ => rfl, fun _ h => h, rfl⟩, fun _ _ h => nomatch h⟩
  have := linked_run (fun c z => step ok hX c z) g p (Vault.first blankΩ, Tape.first) hi ⟨blankΩ, hl _⟩ ⟨blankΩ, hr _⟩
  rw [among_all hl, among_all hr] at this
  simpa only [runInner, mean_bind, bridge_left, bridge_right] using this

end SeedEngine.Proof.Game
