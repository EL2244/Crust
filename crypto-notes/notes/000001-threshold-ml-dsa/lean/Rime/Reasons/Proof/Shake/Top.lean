import Rime.Reasons.Proof.Bound.Shown
import Rime.Reasons.Proof.Shake.WhyCost
import Rime.Reasons.Proof.Shake.WhyCovers
import Rime.Reasons.Proof.Shake.WhyFollow
import Rime.Reasons.Proof.Shake.WhyForget
open Rime.Model
noncomputable section
namespace Rime.Shake.Reasons
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime.Reasons (Premise Three)
theorem each_of (h : Below) : Three Each := by
  refine Reasons.Tops.three (fun P P' i E ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A f oy ox u p =>
    E ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A f oy ox u (i _ _ _ _ _ _ _ p))
    fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A f oy ox u p n => ?_
  obtain ⟨n', -, b⟩ := costs ρ _ σ (code w) S c ok.toOk A N n
  have q : Pos (v.under id (spent (marked W₀ lab σ) c N)) ∧ _ := ⟨fun _ _ => p.1 _ _, b v p.2⟩
  have e (least) : (game x (code w) S (reasons (code w) S) k least weak).chance A =
      (Shown.game x (code w) S k least weak).chance (explain (code w) S A) := follows ρ hρ _ σ (code w) S ok.plain x _ _ A
  obtain ⟨h₁, h₂, h₃, -, h₅, -⟩ := h
  simp only [e]
  exact ⟨h₁.2.2.2.2.1 ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N _ f oy ox u q n',
    h₂.2.1 ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N _ f oy ox u q n',
    h₃.2.2.1 ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N _ f oy ox u q n',
    fun d => h₅.2.1 ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N _ d f oy ox u q n'⟩
theorem printed_of (E : Three Each) : Printed := fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak N A out f oy ox u n => by
  have b := E.2.1 ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak (Gains.counted k.qH) N (capped k out A) f oy ox u
    ⟨k.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (n i)
  have l := printed_le x (code w) S (reasons (code w) S) k True weak out A
  exact ⟨l.trans b.2.1, fun d => l.trans (b.2.2.2 d).2⟩
theorem claims_of (h : Below) : Claims :=
  ⟨h, covers, follows, costs, lifts, forgets, hosts, each_of h, printed_of (each_of h), met⟩
end Rime.Shake.Reasons
