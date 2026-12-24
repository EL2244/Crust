import ExactSeeds.SlotRuns.Proof.TopJoin
import Common.Tools.Law
/-! The game on slots against the game over the ideal engine, and against the stock signer. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine
open scoped ENNReal

/-- Two games that draw the matrix and the key alike differ by no more than their rests do. -/
theorem pr_keyed_le {H : Bytes → Out} {E : Rho → Mat} {β : Type} {ε : ℝ} (hε : 0 ≤ ε)
    (p p' : Rho × Mat → Pair → (World.plain H E).Prog β) (win : Rho × Mat → Pair → β → Prop)
    (h : ∀ a s, statDist ((World.plain H E).env.law (p a s)) ((World.plain H E).env.law (p' a s)) ≤ ε) :
    (World.plain H E).Pr ((World.plain H E).matrix >>= fun a => sample Stock.key >>= fun s => win a s <$> p a s) ≤
      (World.plain H E).Pr ((World.plain H E).matrix >>= fun a => sample Stock.key >>= fun s => win a s <$> p' a s) + ε := by
  have e (k : Rho × Mat → (World.plain H E).Prog Prop) :
      (World.plain H E).matrix >>= k = sample (unif Rho) >>= fun rho => k (rho, E rho) := rfl
  have := Env.pr_le_of_law (World.plain H E).env (World.plain H E).env zero_le_one hε
    (p := (World.plain H E).matrix >>= fun a => sample Stock.key >>= fun s => win a s <$> p a s)
    (p' := (World.plain H E).matrix >>= fun a => sample Stock.key >>= fun s => win a s <$> p' a s) (by
      simp only [e, Env.law_sample_seq, Env.law_map, ← mean_ind_true, mean_bind, mean_map, ENNReal.ofReal_one, one_mul]
      rw [← mean_add_const]
      refine mean_mono _ fun rho _ => ?_
      rw [← mean_add_const]
      refine mean_mono _ fun s _ => ?_
      exact (mean_le_add_excess _ _ fun _ => ind_le_one _).trans (add_le_add le_rfl (excess_le_ofReal (h _ s))))
  rwa [one_mul] at this

theorem reduces_of (h : Realizes) : Reduces := by
  intro H E Γ G ρ C cap k strong B n fits hn W
  choose ok eq using fun pk m σ => show ∃ P : Prop, accepts (World.plain H E).hash 55 pk m σ = pure P from ⟨_, rfl⟩
  have := pr_keyed_le (bound_nonneg G n k) (fun a s => G.onShares ρ W C cap a s (B (a, image a.2 s)))
    (fun a s => onValues ρ W C cap a s (G.simulated ρ W C (a, image a.2 s) (B (a, image a.2 s))))
    (fun a s y => ok (.of a (image a.2 s)) y.1.1 y.1.2 ∧ if strong then y.1 ∉ y.2.2 else y.1.1 ∉ y.2.1)
    fun a s => h H E Γ G ρ C cap k a s _ _ n fits (hn _)
  simpa only [game, Protocol.game, onValues, toValues, W, eq, pure_bind, map_pure, bind_pure_comp, Functor.map_map] using this

theorem card_le {Γ : Profile} {G : Engine Γ} {C : Finset G.H} {k : ℕ} (fits : G.Fits C k) : #C ≤ Γ.f :=
  (card_le_card fits.corrupt).trans G.plus.2.le

theorem unforgeable_of (ideal : Protocol.Unforgeable) (h : Reduces) : Unforgeable := by
  intro H E Γ G ρ C Q L k B n fits hn small W S B'
  have u := ideal H E Γ ρ C Q L (G.toValues ρ W C B) fits.profile (card_le fits) small
  exact ⟨(h H E Γ G ρ C Q k false B n fits hn).trans ((add_comm _ _).trans_le (add_le_add le_rfl u.1)),
    (h H E Γ G ρ C Q k true B n fits hn).trans ((add_comm _ _).trans_le (add_le_add le_rfl u.2))⟩
end ExactSeeds.SlotRuns.Proof
