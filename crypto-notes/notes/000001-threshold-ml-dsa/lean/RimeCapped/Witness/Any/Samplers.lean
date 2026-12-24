import RimeCapped.Witness.Any.Premises
import RimeCapped.Witness.Toy
import RimeCapped.Witness.Samplers
import Common.Tools.LatticeSum
/-! # Samplers that meet the premise on draws -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Real Common Row
open RimeCapped.Wit (sure_some close_self exists_pairs mem_each)
open scoped ENNReal
variable {G : Sharing}

theorem mem_indep {ι β : Type} [Fintype ι] {p : ι → PMF β} {x : ι → β} : x ∈ (indep p).support ↔ ∀ i, x i ∈ (p i).support := by
  rw [PMF.mem_support_iff, indep_apply, prod_ne_zero_iff]
  exact ⟨fun h i => h i (mem_univ i), fun h i _ => h i⟩
theorem mem_keys {piece : PieceSet G → PMF Pair} {noise : Group G → PMF Pair} {k : Key G} : k ∈ (keys piece noise).support ↔
    ∃ x ξ, (∀ U, x U ∈ (piece U).support) ∧ (∀ X, ξ X ∈ (noise X).support) ∧ k = .of x ξ := by
  change k ∈ (PMF.bind _ fun x => PMF.bind _ fun ξ => PMF.pure (Key.of x ξ)).support ↔ _
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, mem_indep]
  exact ⟨fun ⟨x, a, ξ, b, e⟩ => ⟨x, ξ, a, b, e⟩, fun ⟨x, ξ, a, b, e⟩ => ⟨x, a, ξ, b, e⟩⟩
variable {D : Draws G}
/-- Each piece of a key comes from the sampler of pieces. -/
theorem mem_key {k : Key G} (h : k ∈ D.key.support) (U) : k.piece U ∈ (sure D.piece).support := by
  obtain ⟨x, _, a, -, rfl⟩ := mem_keys.1 h
  exact a U
theorem piece_of_pure {x : Pair} {k : Key G} (e : D.piece = pure (some x)) (h : k ∈ D.key.support) (U) : k.piece U = x := by
  have := mem_key h U
  rw [e, show (pure (some x) : PMF (Option Pair)) = some <$> pure x from (map_pure ..).symm, sure_some] at this
  exact (PMF.mem_support_pure_iff _ _).1 this
theorem mean_pos {α : Type} {p : PMF α} {g : α → ℝ≥0∞} {a} (m : a ∈ p.support) (h : 0 < g a) : 0 < mean p g :=
  (ENNReal.mul_pos m h.ne').trans_le (ENNReal.le_tsum (f := fun a => p a * g a) a)

theorem samplers_total (G : Sharing) (κ : Choice) (h1 : 0 ≤ κ.piece) (h2 : 0 < κ.nonce) (h3 : 0 ≤ κ.finer) (h4 : 0 < κ.d0) (W : Finset Pair) :
    ∃ D : Draws G, (∀ A v, (D.nonce A v).isSome) ∧ D.Near κ ∧ D.short = pure false ∧ D.short' = pure false ∧
      (∀ x ξ, (∀ U, x U ∈ (exactPiece G).support) → (∀ X : Group G, ξ X ∈ (exactNoise G #X.1).support) → Key.of x ξ ∈ D.key.support) ∧
      (∀ s : Checks G, (∀ i n, ∃ y ∈ s i n, y.2 ∈ Ball) → s ∈ D.checks.support) ∧
      (∀ A, ∀ y ∈ W, y ∈ (sure (G.ρ.coarse 0 G.ρ.NA A 0 0)).support → ∃ v ∈ D.coins.support, D.nonce A v = some y) ∧
      (∀ y ∈ W, ∀ A (r : Places G.ρ.m → Option (Vec 6 ℤ)), (∀ I, r I ∈ (Row.finer 0 A 0 0 y I).support) →
        ∃ v ∈ D.coins.support, ∀ I, D.finer A y I v = r I) ∧
      ∃ v ∈ D.coins.support, ∀ θ, κ.d0 ≤ min 1 (exp θ) → D.accept θ v := by
  obtain ⟨E, total, near, -, s, s', -, a, b, c⟩ := RimeCapped.Wit.samplers_total G.ρ κ h1 h2 h3 h4 W
  obtain ⟨pr, hE, hp⟩ := exists_pairs G.ρ
  refine ⟨{ E with piece := some <$> exactPiece G, pair := pr, noise := fun k => some <$> exactNoise G k },
    total, ⟨⟨?_, fun k _ => ?_⟩, near.nonce, near.finer, near.accept, hE⟩, s, s', fun x ξ hx hξ => mem_keys.2 ⟨x, ξ, fun U => ?_, fun X => ?_, rfl⟩,
    fun s hs => mem_each fun i => mem_each fun n => hp _ (hs i n), a, b, c⟩
  · exact (sure_some (exactPiece G)).symm ▸ close_self h1 _
  · exact (sure_some (exactNoise G k)).symm ▸ close_self h1 _
  · exact (sure_some (exactPiece G)).symm ▸ hx U
  · exact (sure_some (exactNoise G #X.1)).symm ▸ hξ X
theorem samplers_strong (G : Sharing) (κ : Choice) (h1 : 0 ≤ κ.piece) (h2 : 0 < κ.nonce) (h3 : 0 ≤ κ.finer) (h4 : 0 < κ.d0) (W : Finset Pair) :
    ∃ D : Draws G, D.Near κ ∧ D.short = pure false ∧ D.short' = pure false ∧
      (∀ x ξ, (∀ U, x U ∈ (exactPiece G).support) → (∀ X : Group G, ξ X ∈ (exactNoise G #X.1).support) → Key.of x ξ ∈ D.key.support) ∧
      (∀ s : Checks G, (∀ i n, ∃ y ∈ s i n, y.2 ∈ Ball) → s ∈ D.checks.support) ∧
      (∀ A, ∀ y ∈ W, y ∈ (sure (G.ρ.coarse 0 G.ρ.NA A 0 0)).support → ∃ v ∈ D.coins.support, D.nonce A v = some y) ∧
      (∀ y ∈ W, ∀ A (r : Places G.ρ.m → Option (Vec 6 ℤ)), (∀ I, r I ∈ (Row.finer 0 A 0 0 y I).support) →
        ∃ v ∈ D.coins.support, ∀ I, D.finer A y I v = r I) ∧
      ∃ v ∈ D.coins.support, ∀ θ, κ.d0 ≤ min 1 (exp θ) → D.accept θ v :=
  (samplers_total G κ h1 h2 h3 h4 W).imp fun _ h => h.2
theorem samplers : Samplers := fun G κ h1 h2 h3 h4 => (samplers_strong G κ h1 h2 h3 h4 ∅).imp fun _ h =>
  ⟨h.1, fun x ξ s hx hξ hs p => mean_pos (h.2.2.2.1 x ξ hx hξ) (mean_pos (h.2.2.2.2.1 s hs) (by rw [ind_pos p]; exact zero_lt_one))⟩
end RimeCapped.Any.Wit
