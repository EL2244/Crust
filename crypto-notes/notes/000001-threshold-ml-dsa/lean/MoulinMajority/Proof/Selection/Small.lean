import MoulinMajority.Proof.Selection.SmallStep
import MoulinMajority.Proof.Selection.Wide
noncomputable section
namespace MoulinMajority
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem life_small {L K : Finset (Party G)} (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K) (hKon : K ⊆ G.members ρ)
    (hL : #L ≤ G.f ρ) (hK : #K + G.threshold ρ ≤ #(G.members ρ)) (hk : 2 * #K ≤ min (G.f ρ) (#(G.members ρ) - G.threshold ρ)) {n : ℕ}
    {p : Selector G} (h : History ρ L K n p) : n ≤ p.count ∧ p.wide = false ∧ ∀ i ∈ p.suspects, i ∈ L := by
  have hLon : #(L ∩ G.members ρ) ≤ G.f ρ := (card_le_card inter_subset_left).trans hL
  induction h with
  | start => exact ⟨Nat.zero_le _, rfl, by simp⟩
  | @picks m q z hl ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hI := life_inv hG hLon (life_univ hl)
    have hH := life_held wideNames hG hne hLK hKon hL hK hl
    have hc := count_le_bound hLK hI hH.queue h3
    rw [pick_small z hLK hK hI hH h2 (by omega)]
    exact ⟨h1, h2, h3⟩
  | signs _ ih => exact ih
  | @chance m q S z hl hS ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hI := life_inv hG hLon (life_univ hl)
    have hH := life_held wideNames hG hne hLK hKon hL hK hl
    obtain ⟨g1, g2, g3, -⟩ := note_small (y := ({} : Finding G)) (q.pick ρ z).1.failed hG hne hLK hK hk hI hH h2 h3
      (drawn_on hS (List.prefix_refl _) (pick_allowed hI hS).2) found_empty_true
    exact ⟨h1.trans g3, g1, g2⟩
  | @fails m q W S y z b hl hW hWS hSA hy ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hI := life_inv hG hLon (life_univ hl)
    have hH := life_held wideNames hG hne hLK hKon hL hK hl
    obtain ⟨g1, g2, -, g4⟩ := note_small b hG hne hLK hK hk hI hH h2 h3 (drawn_on hW hWS hSA) hy.on.1
    exact ⟨by have := g4 hy.on.2; omega, g1, g2⟩

theorem countSmall : CountSmall := by
  intro G ρ L K n p hG hne hLK hKon hL hK hk hlife
  have hk2 : 2 * #K ≤ min (G.f ρ) (#(G.members ρ) - G.threshold ρ) := by
    have := Nat.mul_div_le (min (G.f ρ) (#(G.members ρ) - G.threshold ρ)) 2; omega
  have hLon : #(L ∩ G.members ρ) ≤ G.f ρ := (card_le_card inter_subset_left).trans hL
  obtain ⟨h1, -, h3⟩ := life_small hG hne hLK hKon hL hK hk2 hlife
  have hI := life_inv hG hLon (life_univ hlife)
  have hH := life_held wideNames hG hne hLK hKon hL hK hlife
  exact h1.trans (count_le_bound hLK hI hH.queue h3)
end MoulinMajority
