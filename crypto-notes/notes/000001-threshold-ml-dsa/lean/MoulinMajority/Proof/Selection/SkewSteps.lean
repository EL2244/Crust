import MoulinMajority.Proof.Selection.Mid
import MoulinMajority.Proof.Selection.SkewPlan
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem regAcc_congr {K : Finset (Party G)} {p q : Selector G} {r : ℕ} (h1 : p.blamed = q.blamed) (h2 : p.queue = q.queue)
    (h3 : p.suspects = q.suspects) (h4 : p.disputes = q.disputes) (h : RegAcc ρ K r p) : RegAcc ρ K r q := by
  have hm : p.marked = q.marked := by unfold Selector.marked; rw [h1, h2, h3]
  have hc : p.count = q.count := count_congr h1 h2 h3 h4
  rcases h with ⟨hl, hr⟩ | ⟨D, fam, hL, hr⟩
  · exact Or.inl ⟨by rw [← hm, ← h4]; exact hl, by rw [← hc]; exact hr⟩
  · refine Or.inr ⟨D, fam, ⟨by rw [← hm, ← h4]; exact hL.stable, hL.len, fun A hA => ?_, hL.skewed⟩, hr⟩
    obtain ⟨hd, hx | hp⟩ := hL.mem A hA
    · exact ⟨hd, Or.inl (by rw [← hm]; exact hx)⟩
    · exact ⟨hd, Or.inr (by rw [← h4]; exact hp)⟩

theorem regAcc_zero (K : Finset (Party G)) (p : Selector G) : RegAcc ρ K 0 p := by
  by_cases h : (apart (among p.disputes p.marked)).length < #(G.members ρ) - G.threshold ρ - #K
  · exact Or.inl ⟨h, Nat.zero_le _⟩
  · refine Or.inr ⟨(apart (among p.disputes p.marked)).take (#(G.members ρ) - G.threshold ρ - #K), [], ⟨rfl, ?_, by simp, by simp⟩, by simp⟩
    rw [List.length_take]; omega

theorem regAcc_failed {K : Finset (Party G)} {p : Selector G} {r : ℕ} (b : Bool) (h : RegAcc ρ K r p) :
    RegAcc ρ K r { p with failed := b } := regAcc_congr (p := p) rfl rfl rfl rfl h
theorem regAcc_failed_clean {K : Finset (Party G)} {p : Selector G} {r : ℕ} (b : Bool) (h : RegAcc ρ K r (clean p)) :
    RegAcc ρ K r (clean { p with failed := b }) := regAcc_congr (p := clean p) rfl rfl rfl rfl h

theorem pick_skew {L K : Finset (Party G)} {n : ℕ} {p : Selector G} (z : Search G) (hI : p.Inv ρ L) (hH : p.Held ρ K)
    (hm : SkewMode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) K n p) :
    SkewMode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) K n (p.pick ρ z).1 := by
  obtain ⟨f1, f2, f3, f4⟩ := pick_fields (ρ := ρ) p z
  have f5 := (pickInv G ρ L p z hI).2.2.1
  have f6 := (pickInv G ρ L p z hI).2.2.2
  rcases hm with ⟨hw, hs, hn, hr⟩ | ⟨hw, hs, hd⟩ | ⟨hs, hnw, n0, hn0, hn0n, hr⟩
  · have hp : p.prep ρ = narrowed ρ p := prep_eq fun h => h.1 hs
    have hc : (p.pick ρ z).1.count = p.count := count_congr f5 (by rw [f1, hp]; rfl) (by rw [f4, hp]; rfl) f6
    refine Or.inl ⟨by rw [f3, hp]; simp [narrowed, hw], by rw [f4, hp]; exact hs, by rw [hc]; exact hn, ?_⟩
    exact regAcc_congr f5.symm (by rw [f1, hp]; rfl) (by rw [f4, hp]; rfl) f6.symm hr
  · by_cases ht : p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < p.count
    · rw [pick_turn z ht]
      obtain ⟨g1, g2, g3, g4⟩ := pick_fields (ρ := ρ) (turned p) z
      have g5 := (pickInv G ρ L (turned p) z (turned_inv hI)).2.2.1
      have g6 := (pickInv G ρ L (turned p) z (turned_inv hI)).2.2.2
      have hp : (turned p).prep ρ = narrowed ρ (turned p) := prep_eq fun h => h.1 rfl
      refine Or.inr (Or.inr ⟨by rw [g4, hp]; rfl, fun hw' => ?_, ?_⟩)
      · rw [g3, hp] at hw'; simp [narrowed, turned] at hw'; rw [g5]; exact hw'
      · rcases hd with ⟨hn, hk⟩ | ⟨-, h1, hr⟩
        · exact ⟨n, hk, le_rfl, by simpa using regAcc_zero (ρ := ρ) K _⟩
        · refine ⟨1, by omega, h1, regAcc_congr (p := clean p) g5.symm (by rw [g1, hp]; rfl) (by rw [g4, hp]; rfl) g6.symm hr⟩
    · have hp : p.prep ρ = narrowed ρ p := prep_eq ht
      have hc : (p.pick ρ z).1.count = p.count := count_congr f5 (by rw [f1, hp]; rfl) (by rw [f4, hp]; rfl) f6
      have hcc : (clean (p.pick ρ z).1).count = (clean p).count :=
        count_congr f5 (show (p.pick ρ z).1.queue = p.queue by rw [f1, hp]; rfl) rfl f6
      refine Or.inr (Or.inl ⟨by rw [f3, hp]; simp [narrowed, hw], by rw [f4, hp]; exact hs, ?_⟩)
      rcases hd with ⟨hn, hk⟩ | ⟨hk, h1, hr⟩
      · exact Or.inl ⟨by rw [hc]; exact hn, hk⟩
      · exact Or.inr ⟨by rw [hc]; exact hk, h1, regAcc_congr (p := clean p) (q := clean (p.pick ρ z).1) f5.symm
          (show p.queue = (p.pick ρ z).1.queue by rw [f1, hp]; rfl) rfl f6.symm hr⟩
  · have hp : p.prep ρ = narrowed ρ p := prep_eq fun h => h.1 hs
    refine Or.inr (Or.inr ⟨by rw [f4, hp]; exact hs, fun hw' => ?_, n0, hn0, hn0n,
      regAcc_congr f5.symm (by rw [f1, hp]; rfl) (by rw [f4, hp]; rfl) f6.symm hr⟩)
    rw [f3, hp] at hw'
    by_cases hpw : p.wide = true
    · simp [narrowed, hpw] at hw'; rw [f5]; omega
    · rw [f5]; exact hnw (by simpa using hpw)

end MoulinMajority.Bound
