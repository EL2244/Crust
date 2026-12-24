import MoulinMajority.Sealed.Adaptive.Late.Proof.SplitRare
/-! # A resharing splits a key only at a root of its coin, with late names -/
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Common Apart
open scoped ENNReal
set_option exponentiation.threshold 700
theorem splitsLate : SplitsLate := fun G α g A hG => by
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Finset (Party G), Apart.Covers D := ⟨_, covers_picked⟩
  refine (flag_le (lateOf (realHost g)) Stand.Spoils (spots G) (fun n => Hit n.1 (D n.2.1) (D n.2.2)) _
    (fun z b b' => b = true ∨ (∃ n ∈ spots G, b' n = true) ∨
      ∃ l, Front z.1 l ∧ Book g l z.1.fallen z.1.s ∧ l.Fits z.1.fallen ∧ Unrooted D l z.1.fallen z.1.s)
    (fun a z b b' i => ?_) (fun x z b b' i r hr => ?_) A (.init, ()) false (fun _ => false)
    (.inr (.inr ⟨_, front_init, book_init, nofun, nofun⟩))).trans ?_
  · split_ifs with h
    · rcases i with rfl | ⟨n, hn, e⟩ | ⟨l, F, B, fits, U⟩
      · cases h.1
      · exact le_trans (by rw [if_pos e]) (single_le_sum (f := fun n => if b' n = true then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hn)
      · exact absurd h.2.1 (unsplit hG F.tidy.bears hD B.told fits U)
    · exact zero_le
  · rcases i with rfl | ⟨n, hn, e⟩ | ⟨l, F, B, fits, U⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨n, hn, by simp [e]⟩)
    rw [lateOf, realHost_eq] at hr
    replace F := front_late (x := x) hG F
    rw [← late_fallen (x := x), ← late_s (x := x)] at B U
    rw [← late_fallen (x := x)] at fits
    simp only [← late_spoils (x := x) (z := z.1), ← hit_late (x := x) (z := z.1)]
    obtain ⟨z, ⟨⟩⟩ := z
    dsimp only at hr F B U fits ⊢
    generalize z.late x = z at hr F B U fits ⊢
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have w := went_of hy
    by_cases sp : z.Spoils y.2
    · exact .inl (by simp [sp])
    by_cases hit : ∃ n ∈ spots G, Hit n.1 (D n.2.1) (D n.2.2) z y.2
    · obtain ⟨n, hn, e⟩ := hit
      exact .inr (.inl ⟨n, hn, by simp [e]⟩)
    obtain ⟨l', F', T⟩ := F.step hG w
    have B' := B.turn hG F.tidy.bears T
    exact .inr (.inr ⟨l', F', B', T.fits w.fallen fits sp, U.step hG B.told F' B'.told w T fun n hn e => hit ⟨n, hn, e⟩⟩)
  · refine (sum_le_card_nsmul _ _ _ fun n _ => hit_rareL hG n.1 (hD.1 _) (hD.1 _) A).trans_eq ?_
    simp [spots, div_eq_mul_inv, sq]
end MoulinMajority.Adaptive.Late
