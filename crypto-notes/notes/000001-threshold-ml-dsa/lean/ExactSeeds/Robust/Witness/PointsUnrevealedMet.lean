import ExactSeeds.Robust.Witness.PointsUnrevealed
/-! # The control on entries that are not revealed: its premises can be met

The first round of an audit among all four holders is the commit of its tally. On an attempt that closed at the count,
the tally has a row modulo `q`. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open RobustTools (Quad Claim Checks)
open Shares (Rg Seat Place Product Wire)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}

/-- At the sizes of the design some coin meets no node, in each ring. -/
theorem coin_far (z : G.Sized) (c : Rg) : ∃ y, ¬ SeedEngine.Meets (G.node c) y := by
  by_contra! all
  have := (card_le_card (show univ ⊆ (range 15).image (G.node c) from fun y _ => by
    obtain ⟨m, hm, e⟩ := all y
    exact mem_image.2 ⟨m, mem_range.2 hm, (sub_eq_zero.1 (by simpa using e)).symm⟩)).trans card_image_le
  rw [card_univ, card_range] at this
  cases c
  · exact absurd (z.two.trans this) (by norm_num)
  · exact absurd (z.short ▸ this) (by norm_num)
  · exact absurd (z.long ▸ this) (by norm_num [q])
/-- Each statement has a whole message whose coins meet no node and give each row the weight one. -/
theorem talk_exists (z : G.Sized) (S : G.accounts.Statement) :
    ∃ t : G.accounts.Talk, t.length = Checks.depth S + 2 ∧ ¬ Checks.Stops S t ∧ ∀ c p, Checks.omega t c p = 1 := by
  choose y hy using coin_far z
  refine ⟨List.replicate _ (0, fun c => ((1, 1), y c)), List.length_replicate, fun ⟨c, n, _, l, k⟩ => hy c ?_, fun c p => ?_⟩
  · rwa [Checks.coin, List.getElem?_eq_getElem l, List.getElem_replicate] at k
  · simp [Checks.omega]
/-- With all of `3f + 1` holders online, the first view of an audit holds the commit. -/
theorem auditing_check (t₀ : Vec 6 Fq) (y : Refusal Γ × G.Dg × G.Seen) (g) (full : 3 * Γ.f + 1 ≤ #y.1.req.O) :
    (auditing t₀ y [] g).check t₀ = some ((auditing t₀ y [] g).test .first 0) := by
  have v : (auditing t₀ y [] g).view = [.tick] := if_pos ⟨⟨0, 0, rfl⟩, fun c h => by
    have := h.1
    simp [Sight.folding, Sight.test, Sight.full, Sight.O, full] at this⟩
  have s : (auditing t₀ y [] g).step t₀ = .commit .first 0 0 := by
    rw [Sight.step, v]; rfl
  rw [Sight.check, s]
/-- **The premises can be met.** Among four holders with holder 0 corrupt there is an engine at the sizes of the design that meets all premises.
Let a party have sent the first round of an audit among all four, on an attempt that closed at the count. This round holds a commit, and its
entry modulo `q` is no item of an account. With an entry in its place it is one, the statement lies within the caps, and a whole message exists whose coins
meet no node and give the row a weight other than zero. -/
theorem unrevealed_met : ∃ G : Engine (holders 1), G.Fits ∧ G.Sized ∧
    ∀ (ρ : Rule) A t₀ (y : Refusal (holders 1) × G.Dg × G.Seen) g (m : G.Mem ρ) j msg V, y.1.req.O = univ → y.1.view.getLast? = some (.low V) → m.trail j = [⟨0, auditing t₀ y [] g, msg, none⟩] →
    (auditing t₀ y [] g).check t₀ ≠ none ∧ ¬ m.Has t₀ j .long (0, none) ∧ (∀ e, (holds m j 0 e).Has t₀ j .long (0, none)) ∧
      Capped (stated A t₀ m j 0 .long 0) ∧ ∃ t : G.accounts.Talk, t.length = Checks.depth (stated A t₀ m j 0 .long 0) + 2 ∧
        ¬ Checks.Stops (stated A t₀ m j 0 .long 0) t ∧ Checks.omega t .long (stated A t₀ m j 0 .long 0 .long).inner.length ≠ 0 := by
  obtain ⟨G, fits, z, -, -, capped⟩ := four_full 1 6
  refine ⟨G, fits, z, fun ρ A t₀ y g m j msg V o last tr => ?_⟩
  have k := auditing_check t₀ y g (by rw [o]; simp)
  have at0 : (m.trail j)[0]? = some ⟨0, auditing t₀ y [] g, msg, none⟩ := by rw [tr]; rfl
  obtain ⟨t, a, b, c⟩ := talk_exists z (stated A t₀ m j 0 .long 0)
  refine ⟨by simp [k], fun ⟨w, hw, n, _⟩ => n (by cases at0.symm.trans hw; rfl), fun e => ⟨_, holds_at at0 e, by simp, _, k, 0, .low 0, y.1, rfl, ?_⟩,
    capped ρ A t₀ _ j _ fun c => ?_, t, a, b, by simp [c]⟩
  · simp only [Refusal.Left, last]; trivial
  · by_cases e : c = .long
    · subst e
      simp [Mem.claim, lone, holds_at at0, k, Sight.needs, Claim.all, Claim.products, Sight.entryRow]
    · simp [Mem.claim, lone, e, Claim.all, Claim.products]
end ExactSeeds.Robust.Witness.Controls
