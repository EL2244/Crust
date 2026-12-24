import HelpedWhiteout.Proof.TotalStep
/-! # The last response reads the key and the sum of the nonces, and the shares of corrupt parties are uniform -/
noncomputable section
namespace HelpedWhiteout.Sessions
open Common Common.Hop Classical Finset Function
open scoped ENNReal
namespace Total
variable {G : Setting}

/-- The shares on the left rebuild the key on the right, the states agree but for what is owed, and the tally holds. -/
structure Near (g : (z : Pt G) → Pt.Ans z) (a : (Given G × (Party G → Share G)) × Log G × Mid G) (b : (Given G × Pair) × Log G × Mid G) :
    Prop where
  given : b.1.1 = a.1.1
  key : ∀ S : Finset (Party G), G.T ≤ #S → ∑ j ∈ S, lagrange S j • a.1.2 j = modp b.1.2.1
  share : ∀ j ∈ G.C, a.1.1.share j = a.1.2 j
  state : ∃ ow, b.2 = (a.2.1, { a.2.2 with owed := ow })
  inv : a.2.1.Inv
  tally : ∃ part, Tally (ball g) a.1.2 a.2.1 a.2.2 part
theorem start_le (r : Rebuilds) (h : Hides) (hC : #G.C < G.T) (hp : G.N < G.p) (g : (z : Pt G) → Pt.Ans z)
    {φ : Given G × (Party G → Share G) → ℝ≥0∞} {φ' : Given G × Pair → ℝ≥0∞}
    (le : ∀ i F s, Near g ((i, F), .empty, .empty) ((i, s), .empty, .empty) → φ (i, F) ≤ φ' (i, s)) :
    avg dealt φ ≤ avg (keyed G.key) φ' := by
  refine (avg_bind ..).trans_le (le_trans (avg_le_avg fun a _ => ?_) (avg_bind ..).ge)
  refine (avg_bind ..).trans_le (le_trans (avg_le_avg fun s _ => ?_) (avg_bind ..).ge)
  have e := congrArg (avg · fun v => φ' (⟨a, image a.2 s, v⟩, s)) (h G hp G.C hC (modp s.1))
  refine (avg_bind ..).trans_le (le_trans ?_ (avg_map ..).ge)
  refine le_trans (avg_le_avg fun c _ => ?_) ((avg_map ..).symm.trans (e.trans (avg_map ..))).le
  exact (avg_pure ..).trans_le (le _ _ s ⟨rfl, r G hp (by omega) _ c, fun j m => if_pos m, ⟨_, rfl⟩, .empty, _, .empty⟩)
end Total
open Total in
theorem Plan.totals_of (r : Rebuilds) (h : Hides) : Plan.Totals := fun G hC hp w B => by
  have := countable (G := G)
  refine on_le Pt.law Near (fun g φ φ' le => map_le ?_) (fun g x a b φ φ' n le => map_le ?_) (fun g f a b n => ?_) B
  · rw [fixed_sample, fixed_sample]
    exact start_le r h hC hp g fun i F s n => le i _ _ n
  · obtain ⟨⟨i, F⟩, L, K⟩ := a
    obtain ⟨⟨i', s⟩, b⟩ := b
    obtain ⟨given, key, share, ⟨ow, state⟩, inv, part, tally⟩ := n
    cases given; cases state
    refine le_trans (avg_le_avg (F' := fun y => if y.2.1.Inv then φ (y.1, (i, F), y.2) else 0) fun y m => ?_)
      (step_le key share x ow inv tally fun y L' K' ow' part' t => ?_)
    · exact (if_pos (leaves_fixed g (step_inv _ x _ inv) y m)).ge
    · split_ifs with c
      exacts [le _ _ _ ⟨rfl, key, share, ⟨ow', rfl⟩, c, part', t⟩, zero_le]
  · obtain ⟨⟨i, F⟩, L, K⟩ := a
    obtain ⟨⟨i', s⟩, b⟩ := b
    obtain ⟨given, -, -, ⟨ow, state⟩, -⟩ := n
    cases given; cases state
    exact le_rfl
end HelpedWhiteout.Sessions
