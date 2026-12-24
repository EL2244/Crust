import Pingo.Game.Wire.CostSteps
import Pingo.Game.Inner.Ledger.Lookup

/-! # Pingo: a pool pays for the openings of its blocks

The rules open the state of each signer in each block once. So the attempts of all openings are at most 17 times those of all pools. -/
noncomputable section
namespace Pingo.Game.Cost
open Classical Finset Function
open Common Ledger
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge} {l : Ledger Γ} {x : Inner Γ}

/-- Each content names a block of its pool. -/
def Placed (l : Ledger Γ) : Prop := ∀ ct p b, l.content ct = some (p, b) → ∃ L ∈ l.layout p, b < L.blocks
/-- The attempts of a block, if the state of the signer is not open. -/
def closed (l : Ledger Γ) (z : Dig × Serial × Place Γ) : ℕ :=
  (l.layout z.1).elim 0 fun L => if z.2.1 < L.blocks ∧ ¬ l.Opened z.1 z.2.1 z.2.2 then L.size else 0
/-- The attempts of all openings that can still come. -/
def owed (l : Ledger Γ) : ℝ≥0∞ := if Placed l then (∑ z, closed l z : ℕ) else ⊤
def pooled : Inner Γ → ℕ | .pool _ L => L.blocks * L.size | _ => 0
def opens (l : Ledger Γ) : Inner Γ → ℕ | .opens ct .. => (l.place ct).elim 0 (·.2.2.size) | _ => 0

theorem owed_nil : owed ([] : Ledger Γ) = 0 := by
  have : Placed ([] : Ledger Γ) := fun _ _ _ h => by simp at h
  simp only [owed, if_pos this, closed, layout_nil, Option.elim_none, sum_const_zero, Nat.cast_zero]
theorem layout_stays (h : l.Allows C T pick x) (a : x.Ans) {p L} (e : l.layout p = some L) : layout (⟨x, a⟩ :: l) p = some L := by
  by_cases c : ∃ q M, x = .pool q M
  · obtain ⟨q, M, rfl⟩ := c
    rw [layout_hit, if_neg, e]; rintro rfl; exact absurd (e.symm.trans h) (Option.some_ne_none _)
  · rwa [layout_skip _ fun h => c ⟨_, _, h⟩]
theorem place_stays (h : l.Allows C T pick x) (a : x.Ans) {ct y} (e : l.place ct = some y) : place (⟨x, a⟩ :: l) ct = some y := by
  obtain ⟨p, b, L⟩ := y
  refine place_some.2 ⟨?_, layout_stays h a (place_some.1 e).2⟩
  by_cases c : ∃ u q M, x = .content u q M
  · obtain ⟨u, q, M, rfl⟩ := c
    rw [content_hit, if_neg, (place_some.1 e).1]; rintro rfl; exact absurd (e.symm.trans h.1) (Option.some_ne_none _)
  · rw [content_skip _ fun h => c ⟨_, _, _, h⟩, (place_some.1 e).1]
theorem placed_stays (h : l.Allows C T pick x) (a : x.Ans) (e : Placed l) : Placed (⟨x, a⟩ :: l) := fun ct p b u => by
  suffices ∃ L ∈ l.layout p, b < L.blocks from this.imp fun L v => ⟨layout_stays h a v.1, v.2⟩
  by_cases c : ∃ u q M, x = .content u q M
  · obtain ⟨v, q, M, rfl⟩ := c
    rw [content_hit] at u; split_ifs at u
    · cases u; exact h.2
    · exact e _ _ _ u
  · exact e _ _ _ (by rwa [content_skip _ fun h => c ⟨_, _, _, h⟩] at u)
theorem closed_le (h : l.Allows C T pick x) (a : x.Ans) (z : Dig × Serial × Place Γ) (e : layout (⟨x, a⟩ :: l) z.1 = l.layout z.1) :
    closed (⟨x, a⟩ :: l) z ≤ closed l z := by
  unfold closed; rw [e]
  rcases l.layout z.1 with _ | L
  · exact le_rfl
  · simp only [Option.elim_some]
    split
    · rename_i u
      rw [if_pos ⟨u.1, fun ⟨ct, M, y, v, v'⟩ => u.2 ⟨ct, M, y, place_stays h a v, v'.cons⟩⟩]
    · exact Nat.zero_le _
/-- **An allowed call.** -/
theorem owed_step (s : Small Γ) (h : l.Allows C T pick x) (a : x.Ans) :
    owed (⟨x, a⟩ :: l) + opens l x ≤ (17 * pooled x : ℕ) + owed l := by
  by_cases e : Placed l
  swap; · simp only [owed, if_neg e, add_top, le_top]
  rw [owed, owed, if_pos e, if_pos (placed_stays h a e), ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
  by_cases c : ∃ q M, x = .pool q M
  · obtain ⟨q, M, rfl⟩ := c
    have : ∑ z : Dig × Serial × Place Γ, (if z.1 = q then if z.2.1 < M.blocks then M.size.val else 0 else 0) ≤ 17 * (M.blocks * M.size) := by
      rw [Fintype.sum_prod_type, sum_eq_single q (fun p _ u => sum_eq_zero fun _ _ => if_neg u) (fun u => (u (mem_univ _)).elim),
        Fintype.sum_prod_type_right]
      simp only [if_true, sum_below, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ s.T
    refine le_trans ?_ (add_le_add this le_rfl)
    rw [← sum_add_distrib, show opens l (.pool q M) = 0 from rfl, add_zero]
    refine sum_le_sum fun z _ => ?_
    split
    · rename_i u
      refine le_trans ?_ (Nat.le_add_right ..)
      simp only [closed, layout_hit, if_pos u.symm, Option.elim_some]
      split
      · rw [if_pos (And.left ‹_›)]
      · exact Nat.zero_le _
    · exact (closed_le h a z (by rw [layout_hit, if_neg (Ne.symm ‹_›)])).trans (Nat.le_add_left ..)
  have k (z) := closed_le h a z (layout_skip _ fun h => c ⟨_, _, h⟩)
  refine le_trans ?_ (Nat.le_add_left ..)
  by_cases c' : ∃ ct j y, x = .opens ct j y
  · obtain ⟨ct, j, y, rfl⟩ := c'
    obtain ⟨-, ⟨p, b, L⟩, u, v, -⟩ := h
    obtain ⟨u1, u2⟩ := place_some.1 u
    obtain ⟨L', w1, w2⟩ := e _ _ _ u1
    obtain rfl : L = L' := Option.some.inj (u2.symm.trans w1)
    have a1 : closed l (p, b, j) = L.size := by simp only [closed, u2, Option.elim_some]; exact if_pos ⟨w2, v⟩
    have a2 : closed (⟨.opens ct j y, a⟩ :: l) (p, b, j) = 0 := by
      simp only [closed, show layout (⟨.opens ct j y, a⟩ :: l) p = some L from u2, Option.elim_some]
      exact if_neg fun t => t.2 ⟨ct, L, y, u, a, List.mem_cons_self⟩
    rw [← sum_erase_add univ _ (mem_univ (p, b, j)), ← sum_erase_add univ (closed l) (mem_univ (p, b, j)), a1, a2, add_zero]
    simp only [opens, show l.place ct = _ from u, Option.elim_some]
    exact add_le_add (sum_le_sum fun z _ => k z) le_rfl
  · have : opens l x = 0 := by cases x <;> first | rfl | exact (c' ⟨_, _, _, rfl⟩).elim
    rw [this, add_zero]; exact sum_le_sum fun z _ => k z
/-- The same, with one bound for all answers. -/
theorem owed_split (s : Small Γ) (h : l.Allows C T pick x) :
    ∃ c, (∀ a, owed (⟨x, a⟩ :: l) ≤ c) ∧ c + opens l x ≤ (17 * pooled x : ℕ) + owed l :=
  ⟨(17 * pooled x : ℕ) + owed l - opens l x, fun a => ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top _) (owed_step s h a),
    (tsub_add_cancel_of_le (le_add_self.trans (owed_step s h (Classical.arbitrary _)))).le⟩
end Pingo.Game.Cost
