import MoulinTables.Witness.Sampled
import MoulinTables.Witness.Wire.Wins
import MoulinTables.Witness.Wire.Rows

/-! # Witnesses for the chains on messages: the premises are met, and the game can be won -/
noncomputable section
namespace MoulinTables.Wire.Witness.Chained
open Common Common.KeyOnly Function Classical Finset
open MoulinCores.Wire.Witness.Wins (rob one_call)
open MoulinTables.Witness (shownKey keysPass pr_zero large small chains_met)
variable {p : Profile}

/-- All premises of `Wire.JoinedNumbers` on profile, rings, chains and sets hold on the row 17 of 25 beside 8. -/
theorem wire_met : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs 17 d }
    p.Ok ∧ (∃ R : Rings p, R.Ok (MoulinCores.bits 256)) ∧ ∃ C' : Finset p.Party, #C' = p.f := by
  obtain ⟨d, fit, ok⟩ := chains_met large (by simp)
  refine ⟨d, fit, ok, ?_, ?_⟩
  · exact (rings_exist { large with dev := devs 17 d } 8 256 8 (by decide) (by decide) (show 2 * 8 + 1 ≤ 17 by decide) (show 17 ≤ 256 by decide)
      (show 25 ≤ 256 by decide) (show 25 + (8 + 1) ≤ 2 ^ 8 by decide)).imp fun _ h => h.1
  · exact (exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 8) (by simp)).imp fun _ h => h.2

/-- The joined game on messages can be won under each sampler. -/
theorem wire_shown_winnable (R : Rings p) (ν : Shares → PMF Pair) (C C' : Finset p.Party) (Q : ℕ) :
    0.66 ≤ Pr (gameShown ν C C' Q fun _ => thief R) := by
  have same : (gameShown ν C C' Q fun _ => thief R).Same (sample (ideal Stock.key) >>= ends) := by
    refine Prog.Same.right _ fun key => (Prog.Same.sample_const _ _).trans ?_
    have e : (moveWith (R := R) ν C C' Q key (.call .key fun _ => {}) ({}, {})).Same
        (pure ((shownKey key, none), { book := { key := shownKey key, keyed := True } }, {})) := by
      show (move (R := R) C C' Q key (.call .key fun _ => {}) ({}, {})).Same _
      rw [move, if_pos (by trivial), booked, Book.step, if_neg not_false, serve_map, vault, serve_call]
      simp only [Stays, if_true, map_eq_pure_bind]
      exact (Prog.Same.sample_pure _ _).trans (.refl _)
    refine ((one_call (A := Move.Reply (R := R)) (σ := Desk R × Vault p) Table.law (h := fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => moveWith ν C C' Q key x s)
      (fun _ _ => rfl) e fun r => rob r.1).left _).trans (.of_eq ?_)
    rw [bind_map_left]; rfl
  have e : Pr (gameShown ν C C' Q fun _ => thief R) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
    rw [MoulinCores.Hash.pr_same same, MoulinCores.Hash.pr_sample, ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      exact pr_ends (Stock.key_short s).1 (Stock.key_short s).2
  refine e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass
  rw [← mean_ind]; exact mean_ind_ne_top _ _

end MoulinTables.Wire.Witness.Chained
