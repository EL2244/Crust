import MoulinTables.Statement.Two.Wire.Sampled
import MoulinTables.Witness.Sampled
import MoulinTables.Witness.Two.Wire.Wins
import MoulinTables.Witness.Two.Wire.Rings
import MoulinTables.Witness.Two.Rows

/-! # Witnesses for the chains on messages in two rounds: the premises are met, and the game can be won -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness.Chained
open Common Common.KeyOnly Function Classical Finset
open MoulinCores.Wire.Witness.Wins (rob one_call)
open MoulinTables.Witness (shownKey keysPass chains_serve)
open MoulinTables.Wire.Witness (ends pr_ends)
open MoulinTables.Two.Witness (large middle rows_ok row)
variable {p : Profile}

/-- All premises of `JoinedNumbers` on profile, rings, chains and sets hold on the rows 17 of 25 beside 8, on nine slots, and 7 of 10 beside 3, on four. -/
theorem wire_met : ∀ x ∈ [(large, 9), (middle, 4)], ∃ d : Chains, ChainsFit d ∧ let p : Profile := { x.1 with dev := devs x.1.row.n d }
    p.Ok ∧ p.dev = devs p.row.n d ∧ (∃ R : Rings p, R.Ok (MoulinCores.bits 256) ∧ AsInText R 256 x.2) ∧ ∃ C' : Finset p.Party, #C' = p.f := by
  have some (p : Profile) (h : p.f ≤ p.N) : ∃ C' : Finset p.Party, #C' = p.f :=
    (exists_subset_card_eq (s := univ) (by simpa using h)).imp fun _ h => h.2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_⟩
  · obtain ⟨d, fit, ok⟩ := chains_serve.2 large rows_ok.1
    exact ⟨d, fit, ok, trivial, rings_exist { large with dev := devs large.row.n d } 8 256 8 (by decide) le_rfl (show 2 * 8 + 1 ≤ 17 by decide)
      (show 17 ≤ 256 by decide) (show 2 * 8 + 1 ≤ #(univ : Finset (Fin 25)) by decide) (show 25 ≤ 30 by decide) (show Nat.Prime 101 by norm_num)
      (show 25 + (8 + 1) ≤ 2 ^ 8 by decide), some _ (show 8 ≤ 25 by decide)⟩
  · obtain ⟨d, fit, ok⟩ := chains_serve.2 middle rows_ok.2.1
    exact ⟨d, fit, ok, trivial, rings_exist { middle with dev := devs middle.row.n d } 8 256 3 (by decide) le_rfl (show 2 * 3 + 1 ≤ 7 by decide)
      (show 7 ≤ 256 by decide) (show 2 * 3 + 1 ≤ #(univ : Finset (Fin 10)) by decide) (show 10 ≤ 30 by decide) (show Nat.Prime 151 by norm_num)
      (show 10 + (3 + 1) ≤ 2 ^ 8 by decide), some _ (show 3 ≤ 10 by decide)⟩

/-- The joined game on messages in two rounds can be won under each sampler. -/
theorem wire_shown_winnable (R : Rings p) (ν : Shares → PMF Pair) (C C' : Finset p.Party) (Q : ℕ) :
    0.66 ≤ Pr (gameShown ν C C' Q fun _ => thief R) := by
  have same : (gameShown ν C C' Q fun _ => thief R).Same (sample (ideal Stock.key) >>= ends) := by
    refine Prog.Same.right _ fun key => (Prog.Same.sample_const _ _).trans ?_
    have e : (moveWith (R := R) ν C C' Q key (.call .key fun _ => {}) ({}, {})).Same
        (pure ((shownKey key, none), { book := { key := shownKey key, keyed := True } }, {})) := by
      show (move (R := R) C C' Q key (.call .key fun _ => {}) ({}, {})).Same _
      rw [move, if_pos (by trivial), beside, Book.step, if_neg not_false, serve_map, vault, serve_call]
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

end MoulinTables.Two.Wire.Witness.Chained
