import MoulinTables.Statement.Two.Wire.Game
import MoulinTables.Witness.Wire.Wins

/-! # The game on messages in two rounds can be won

A forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It wins exactly as often as the key passes
its test. -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Common Common.KeyOnly Function Classical
open MoulinCores.Wire.Witness.Wins (rob one_call)
open MoulinTables.Witness (shownKey keysPass)
open MoulinTables.Wire.Witness (ends pr_ends)
variable {p : Profile}

/-- The forger on messages. -/
def thief (R : Rings p) : Player R (Bytes × Sig) :=
  call (R := Two (fun _ => Out) Move.Reply) (.inr (.call .key fun _ => {})) >>= fun r =>
    (rob r.1).via fun z => call (R := Two (fun _ => Out) Move.Reply) (.inl z)

/-- **The game on messages can be won,** exactly as often as a stock key passes the key test. -/
theorem winnable (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) :
    Pr (game C C' Q (thief R)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ Pr (game C C' Q (thief R)) := by
  have same : (game C C' Q (thief R)).Same (sample (ideal Stock.key) >>= ends) := by
    refine Prog.Same.right _ fun key => ?_
    have e : (move (R := R) C C' Q key (.call .key fun _ => {}) ({}, {})).Same
        (pure ((shownKey key, none), { book := { key := shownKey key, keyed := True } }, {})) := by
      rw [move, if_pos (by trivial), beside, Book.step, if_neg not_false, serve_map, vault, serve_call]
      simp only [Stays, if_true, map_eq_pure_bind]
      exact (Prog.Same.sample_pure _ _).trans (.refl _)
    refine ((one_call (A := Move.Reply (R := R)) (σ := Desk R × Vault p) Table.law (h := fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Q key x s)
      (fun _ _ => rfl) e fun r => rob r.1).left _).trans (.of_eq ?_)
    rw [bind_map_left]; rfl
  have e : Pr (game C C' Q (thief R)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
    rw [MoulinCores.Hash.pr_same same, MoulinCores.Hash.pr_sample, ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      exact pr_ends (Stock.key_short s).1 (Stock.key_short s).2
  refine ⟨e, e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _

end MoulinTables.Two.Wire.Witness
