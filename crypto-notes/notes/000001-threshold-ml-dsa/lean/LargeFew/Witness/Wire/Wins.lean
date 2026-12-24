import LargeFew.Statement.Wire.Game
import OutsideTables.Witness.Wins

/-! # The game on messages can be won and lost -/
noncomputable section
namespace LargeFew.Witness
open Common Common.KeyOnly Function Classical LargeFew.Wire
open MoulinCores.Wire.Witness.Wins (rob one_call)
open MoulinTables (KeyTest)
open MoulinTables.Witness (shownKey pr_zero)
open OutsideTables.Witness (pr_game heavy heavy_refused)
variable {p : Profile} {α : Type} (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ)

/-- A forger with no bound on its work asks for the key, finds a short key for t and signs the empty message. -/
def thiefOnMessages (R : Rings p) : Player R (Bytes × Sig) := call (R := Two (fun _ => Out) Move.Reply) (.inr (.call .key)) >>= fun r =>
  (rob r).via fun z => call (R := Two (fun _ => Out) Move.Reply) (.inl z)
/-- **The game on messages can be won,** exactly as often as a stock key passes the key test. -/
theorem winnableOnMessages (R : Rings p) : Pr (Wire.game C C' Cs Q (thiefOnMessages R)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧
    0.66 ≤ Pr (Wire.game C C' Cs Q (thiefOnMessages R)) := by
  refine pr_game (Prog.Same.right _ fun key => ?_)
  have e : (move (R := R) C C' Cs Q key (.call .key) {}).Same (pure (shownKey key, { book := { key := shownKey key, keyed := True } })) := by
    rw [move, if_pos (show Wire.Plain (p := p) .key from trivial), booked, Book.step, if_neg not_false, serve_map, vault, serve_call]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    exact (Prog.Same.sample_pure _ _).trans (.refl _)
  refine ((one_call (A := Move.Reply (R := R)) (σ := Desk R) Table.law
    (h := fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Cs Q key x s)
    (fun _ _ => rfl) e rob).left _).trans (.of_eq ?_)
  rw [bind_map_left]; rfl
/-- **It can be lost.** -/
theorem losableOnMessages {R : Rings p} (A : Player R α) (msg : Bytes) : Pr (Wire.game C C' Cs Q ((fun _ => (msg, heavy)) <$> A)) = 0 :=
  pr_zero fun H a ha => by
    obtain ⟨key, -, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
    obtain ⟨r, hr, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
    rw [aside, serve_map, serve_map, Functor.map_map, Threshold.Witness.fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr
    exact heavy_refused H _ _ a ha

end LargeFew.Witness
