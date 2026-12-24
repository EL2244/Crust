import OutsideTables.Known.Proof.Whole
import OutsideTables.Witness.Wins

/-! # The game with all streams can be won and lost, and known terms stand in its messages -/
noncomputable section
namespace OutsideTables.Wire.Known.Witness
open Common Common.KeyOnly Function Classical Finset
open OutsideTables.Witness (thiefOnMessages winnableOnMessages losableOnMessages heavy)
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (κ : (z : Table R) → z.Val)

/-- A forger with no bound on its work wins, and one that sets all hints never does. -/
theorem wonAndLost (A : Player R α) (msg : Bytes) :
    0.66 ≤ Pr (game C C' Cs Q κ (thiefOnMessages R)) ∧ Pr (game C C' Cs Q κ ((fun _ => (msg, heavy)) <$> A)) = 0 := by
  have e : shifted C Cs κ (thiefOnMessages R) = thiefOnMessages R := by
    have (c : P (Bytes × Sig)) (t) : (c.via fun z => call (R := Two (fun _ => Out) (Move.Reply (R := R))) (.inl z)).serve (shift C Cs κ) t =
        (·, t) <$> c.via fun z => call (R := Two (fun _ => Out) (Move.Reply (R := R))) (.inl z) := by
      rw [serve_via, ← serve_still]; exact congrArg (fun g => Prog.serve g c t) (funext₂ fun z B => serve_call ..)
    rw [shifted, thiefOnMessages, serve_seq, serve_call, show shift C Cs κ (.inr (.key fun _ _ => {})) (fun _ => none) =
      (·, fun _ => none) <$> call (R := Two (fun _ => Out) (Move.Reply (R := R))) (.inr (.key fun _ _ => {})) from rfl]
    simp only [bind_map_left, this]
    rw [_root_.map_bind]; exact congrArg _ (funext fun r => (Functor.map_map ..).trans (id_map' _))
  rw [same_game, same_game, e]
  refine ⟨(winnableOnMessages C C' Cs Q R).2, ?_⟩
  rw [shifted, serve_map, Functor.map_map]
  exact losableOnMessages C C' Cs Q _ msg
/-- The rows that an honest helper sends at enrolment are those of `Wire/Game` plus a term, which in the row of `s₁` is minus the stream toward the one corrupt signer of the set. -/
theorem terms_show {a : p.Helper} {j : p.Holder} {S : Finset p.Holder} (ha : a ∉ C) (hs : a ∈ R.senders (.enrol S) .key) (hj : S ∩ Cs = {j}) (m : Mine R) :
    ∃ u : Rows R, u .key = - κ (.rows (.enrol S)) .key a j ∧
      (enrol ∅ m a S : With R Bytes (fun _ => Out) _).via (reading C Cs κ) = (· + u) <$> enrol Cs m a S :=
  ⟨inRows Cs κ (.enrol S) a S, by rw [inRows, if_pos ⟨rfl, hs⟩, hj, sum_singleton], via_enrol ha m S⟩

end OutsideTables.Wire.Known.Witness
