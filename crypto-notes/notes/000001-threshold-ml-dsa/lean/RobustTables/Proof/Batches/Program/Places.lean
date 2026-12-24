import RobustTables.Proof.Batches.Program.Values
import MoulinTables.Proof.Engine.Values

/-! # The places of a batch: roles and rounds -/
noncomputable section
namespace RobustTables.Batch.Wiring
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding upWire bitWire nonceWire differenceForm matching Rules
open MoulinCores.Run (quad squared)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : Request F} {L : F.Layout C C'}

/-- The place is a gate. -/
def Gate : F.Spot → Prop | .wide .. | .narrow .. | .toss .. | .cells .. => True | _ => False
/-- The place is in use. -/
def Uses (o : Request F) (y : F.Spot) : Prop := o.Has y.item ∧ (Shows y ∨ Gate y)
theorem role_idle {x} (hx : ¬ Uses o x) : (o.program L).role x = .idle := by
  cases x
  all_goals first | exact if_neg fun h => hx ⟨h, .inl trivial⟩ | exact if_neg fun h => hx ⟨h, .inr trivial⟩ | rfl
theorem role_square {r} (hx : o.Has (Root.item r)) : (o.program L).role (.square r) =
    .opened (L.panel (.square r)) (squared (rootWire r)) .fixed := if_pos hx
theorem role_wide {a i x} (hx : o.Has (true, a)) : (o.program L).role (.wide a i x) = .kept (L.panel (.wide a i x))
    (quad (G := F.setting C C') (F.nonceSlot a) (F.wide.gates.form x) (fun _ => ()) (wideWire a i)) := if_pos hx
theorem role_narrow {a i x} (hx : o.Has (true, a)) : (o.program L).role (.narrow a i x) = .kept (L.panel (.narrow a i x))
    (quad (G := F.setting C C') (F.nonceSlot a) (F.narrow.gates.form x) (fun _ => ()) (narrowWire a i)) := if_pos hx
theorem role_toss {a x} (hx : o.Has (false, a)) : (o.program L).role (.toss a x) = .kept (L.panel (.toss a x))
    (quad (G := F.setting C C') (F.kitSlot a) (F.kit.toss.form x) (fun _ => ()) (tossWire a)) := if_pos hx
theorem role_cells {a x} (hx : o.Has (false, a)) : (o.program L).role (.cells a x) = .kept (L.panel (.cells a x))
    (quad (G := F.setting C C') (F.kitSlot a) (F.kit.cells.form x) (fun _ => ()) (cellsWire a)) := if_pos hx
theorem role_lifted {l} (hx : o.Has (Lifted.item l)) : (o.program L).role (.lifted l) = .opened (L.panel (.lifted l))
    ⟨(liftedForm l).prods, parityWire (.mask l) :: (liftedForm l).lin⟩ .bare := if_pos hx
theorem role_difference {a} (hx : o.Has (false, a)) : (o.program L).role (.difference a) =
    .opened (L.panel (.difference a)) (differenceForm a) .bare := if_pos hx
theorem round_uses {x} (hx : Uses o x) : (o.program L).round x = x.round := by
  cases x
  all_goals first | exact if_pos hx.1 | exact hx.2.elim False.elim False.elim
theorem round_idle {x} (hx : ¬ Uses o x) : (o.program L).round x = 0 := by
  cases x
  all_goals first | exact if_neg fun h => hx ⟨h, .inl trivial⟩ | exact if_neg fun h => hx ⟨h, .inr trivial⟩ | rfl
variable (o L) in
/-- A place is idle, open and not covered, or kept. -/
theorem role_of (x) : (¬ Uses o x ∧ (o.program L).role x = .idle) ∨
    (Uses o x ∧ Shows x ∧ ¬ Gate x ∧ ∃ φ how, how ≠ .covered ∧ (o.program L).role x = .opened (L.panel x) φ how) ∨
    (Uses o x ∧ Gate x ∧ ¬ Shows x ∧ ∃ φ, (o.program L).role x = .kept (L.panel x) φ) := by
  by_cases hx : Uses o x
  swap
  · exact .inl ⟨hx, role_idle hx⟩
  refine .inr ?_
  cases x
  case square => exact .inl ⟨hx, trivial, id, _, .fixed, nofun, role_square hx.1⟩
  case lifted => exact .inl ⟨hx, trivial, id, _, .bare, nofun, role_lifted hx.1⟩
  case difference => exact .inl ⟨hx, trivial, id, _, .bare, nofun, role_difference hx.1⟩
  case cover => exact hx.2.elim False.elim False.elim
  all_goals exact .inr ⟨hx, trivial, id, _, if_pos hx.1⟩
theorem uses_of_role {x} (hx : (o.program L).role x ≠ .idle) : Uses o x := by_contra fun h => hx (role_idle h)
theorem formed {y} (hy : Uses o y) : (o.program L).Formed y := by
  unfold Program.Formed
  rcases role_of o L y with ⟨n, -⟩ | ⟨-, -, -, _, _, -, e⟩ | ⟨-, -, -, _, e⟩
  exacts [absurd hy n, by rw [e]; trivial, by rw [e]; trivial]
theorem opens_iff {y} : (∃ how, (o.program L).Opens y how) ↔ o.Has y.item ∧ Shows y := by
  rcases role_of o L y with ⟨n, e⟩ | ⟨u, k, -, _, _, -, e⟩ | ⟨-, -, k, _, e⟩
  · exact iff_of_false (fun ⟨_, _, _, e'⟩ => nomatch e.symm.trans e') fun z => n ⟨z.1, .inl z.2⟩
  · exact iff_of_true ⟨_, _, _, e⟩ ⟨u.1, k⟩
  · exact iff_of_false (fun ⟨_, _, _, e'⟩ => nomatch e.symm.trans e') fun z => k z.2
theorem not_covered {y} : ¬ (o.program L).Opens y .covered := fun ⟨_, _, e'⟩ => by
  rcases role_of o L y with ⟨-, e⟩ | ⟨-, -, -, _, _, n, e⟩ | ⟨-, -, -, _, e⟩ <;> cases e.symm.trans e'
  exact n rfl
theorem not_loose (y) : ¬ (o.program L).Loose y := fun ⟨_, _, _, e'⟩ => by
  rcases role_of o L y with ⟨-, e⟩ | ⟨-, -, -, _, _, -, e⟩ | ⟨-, -, -, _, e⟩ <;> cases e.symm.trans e'
theorem not_sum {x S a ws c b} : (o.program L).role x ≠ .sum S a ws c b := fun e' => by
  rcases role_of o L x with ⟨-, e⟩ | ⟨-, -, -, _, _, -, e⟩ | ⟨-, -, -, _, e⟩ <;> cases e.symm.trans e'
theorem not_note {x j v} : (o.program L).role x ≠ .note j v := fun e' => by
  rcases role_of o L x with ⟨-, e⟩ | ⟨-, -, -, _, _, -, e⟩ | ⟨-, -, -, _, e⟩ <;> cases e.symm.trans e'
theorem matched_iff {x} : (o.program L).Matched x ↔ o.Has x.item ∧ Gate x := by
  unfold Program.Matched
  rcases role_of o L x with ⟨n, e⟩ | ⟨-, -, k, _, how, n, e⟩ | ⟨u, k, -, _, e⟩ <;> rw [e]
  · exact iff_of_false id fun z => n ⟨z.1, .inr z.2⟩
  · cases how
    exacts [iff_of_false id fun z => k z.2, absurd rfl n, iff_of_false id fun z => k z.2]
  · exact iff_of_true trivial ⟨u.1, k⟩
/-- Only squares are fixed. -/
theorem opens_fixed {x} (hx : (o.program L).Opens x .fixed) : ∃ r, x = .square r ∧ o.Has r.item := by
  obtain ⟨u, k⟩ := opens_iff.1 ⟨_, hx⟩
  obtain ⟨_, _, e⟩ := hx
  cases x
  case square => exact ⟨_, rfl, u⟩
  case lifted => cases (role_lifted u).symm.trans e
  case difference => cases (role_difference u).symm.trans e
  all_goals exact k.elim
theorem pub_eq (e y) : (o.program L).pub e y = if o.Has y.item ∧ Shows y then e y else 0 := by
  unfold Program.pub
  rcases role_of o L y with ⟨n, e'⟩ | ⟨u, k, -, _, _, -, e'⟩ | ⟨-, -, k, _, e'⟩ <;> rw [e']
  exacts [(if_neg fun z => n ⟨z.1, .inl z.2⟩).symm, (if_pos ⟨u.1, k⟩).symm, (if_neg fun z => k z.2).symm]
theorem summed_zero (h e y) : (o.program L).summed h e y = 0 := by
  unfold Program.summed
  rcases role_of o L y with ⟨-, e'⟩ | ⟨-, -, -, _, _, -, e'⟩ | ⟨-, -, -, _, e'⟩ <;> rw [e']
theorem not_linked : ¬ (o.program L).Linked := Finset.not_nonempty_empty
/-- A batch with a nonce or a kit has a bare place. -/
theorem not_sealed (ho : o.Fits) : ¬ (o.program L).Sealed := fun s => by
  obtain ⟨⟨n, k, -⟩, -, h | h⟩ := ho
  · have := s (.lifted (.wide ⟨0, h.trans_le n⟩ 0 0))
    rwa [role_lifted (l := .wide ⟨0, h.trans_le n⟩ 0 0) h] at this
  · have := s (.difference ⟨0, h.trans_le k⟩)
    rwa [role_difference (a := ⟨0, h.trans_le k⟩) h] at this

/-- The replies that a place reads. -/
abbrev prior (o : Request F) (L : F.Layout C C') (y : F.Spot) (e : F.Values) : F.Values := (o.program L).before y.round e
theorem prior_eq {y z : F.Spot} (hy : Uses o y) (hr : y.round < z.round) (e) : prior o L z e y = e y :=
  before_apply _ e ((round_uses hy).trans_lt hr)

end RobustTables.Batch.Wiring
