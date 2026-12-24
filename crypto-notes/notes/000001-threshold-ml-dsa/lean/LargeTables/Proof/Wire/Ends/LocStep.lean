import LargeTables.Proof.Wire.Ends.Loc

/-! # The calls of the book that ask nothing -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position)
open LargeTables.Signer.Using (baseOf tossed Valid Bound listed Lists)

variable {p : Profile} {C : Finset p.Party} {Q : ℕ} {D : Listing p → ℕ → Prop} {B : Book p}
/-! ## The pure calls -/
theorem still_none (e : B.key = none) {x : Call p} (hx : x ≠ .key) : still C Q B x = B := by
  cases x <;> first | exact (hx rfl).elim | simp only [still, Book.step, e, pure]
theorem still_act {k} (e : B.key = some k) {x : Call p} {r} (h : B.act C Q k x = .ret r) : still C Q B x = r.2 := by
  simp only [still, Book.step, e, h]
/-- Marks fade, no item is new, and the rest stays. -/
structure Calm (C : Finset p.Party) (D : Listing p → ℕ → Prop) (B B' : Book p) : Prop where
  fades : Fades C D B B'
  (key : B'.key = B.key) (made : B'.made = B.made) (committed : B'.committed = B.committed) (signed : B'.signed = B.signed)
  old : ∀ j y, B'.mark j y ≠ none → B.mark j y ≠ none
theorem Calm.refl (h : Loc C D B) : Calm C D B B := ⟨.grow h rfl rfl rfl (fun _ e => e) fun _ e => e, rfl, rfl, rfl, rfl, fun _ _ e => e⟩
theorem Calm.leave {j n keep} (f : Fades C D B (B.leave j n keep)) : Calm C D B (B.leave j n keep) :=
  ⟨f, rfl, rfl, rfl, rfl, fun l y e => by rw [Signer.Using.leave_mark] at e; grind⟩
theorem Calm.one {j y m T} (e : B.mark j y ≠ none) (f : Fades C D B { B.setMarks j (update (B.mark j) y (some m)) with took := T }) :
    Calm C D B { B.setMarks j (update (B.mark j) y (some m)) with took := T } :=
  ⟨f, rfl, rfl, rfl, rfl, fun l z a => by
    change (B.setMarks j _).mark l z ≠ none at a
    rw [Signer.Using.setMarks_mark] at a; grind⟩
theorem Loc.calm (h : Loc C D B) {x : Call p} (hx : (∃ j a w, x = .take j a w) ∨ (∃ j n, x = .close j n) ∨ (∃ j y, x = .spend j y) ∨ ∃ j, x = .restart j) :
    Calm C D B (Wire.still C Q B x) := by
  cases e : B.key with
  | none => rw [still_none e (by rintro rfl; simp at hx)]; exact .refl h
  | some k =>
    rcases hx with ⟨j, a, w, rfl⟩ | ⟨j, n, rfl⟩ | ⟨j, y, rfl⟩ | ⟨j, rfl⟩ <;> rw [still_act e rfl] <;> dsimp only
    · split_ifs with e
      · exact .one (by simp [e.1]) (Fades.one h _ (h.honest j _ (by simp [e.1])) (by simp [e.1]) (by simp [e.1]) (by rintro a ⟨⟩ _; exact e.2))
      · exact .refl h
    · exact .leave (.close h ..)
    · split
      · exact .leave (.close h ..)
      · next m a e =>
        exact .one (T := B.took) (by simp [e])
          (Fades.one h B.took (h.honest j _ (by simp [e])) (fun n z => a n (Option.some.inj (e.symm.trans z))) (fun _ => rfl) (by simp))
      · exact .refl h
    · refine ⟨.restart h j, rfl, rfl, rfl, rfl, fun l z a => ?_⟩
      change (B.setMarks j _).mark l z ≠ none at a
      rw [Signer.Using.setMarks_mark] at a; grind
/-- A release sends, may note a record, and with no chain forgets the list. -/
theorem still_release {k} (e : B.key = some k) {j n numbers count o} (ho : B.next j n numbers count = some o) :
    ∃ ρ, let B₁ := { B.send j n o with records := ρ }
      Wire.still C Q B (.release j n numbers count) = if p.chain then B₁ else B₁.leave j n fun _ => False := by
  rw [still_act e rfl, ho]
  simp only [Option.elim]
  cases (B.send j n o).records n with
  | none => exact ⟨_, rfl⟩
  | some r =>
    by_cases z : (B.send j n o).Agreed C o.view ∧ r.true ∧ o.view.numbers = r.numbers.map (·.2)
    · simp only [if_pos z]; exact ⟨_, rfl⟩
    · simp only [if_neg z]; exact ⟨_, rfl⟩

end LargeTables.Wire.Ends
