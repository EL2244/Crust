import Refine.GlazeJoined.Statement.Chain
import Refine.GlazeJoined.Proof.Keys
import Refine.GlazeJoined.Proof.Pool
/-! # The premises on a signer are met -/
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_joined

theorem chains : Chains := by
  intro _ g A Φ w64 made
  refine ⟨fun named l e K plain h => ?_, fun set blocks q r x hq gave _ _ => ?_⟩
  · obtain ⟨none', some'⟩ := loads named l e w64
    obtain ⟨o, ho, row⟩ := spec_imp_exists (((lists w64).2 l).1 e.row)
    obtain _ | r := o
    · obtain ⟨a, b⟩ := none' ho
      rcases h with h | h <;> simp_all
    obtain ⟨-, isRow, num, frm⟩ := (row r).1 rfl
    obtain ⟨f, -, fol⟩ := spec_imp_exists (rowsHold.2.1 r isRow).1
    obtain ⟨a, b⟩ := some' r f ho (frm ▸ plain) fol
    have got : K.row = e.row ∧ K.form = r.form ∧ Tested r K := by
      rcases h with h | h
      · rw [h, spec_ok] at a
        cases hl : loaded r l f.check (bytes named.val) e True <;> rw [hl] at a <;> simp only [Told, Prod.mk.injEq] at a
        exact ⟨a.1.2.2.2.1, a.1.2.2.2.2.1, a.2.2.2⟩
      · rw [h, spec_ok] at b
        cases hl : loaded r l f.check (bytes named.val) e False <;> rw [hl] at b <;> simp only [Told, Prod.mk.injEq] at b
        exact ⟨b.1.2.2.2.1, b.1.2.2.2.2.1, b.2.2.2⟩
    refine ⟨fun s => ?_, fun v hv => (got.2.2.kappa v hv).trans (by norm_num)⟩
    have f1 : K.form = g.row.form := by
      have : formOf K.form = formOf g.row.form := s.2.1
      simp only [formOf, Prod.mk.injEq] at this
      have ext (a b : form.Form) (h1 : a.kind.val = b.kind.val) (h2 : a.level.val = b.level.val) : a = b := by
        cases a; cases b; simp only [form.Form.mk.injEq]; exact ⟨UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2⟩
      exact ext _ _ this.1 this.2
    have n1 : K.row.val = g.row.core.number.val := s.2.2.1
    have one := ((lists w64).2 ⟨r.form, alloc.vec.Vec.from [e.row] (by simp; scalar_tac), alloc.vec.Vec.new _⟩).1 e.row
    obtain ⟨o, -, one⟩ := spec_imp_exists one
    have e1 := (one r).2 ⟨by simp, isRow, num, rfl⟩
    have e2 := (one g.row).2 ⟨by simp, made.row.1, by rw [← n1, got.1], by rw [← f1, got.2.1]⟩
    exact Option.some.inj (e1.symm.trans e2) ▸ got.2.2
  · have := (Pooled.requests (by simp only [MoulinUnaided.Wire.Wide, Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from w64])).1 g A Φ set blocks made
    simp only [hq, spec_ok] at this
    exact gave.2.2 _ (by rw [this.2]) (by rw [this.2]) (by rw [this.2])

end Refine.GlazeJoined
