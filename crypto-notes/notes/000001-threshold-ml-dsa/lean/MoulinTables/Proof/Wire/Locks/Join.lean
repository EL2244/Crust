import MoulinTables.Proof.Wire.Locks.Defs

/-! # The step from pads to locks, from its parts -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (blur_test)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C' : Finset p.Party}

theorem blur_eager (x : Op R) (S : Side R) : Blur (Cell.law R) (onCells C' true x S) (onCells C' false x S) := by
  cases x with
  | secrets v | hash z | kit κ => exact MoulinCores.Blur.refl _
  | own y | «open» v U | test κ j k => simp only [onCells, if_true, bind_assoc, pure_bind, Bool.false_eq_true, if_false]; exact MoulinCores.Blur.drop _ _
theorem win_eager (E : Ops R Prop) : win₂ C' true E = win₂ C' false E := by
  have := blur_test (ν := Cell.law R) (blur_eager (C' := C')) E {} (fun _ => none) fun r => pure r.1
  have e (a : Prop) (T : Cells R) : lazy (Cell.law R) (pure a : Code R Prop) T True = ind a := by
    rw [← mean_ind_true]; exact mean_pure _ _
  simp only [e] at this; exact this
theorem lose_eager (E : Ops R Prop) : lose₂ C' true E = lose₂ C' false E :=
  blur_test (ν := Cell.law R) (blur_eager (C' := C')) E {} (fun _ => none) fun r => anyTrue r.2.log

theorem stepLocks_of (a : Swap) (b : Forms) (c : Moves) (d : Rare) : StepLocks := fun p R C C' ε D h' m ok rings sub card hD => by
  have F : Fine (R := R) C C' ε := ⟨ok, rings, sub, card⟩
  have pos : 0 ≤ ε := le_trans (by positivity) rings.large.1
  obtain ⟨e₁, e₂, o, calls⟩ := b p R C C' D
  have r := d p R C C' ε _ _ F (calls h' m hD)
  obtain ⟨w, l⟩ := c p R C C' ε (absorb D) F
  have s₁ := (a p R C' _ (o (absorb D)).1).1
  have s₂ := (a p R C' _ (o (absorb D)).2).2
  rw [win_eager, lose_eager] at s₁ s₂
  rw [e₁, e₂]
  refine (toReal_le_add_ofReal (b := win₁ (around (lockO C C') (absorb D))) (e := 2 * (h' + m) * ε) (mean_ind_ne_top _ _) (by positivity) ?_)
  have : ENNReal.ofReal (2 * (h' + m) * ε) = (h' + m : ℕ) * .ofReal ε + (h' + m : ℕ) * .ofReal ε := by
    rw [← two_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← Nat.cast_add, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
  rw [this, ← add_assoc]
  exact s₁.trans (add_le_add (w.trans (s₂.trans (add_le_add le_rfl r))) (l.trans r))

end MoulinTables.Wire.Locks
