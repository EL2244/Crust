import Graupel.Keygen.Joins.Witness.Tools
import Graupel.Keygen.Joins.Proof.Stores
import Graupel.Keygen.Joins.Proof.Engine.Top
import Graupel.Keygen.Joins.Proof.Wire.Top
import Graupel.Witness.IdealKeygen.Premise
/-! # The ideal game: stores agree, and the test on shares bites -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Finset Function Common Whole
open Graupel.Control (sure_bind sure_map sure_skip chance_zero)
open Stores (ideal_zero)
variable {T N : ℕ} {C : Finset Party} {D : Type}

theorem agree : Agree := ⟨fun _ _ _ _ => ideal_zero, fun T N C loads D A qH M a b c d =>
  ideal_zero (T := T) (N := N) (C := C) _ ▸ Whole.Joins.Top.toIdeal T N C loads D _ _ A qH M a b c d,
  fun Λ T N C loads A qH q M a b c d => ⟨(Links.Joins.onRandom Λ T N C loads _ _ A qH q M d a b).trans (add_le_add_left (by
      have := Whole.Joins.Top.toIdeal T N C loads _ _ _ _ _ _ a b c (Links.Joins.costs Λ T N C loads _ _ A qH q M d)
      rwa [ideal_zero, show ((qH + 3 * M : ℕ) : ℝ) + M = qH + 4 * M by push_cast; ring] at this) _),
    ideal_zero (T := T) (N := N) (C := C) _ ▸ Links.Joins.toIdeal_of Whole.Joins.Top.toIdeal Λ T N C loads _ _ A qH q M d a b c⟩⟩

theorem naming_game (c) (d : Naming D) {i} (hi : i ∈ honest N C) : Ideal.game T N C _ call Joins.seeds (naming c d i) =
    IdealKeygen.tiedKeys Joins.seeds >>= fun κ => sample (unif (Party × Party → Key)) >>= fun _ =>
      (fun κ => Ideal.Stage.Passes T N C (.storing κ d {i}) ∧ True) <$> sample (c.draw κ) := by
  unfold Ideal.game Ideal.play
  rw [via_self, LawfulMonad.bind_assoc]
  refine bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans (bind_congr fun K => ?_)
  exact congrArg (Prog.draw _) (funext fun κ' => congrArg (fun u : Ideal.Stage D × List (Stored D) => Prog.ret (u.1.Passes T N C ∧ True))
    (if_pos (And.intro hi (notMem_empty i))))
theorem tested : Tested := fun T N C D c d i hi few => by
  refine ⟨fun e => ?_, fun many j hj x ne e => ?_⟩ <;> rw [Ideal.chance, naming_game c d hi]
  · have pass (κ : Keys) : (Ideal.Stage.Passes T N C (.storing κ d {i}) ∧ True) = Tamper.Short (d.change.moved κ) := by
      refine propext ⟨fun h => h.1.2.1, fun h => ⟨⟨singleton_nonempty i, h, fun U _ size => ?_⟩, trivial⟩⟩
      simp only [Naming.share, e, Pi.zero_apply, add_zero]
      exact away_sum (M := RQ) few size.ge (ringElement κ.ok)
    simp only [pass]
    exact (Prog.Same.right _ fun κ => Prog.Same.sample_const _ _).pr _
  · refine chance_zero _ fun g => sure_skip fun _ => sure_skip fun _ => sure_map.2 fun κ _ h => ?_
    obtain ⟨U, sub, m, size⟩ := set_with (Nat.zero_lt_of_lt few) many hj
    have := h.1.2.2 U sub size
    simp only [Naming.share, e] at this
    exact moved_ne (M := RQ) ne ((congrArg (· + lagrange U j • x) (away_sum (M := RQ) few size.ge (ringElement κ.ok))).symm.trans
      ((sum_single (M := RQ) m (fun i => Tamper.away C i • ringElement κ.ok) x).symm.trans this))
theorem passable : Passable := fun T N C D o i hi few => by
  obtain ⟨c, -, rare⟩ := Graupel.IdealKeygen.Control.drawable ⟨0, by simp⟩
  refine ⟨c, ?_⟩
  rw [(tested T N C D c _ i hi few).1 rfl, sub_le_comm, ← Env.pr_not]
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [Env.law_true]
  refine mean_le _ fun _ _ => ?_
  rw [mean_lawWith_map, mean_lawWith_seq]
  refine mean_le _ fun κ _ => le_trans ?_ (rare κ.1)
  rw [← bind_pure_comp, mean_lawWith_sample_seq]
  simp only [mean_lawWith_pure]
  rw [← mean_ind]
  exact mean_ind_mono _ fun κ' _ h s => h (by simpa [Naming.change, Tamper.Change.moved, Tamper.Change.table] using s)
end Graupel.Keygen.Joins.Control
