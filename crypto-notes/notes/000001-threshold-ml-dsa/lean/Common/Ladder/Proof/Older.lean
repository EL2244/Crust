import Common.Ladder.Statement.Further
import Common.Ladder.Proof.Convolve
import Common.Tools.Mean
import Common.Tools.Norm
/-! # The forms with one oracle -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal

theorem second {Q α β γ : Type} {R : Q → Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : β → Prog Q R γ) :
    Same (sample (unif (α × β)) >>= fun a => f a.2) (sample (unif β) >>= f) := by
  rw [Ladder.unif_prod]
  exact (Same.sample_bind (unif α) (fun a => (unif β).map (a, ·)) _).trans
    ((Same.right _ fun a => Same.sample_map (unif β) (a, ·) _).trans (Same.sample_const (unif α) (sample (unif β) >>= f)))
theorem pr_same {p p' : P Prop} (h : Same p p') : Pr p = Pr p' :=
  (rom_pr p).symm.trans ((h.pr World.rom.env).trans (rom_pr p'))
theorem rom_matrix (f : Mat → P Prop) : World.rom.Pr (World.rom.matrix >>= fun a => f a.2) = Pr (sample (unif Mat) >>= f) :=
  (rom_pr _).trans (pr_same (second (α := Rho) f))
theorem box_eq (n w : ℕ) : box n w = modq <$> each _ fun _ => interval (-w) (2 * w) := by
  rw [← boxInt_eq, box, boxInt, pmf_map, pmf_map, pmf_map, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun v => funext fun i => ?_)
  simp only [modq, comp]; push_cast; ring
theorem olderForms : OlderForms := by
  refine ⟨fun p => (rom_pr p).symm, fun χ D => ?_, fun w1 w2 A => ?_, fun _ _ => rfl, fun N π1 π2 σ1 σ2 D => ?_⟩
  · unfold gap World.mlwe lwe
    refine congrArg abs (congrArg₂ _ ?_ (rom_matrix fun A => sample (unif _) >>= D A).symm)
    refine Eq.trans ?_ (rom_matrix fun A => sample χ >>= fun s => D A (image A s)).symm
    exact pr_same (Same.right _ fun A => Same.sample_map χ (image A) _)
  · rw [box_eq, box_eq, indep₂_eq]
    simp only [pmf_map, pmf_bind, pmf_pure, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    rfl
  · unfold gap World.hintMlwe
    refine congrArg abs (congrArg₂ _ ?_ ?_)
    · refine Eq.trans ?_ (rom_matrix fun A => sample (gauss₂ π1 π2) >>= fun s =>
        sample (hintsOf N (gauss₂ σ1 σ2) s) >>= fun h => D A (image A s, h)).symm
      refine pr_same (Same.right _ fun A => (Same.sample_bind _ _ _).trans (Same.right _ fun s => ?_))
      rw [if_pos trivial]
      exact (Same.sample_bind _ _ _).trans ((Same.sample_pure _ _).trans
        ((Same.sample_bind _ _ _).trans (Same.right _ fun h => Same.sample_pure _ _)))
    · refine Eq.trans ?_ (rom_matrix fun A => sample (gauss₂ π1 π2) >>= fun s => sample (unif (Vec 6 Fq)) >>= fun t =>
        sample (hintsOf N (gauss₂ σ1 σ2) s) >>= fun h => D A (t, h)).symm
      refine pr_same (Same.right _ fun A => (Same.sample_bind _ _ _).trans (Same.right _ fun s => ?_))
      rw [if_neg not_false]
      exact (Same.sample_bind _ _ _).trans (Same.right _ fun t =>
        (Same.sample_bind _ _ _).trans (Same.right _ fun h => Same.sample_pure _ _))
end Common.Ladder
