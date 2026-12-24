import LargeFew.Proof.Wire.Sampled

/-! # With exact draws the game with a sampler is the game on messages -/
noncomputable section
namespace LargeFew.Wire.Tie
open Common Common.KeyOnly Function Classical Finset Ends Sampling
open MoulinTables (Shares Shift Row)
open scoped ENNReal
theorem flip {α β : Type} (l : PMF α) (l' : PMF β) {f : α → ℝ≥0∞} {f' : β → ℝ≥0∞} (h : ∀ a, f a ≤ 1) (h' : ∀ a, f' a ≤ 1)
    (c : mean l (fun a => 1 - f a) ≤ mean l' fun b => 1 - f' b) : mean l' f' ≤ mean l f := by
  have e : mean l f + mean l (fun a => 1 - f a) = 1 := by
    rw [← mean_add, mean_congr _ (g' := fun _ => 1) fun a _ => add_tsub_cancel_of_le (h a), mean_const]
  have e' : mean l' f' + mean l' (fun a => 1 - f' a) = 1 := by
    rw [← mean_add, mean_congr _ (g' := fun _ => 1) fun a _ => add_tsub_cancel_of_le (h' a), mean_const]
  have t : mean l' (fun a => 1 - f' a) ≠ ⊤ := mean_ne_top _ fun _ => tsub_le_self
  exact (ENNReal.add_le_add_iff_right t).1 (e'.le.trans (e.ge.trans (add_le_add_right c _)))
/-- The other side of Shows: with a move from μ and then the exact draw as the sampler, and a stock key, the game with the sampler is won at least as often as Wire/Game. -/
theorem tie (p : Profile) (R : Rings p) (W : Type) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (μ : PMF Shift) (fake : PMF W) (A : W → Player R (Bytes × Sig))
    (fine : Fine R C Cs C') : Pr (game C C' Cs Q (moving μ (sample fake >>= A))) ≤
      Pr (gameShown (fun a => μ.bind (LargeTables.exactNoise p.dev a)) C C' Cs Q (LargeTables.beside fake) A) := by
  have z := Whole.lift (fun _ : Bytes => unif Out) (game C C' Cs Q (moving μ (sample fake >>= A))) (gameShown (blurred p μ) C C' Cs Q (LargeTables.beside fake) A) (pure False) (pure False)
    1 0 fun g => by
    refine le_trans ?_ ((mul_le_mul_right (le_self_add.trans le_self_add) _).trans le_self_add)
    rw [fixed_shown, fixed_game, one_mul]
    rw [show ∀ φ, mean (LargeTables.beside fake) φ = mean (ideal Stock.key) fun k => mean fake fun w => φ (k, w) from fun φ => by
      simp only [LargeTables.beside, bind, pure, mean_bind, mean_pure]]
    refine mean_mono _ fun key _ => ?_
    have e : score (wired g C C' Cs Q key) {} (moving μ (sample fake >>= A)) (fun y D => last g key y D.book) =
        mean fake fun w => score (wired g C C' Cs Q key) {} (moving μ (A w)) fun y D => last g key y D.book := by
      simp only [score, moving_eq, via_bind, via_sample, mean_lawWith_sample_seq]
    rw [e]
    refine mean_mono _ fun w _ => ?_
    refine flip _ _ (fun _ => last_le ..) (fun _ => last_le ..) ?_
    refine (late_mid (φ := fun y D => 1 - last g key y D.book) (A w) fun _ _ => tsub_le_self).trans ?_
    rw [mid_early (A w) fun y D => 1 - last g key y D.book]
    exact early_le fine (A w) (φ := fun y D => 1 - last g key y D.book) (fun _ _ => tsub_le_self) fun _ _ _ _ _ => rfl
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero, one_mul] at z
  simp only [← law_eq_lazy] at z
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) z
/-- So the two games are won equally often. -/
theorem tie_eq (p : Profile) (R : Rings p) (W : Type) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (μ : PMF Shift) (fake : PMF W) (A : W → Player R (Bytes × Sig))
    (fine : Fine R C Cs C') : Pr (gameShown (fun a => μ.bind (LargeTables.exactNoise p.dev a)) C C' Cs Q (LargeTables.beside fake) A) =
      Pr (game C C' Cs Q (moving μ (sample fake >>= A))) := by
  refine le_antisymm ?_ (tie p R W C C' Cs Q μ fake A fine)
  have := (shows p R W C C' Cs Q (fun a => μ.bind (LargeTables.exactNoise p.dev a)) μ 1 1 (LargeTables.beside fake) fake A fine
    (fun a x => by simp) (fun x => by simp)).1
  simpa using this
theorem _root_.LargeFew.Wire.ties : Ties := tie_eq
end LargeFew.Wire.Tie
