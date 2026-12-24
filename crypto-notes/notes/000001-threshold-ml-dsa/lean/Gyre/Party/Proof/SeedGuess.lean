import Gyre.Party.Proof.SeedGuessPeek
/-! # Guess: the bound on guessed and colliding secrets -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} {a : ℕ}

abbrev All (p : Setup) (a : ℕ) := (Ix p a → Seed32) × (Fin p.N → Seed32) × (Fin p.N → Seed)
theorem marg₁ (G : (Ix p a → Seed32) → ℝ≥0∞) : mean (unif (All p a)) (fun z => G z.1) = mean (unif _) G := by
  rw [mean_unif_prod (fun z : All p a => G z.1)]; simp only [mean_const]
theorem marg₂ (G : (Fin p.N → Seed32) → ℝ≥0∞) : mean (unif (All p a)) (fun z => G z.2.1) = mean (unif _) G := by
  rw [mean_unif_prod (fun z : All p a => G z.2.1)]; simp only [mean_unif_prod (fun z : (Fin p.N → Seed32) × (Fin p.N → Seed) => G z.1), mean_const]
theorem marg₃ (G : (Fin p.N → Seed) → ℝ≥0∞) : mean (unif (All p a)) (fun z => G z.2.2) = mean (unif _) G := by
  rw [mean_unif_prod (fun z : All p a => G z.2.2)]; simp only [mean_unif_prod (fun z : (Fin p.N → Seed32) × (Fin p.N → Seed) => G z.2), mean_const]
variable {W : (Ix p a → Seed32) → Ix p a → Seed32} {Hid : Bool ⊕ Slot p.N → Prop}
  (w : ∀ b m j, Hid j → W b (m, j) = b (m, j))
include w
/-- One hidden half against a value that does not read it. -/
theorem half_le {m j} (hj : Hid j) (P : (Ix p a → Seed32) → Seed32 → Prop) (hP : ∀ b z, P (update b (m, j) z) = P b)
    (one : ∀ b x y, P b x → P b y → x = y) : mean (unif _) (fun b => ind (P b (W b (m, j)))) ≤ μ₁ :=
  coord_le (i := (m, j)) fun b => by simp only [w _ _ _ hj, update_self, hP]; exact one32 _ (one b)
theorem both_le {m j j'} (hj : Hid j) (hj' : Hid j') (ne : j ≠ j') (P : (Ix p a → Seed32) → Seed32 → Seed32 → Prop)
    (hP : ∀ b z, P (update b (m, j) z) = P b) (hP' : ∀ b z, P (update b (m, j') z) = P b)
    (one : ∀ b x y x' y', P b x y → P b x' y' → x = x' ∧ y = y') : mean (unif _) (fun b => ind (P b (W b (m, j)) (W b (m, j')))) ≤ μ₂ := by
  simp only [w _ _ _ hj, w _ _ _ hj']
  rw [mean_update (m, j)]
  simp only [update_self, hP, update_of_ne (show (m, j') ≠ (m, j) by simp [ne.symm])]
  rw [mean_comm, show (fun z => mean (unif (Ix p a → Seed32)) fun b => ind (P b z (b (m, j')))) = fun z =>
    mean (unif (Ix p a → Seed32)) fun b => mean (unif Seed32) fun y => ind (P b z y) from funext fun z => by
      rw [mean_update (m, j')]; simp only [update_self, hP'], mean_comm]
  refine mean_le _ fun b _ => ?_
  have := one64 (fun v => P b (lo v) (hi v)) fun v v' h h' => halves.symm.injective (Prod.ext (one b _ _ _ _ h h').1 (one b _ _ _ _ h h').2)
  rw [mean_halves] at this; simpa only [lo_glue, hi_glue] using this
omit w
def Hid₀ : Bool ⊕ Slot p.N → Prop | .inl _ => True | .inr j => j.hid ∧ j ≠ .session
def twins (p : Setup) (a : ℕ) : ℝ≥0∞ := p.N ^ 2 * μ₂ + (p.N ^ 2 * μ₁ + a ^ 2 * (μ₂ + (μ₂ + (μ₂ + (μ₂ + μ₂)))))
theorem twice_le (w : ∀ b m j, Hid₀ j → W b (m, j) = b (m, j)) (low : Fin p.N → Seed32) :
    mean (unif (All p a)) (fun z => ind (Twice (fun i => glue (low i) (z.2.1 i)) z.2.2 (toEarly (W z.1)))) ≤ twins p a := by
  have inj {K : Type} [Fintype K] [Nonempty K] {μ : ℝ≥0∞} (h : ∀ P : K → Prop, (∀ a b, P a → P b → a = b) → mean (unif K) (fun a => ind (P a)) ≤ μ) :
      mean (unif (Fin p.N → K)) (fun f => ind (¬ Injective f)) ≤ p.N ^ 2 * μ :=
    (mean_ind_mono (E' := fun f => ∃ i j, i ≠ j ∧ f i = f j) _ fun f _ c => by
      simp only [Injective, not_forall] at c; obtain ⟨i, j, e, n⟩ := c; exact ⟨i, j, n, e⟩).trans (pairs_le _ _ fun i j n =>
      coord_le (i := i) fun f => by simp only [update_self, update_of_ne n.symm]; exact h _ fun _ _ a b => a.trans b.symm)
  refine (mean_ind_or_le ..).trans (add_le_add ((marg₃ fun f => ind (¬ Injective f)).trans_le (inj one64)) ((mean_ind_or_le ..).trans
    (add_le_add (by simp only [hi_glue]; exact (marg₂ fun f => ind (¬ Injective f)).trans_le (inj one32)) (pairs_le _ _ fun m m' n => ?_))))
  have up (j j') (b : Ix p a → Seed32) (z) (h : Hid₀ j') : W (update b (m, j) z) (m', j') = W b (m', j') := by
    rw [w _ _ _ h, w _ _ _ h, update_of_ne (by simp [n.symm])]
  have two (j j' k k') (h : Hid₀ j) (h' : Hid₀ j') (g : Hid₀ k) (g' : Hid₀ k') (ne : j ≠ j') :
      mean (unif (All p a)) (fun z => ind (glue (W z.1 (m, j)) (W z.1 (m, j')) = glue (W z.1 (m', k)) (W z.1 (m', k')))) ≤ μ₂ :=
    (marg₁ fun b => ind (glue (W b (m, j)) (W b (m, j')) = glue (W b (m', k)) (W b (m', k')))).trans_le
      (both_le w h h' ne (fun b x y => glue x y = glue (W b (m', k)) (W b (m', k'))) (fun b z => by simp only [up _ _ _ _ g, up _ _ _ _ g'])
        (fun b z => by simp only [up _ _ _ _ g, up _ _ _ _ g']) fun _ _ _ _ _ a b =>
          Prod.mk.inj (halves.injective (a₁ := (_, _)) (a₂ := (_, _)) (a.trans b.symm)))
  have s {j : Slot p.N} (h : j.hid) (n : j ≠ .session) : Hid₀ (.inr j) := ⟨h, n⟩
  exact (mean_ind_or_le ..).trans (add_le_add (two (.inl false) (.inl true) (.inl false) (.inl true) trivial trivial trivial trivial (by simp))
    ((mean_ind_or_le ..).trans (add_le_add ((mean_ind_mono _ fun z _ c => congrArg halves c).trans
      (two (.inr (.batch false)) (.inr (.batch true)) _ _ (s trivial (by simp)) (s trivial (by simp)) (s trivial (by simp)) (s trivial (by simp)) (by simp)))
    ((mean_ind_or_le ..).trans (add_le_add (two (.inr (.hedgeSeed false)) (.inr (.hedgeSeed true)) (.inr (.hedgeSeed false)) (.inr (.hedgeSeed true))
      (s trivial (by simp)) (s trivial (by simp)) (s trivial (by simp)) (s trivial (by simp)) (by simp))
    ((mean_ind_or_le ..).trans (add_le_add (two (.inr (.hedge false)) (.inr (.hedge true)) (.inr (.hedge false)) (.inr (.hedge true))
      (s trivial (by simp)) (s trivial (by simp)) (s trivial (by simp)) (s trivial (by simp)) (by simp))
      (two (.inr (.hedge false)) (.inr (.hedge true)) (.inl false) (.inl true) (s trivial (by simp)) (s trivial (by simp)) trivial trivial (by simp)))))))))
end Gyre.Party.Seeds
