import ShiftedCoinsLeftoverHash
/-! Lemma 15(b) as stated, its use with a blinded digest, and a function that reads its own shift. -/
namespace ShiftedCoins
open Classical
/-- shifts uniform and independent of the tape give challenges uniform and independent of it -/
theorem shift_uniform {Ω F : Type*} [AddGroup F] [Fintype Ω] [Fintype F] {n : ℕ} (H : Hash Ω F n)
    (ν : Ω → ℝ) : TV (push (fun x : Ω × (Fin n → F) => (x.1, coins H x.1 x.2)) fun x => ν x.1 * unif (Fin n → F))
      (fun y => ν y.1 * unif (Fin n → F)) = 0 := by
  rw [shift_tv_eq]; simp [TV]
/-- (a) and (b) together: the digest is a s t + g r, for a blinder r whose image g r has chi^2 at most δ -/
theorem blinded_shift {Y Tp R F : Type*} [AddGroup F] [AddGroup Y] [Fintype Y] [Fintype Tp] [Fintype R]
    [Fintype F] {n : ℕ} (a : (Fin n → F) → Tp → Y) (g : R → Y) (w : R → ℝ) (δ : ℝ)
    (h : chi2 (push g w) ≤ δ) (wT : Tp → ℝ) (hT : ∀ t, 0 ≤ wT t) (hs : ∑ t, wT t = 1)
    (H : Hash (Y × Tp) F n) :
    TV (push (fun x : Tp × (Fin n → F) × R =>
          ((a x.2.1 x.1 + g x.2.2, x.1), coins H (a x.2.1 x.1 + g x.2.2, x.1) x.2.1))
          (fun x => wT x.1 * (unif (Fin n → F) * w x.2.2)))
       (fun y => (wT y.1.2 * unif Y) * unif (Fin n → F)) ≤ (1/2) * Real.sqrt δ :=
  shift_blinder_le (fun s r t => a s t + g r) wT hT hs w (fun _ _ => unif Y) H _
    fun t => lawHS_close a g w δ h t
/-- a function that also reads the shift can cancel it: the challenge is then constant -/
theorem reads_shift : TV (push (fun s : B2 => -s + s) fun _ => unif B2) (fun _ => unif B2) = 1 / 2 := by
  have h : ∀ f : B2 → ℝ, ∑ a, f a = f 0 + f 1 := fun f => Fin.sum_univ_two f
  simp only [TV, push, unif, h, neg_add_cancel, ZMod.card]
  norm_num
end ShiftedCoins
#print axioms ShiftedCoins.shift_uniform
#print axioms ShiftedCoins.reads_shift
#print axioms ShiftedCoins.blinded_shift
