import AllLive.Proof.Plan.Facts
import Common.Tools.Norm
/-! # A piece that passes comes back from its packed bytes -/
noncomputable section
namespace AllLive.Proof
open Classical Common

theorem coef_bound {x : Pair} (h1 : size x.1 ≤ 7) (h2 : size x.2 ≤ 7) (j : ℕ) : -7 ≤ coef x j ∧ coef x j ≤ 7 := by
  unfold coef
  split_ifs with a b
  · have : |x.1 ⟨j, a⟩| ≤ 7 := by exact_mod_cast (size_le_iff_abs.1 h1) ⟨j, a⟩
    exact abs_le.1 this
  · have : |x.2 ⟨j - 1280, b⟩| ≤ 7 := by exact_mod_cast (size_le_iff_abs.1 h2) ⟨j - 1280, b⟩
    exact abs_le.1 this
  · omega

/-- The byte of two small coefficients. -/
theorem pack_val {x : Pair} (h1 : size x.1 ≤ 7) (h2 : size x.2 ≤ 7) (p : Fin 1408) :
    (pack x p).val = ((coef x (2 * p) + 7).toNat) + 16 * ((coef x (2 * p + 1) + 7).toNat) := by
  obtain ⟨a1, a2⟩ := coef_bound h1 h2 (2 * p)
  obtain ⟨b1, b2⟩ := coef_bound h1 h2 (2 * p + 1)
  have ea : (coef x (2 * p) + 7) % 16 = coef x (2 * p) + 7 := Int.emod_eq_of_lt (by omega) (by omega)
  have eb : (coef x (2 * p + 1) + 7) % 16 = coef x (2 * p + 1) + 7 := Int.emod_eq_of_lt (by omega) (by omega)
  unfold pack; rw [ea, eb]
  simp only [Fin.val_ofNat]
  apply Nat.mod_eq_of_lt; omega

theorem unpack_coef {x : Pair} (h1 : size x.1 ≤ 7) (h2 : size x.2 ≤ 7) (j : ℕ) (hj : j < 2816) :
    (((pack x) (.ofNat _ (j / 2))).val / 16 ^ (j % 2) % 16 : ℕ) - (7 : ℤ) = coef x j := by
  have hp : (Fin.ofNat 1408 (j / 2)).val = j / 2 := by simp only [Fin.val_ofNat]; omega
  rw [pack_val h1 h2, hp]
  obtain ⟨a1, a2⟩ := coef_bound h1 h2 (2 * (j / 2))
  obtain ⟨b1, b2⟩ := coef_bound h1 h2 (2 * (j / 2) + 1)
  rcases Nat.mod_two_eq_zero_or_one j with e | e
  · have : 2 * (j / 2) = j := by omega
    rw [this] at a1 a2 ⊢; rw [e, pow_zero, Nat.div_one]; omega
  · have : 2 * (j / 2) + 1 = j := by omega
    rw [this] at b1 b2 ⊢; rw [e, pow_one]; omega

theorem packs : Packs := by
  intro r x ok hx
  have h : size x.1 ≤ 7 ∧ size x.2 ≤ 7 := by
    obtain ⟨-, -, hk⟩ := hx
    have := ok.packs
    cases e : r.kind <;> rw [e] at hk <;> dsimp only at hk
    · exact ⟨hk.1.trans this, hk.2.trans (by norm_num)⟩
    · exact ⟨hk.1.trans (by norm_num), hk.2.trans (by norm_num)⟩
  unfold unpack
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · dsimp only; rw [unpack_coef h.1 h.2 j (by omega)]; simp [coef, j.2]
  · dsimp only; rw [unpack_coef h.1 h.2 (1280 + j) (by omega)]
    simp only [coef]; rw [dif_neg (by omega), dif_pos (by omega)]; exact congrArg x.2 (Fin.ext (by simp))
end AllLive.Proof
