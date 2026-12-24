import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Projection.Main
import Sylvanite.Spec.Lemmas.Math.Projection.Suites
/-!
The projection lemma is nearly tight. A vector with one coefficient `b` and the zero mask pass when at most
`T2 / b²` rows of `R` meet that coefficient, which bounds the level that any proof can give.
-/
namespace Sylvanite.Witness.Projection
open Math.Projection Finset

/-- Exactly `k` of `J` entries are non-zero with probability at least `C(J, k) / 2^J`. -/
theorem count (J k : ℕ) : J.choose k * 2 ^ J ≤
    #{ρ : Fin J → Fin 1 → Bool × Bool | #{i | (ρ i 0).1 ≠ (ρ i 0).2} = k} := by
  let f : Finset (Fin J) × (Fin J → Bool) → Fin J → Fin 1 → Bool × Bool :=
    fun x i _ => (x.2 i, x.2 i ^^ decide (i ∈ x.1))
  have e : ∀ x i, (f x i 0).1 ≠ (f x i 0).2 ↔ i ∈ x.1 := fun x i => by
    simp only [f]; cases x.2 i <;> simp
  refine le_trans (by simp) (card_le_card_of_injOn f (s := powersetCard k univ ×ˢ univ) (fun x hx => ?_) fun x _ y _ h => ?_)
  · simpa [e] using hx
  · exact Prod.ext (Finset.ext fun i => by rw [← e, ← e, h]) (funext fun i => congrArg (fun g => (g i 0).1) h)

theorem level_le {J lam q B2 T2 b k : ℕ} (h : Sound J lam q B2 T2) (hb : B2 ≤ b ^ 2) (hq : 2 * b < q)
    (hk : k * b ^ 2 ≤ T2) : J.choose k * 2 ^ lam ≤ 2 ^ J := by
  classical
  have : NeZero q := ⟨by omega⟩
  have p := Sound.projection (κ := Fin J) (ι := Fin 1) (by simpa using h) isBin1_bits (fun _ => (b : ZMod q))
    (by simp [normSq, ZMod.valMinAbs_natCast_of_le_half (show b ≤ q / 2 by omega)]; exact_mod_cast hb) 0
  have c : (J.choose k * 2 ^ J : ℕ) / (4 ^ J : ℝ) ≤ (2 ^ lam)⁻¹ := by
    refine le_trans ?_ p
    rw [prob, show (Fintype.card (Fin J → Fin 1 → Bool × Bool) : ℝ) = 4 ^ J by simp]
    gcongr
    refine (count J k).trans (card_le_card fun ρ hρ => ?_)
    simp only [mem_filter, mem_univ, true_and] at hρ ⊢
    refine ⟨fun i => (((ρ i 0).1.toNat : ℤ) - (ρ i 0).2.toNat) * b, fun i => by simp [project], le_trans (le_of_eq ?_)
      (Int.ofNat_le.2 hk)⟩
    rw [← hρ, card_filter]; push_cast
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by cases (ρ i 0).1 <;> cases (ρ i 0).2 <;> simp
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),
    show (4 : ℝ) ^ J = 2 ^ J * 2 ^ J by rw [← mul_pow]; norm_num] at c
  have c' : J.choose k * 2 ^ J * 2 ^ lam ≤ 2 ^ J * 2 ^ J := by exact_mod_cast c
  exact Nat.le_of_mul_le_mul_right (by rwa [mul_right_comm] at c') (Nat.two_pow_pos J)

/-- No level above `e` holds for these rows, modulus and bounds. -/
theorem not_sound {J q B2 T2 : ℕ} (e : ℕ) (h : let b := (B2 - 1).sqrt + 1
      2 * b < q ∧ 2 ^ J < J.fast_choose (T2 / b ^ 2) * 2 ^ (e + 1)) {lam} (s : Sound J lam q B2 T2) : lam ≤ e := by
  by_contra n
  have := level_le s (Nat.le_of_pred_lt (Nat.lt_succ_sqrt' (B2 - 1))) h.1 (Nat.div_mul_le_self ..)
  rw [Nat.choose_eq_fast_choose] at this
  exact absurd h.2 (not_lt.2 ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))).trans this))

/-- In each suite the three projections, certified at level 202, admit no level above 216, 209 and 212. -/
theorem tight (s : SuiteId) {lam} :
    (Sound s.cl.J₀ lam s.P.q (s.P.B ^ 2) s.cl.T₀ → lam ≤ 216) ∧ (Sound s.cl.J₁ lam s.P.q (s.P.W ^ 2) s.cl.T₁ → lam ≤ 209) ∧
    (Sound s.key.J lam s.P.q s.key.C.B2.toNat s.key.T2 → lam ≤ 212) :=
  ⟨not_sound _ (by cases s <;> decide +kernel), not_sound _ (by cases s <;> decide +kernel),
    not_sound _ (by cases s <;> decide +kernel)⟩

theorem tight_P192T {lam} (h : Sound 264 lam 2146959361 3129714810000 31640000000000) : lam ≤ 205 :=
  not_sound _ (by decide +kernel) h

/-- With the first norm bound of P192T larger by a tenth, level 202 is false. -/
theorem wider_P192T : ¬ Sound 264 202 2146959361 3129714810000 34804000000000 := fun h =>
  absurd (not_sound 201 (by decide +kernel) h) (by decide)

end Sylvanite.Witness.Projection
