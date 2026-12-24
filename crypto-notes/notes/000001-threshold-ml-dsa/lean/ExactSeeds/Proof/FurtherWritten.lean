import ExactSeeds.Statement.Standard
import ExactSeeds.Proof.FurtherKey
import ExactSeeds.Proof.GameAsks
import Fips204.Proof.Fixed.Top
/-! # The online theorems against FIPS 204 as written -/
noncomputable section
namespace ExactSeeds.Proof
open Common Online Fips204

theorem written_arith {g θ v c a r m o h e n : ℝ} (t : 0 ≤ θ) (h1 : g ≤ θ * (v + h + e + n)) (h2 : v ≤ c - a + r + m + o) :
    g ≤ θ * (c + (-a + r + m + o) + h + e + n) := h1.trans (mul_le_mul_of_nonneg_left (by linarith) t)

/-- **FIPS 204 as written.** -/
theorem asWritten : Further.AsWritten := by
  intro X b S strong N L M B pre solver hs hd hL hb
  have t := pow_nonneg (zero_le_one.trans (Terms.one_le_theta S hd)) N
  have h1 := standardKey X.out (matrixOf X.G b) S N L M B pre solver hs hd
  have h2 := Fixed.forward X b strong false (N + M) _ hb
    (LowBits.Main.asks (Fixed.plain X b) pre solver M _ N (asks (Fixed.plain X b) S L N B hs))
  refine ⟨?_, h2.2⟩
  have h3 := h2.1
  rw [Nat.cast_add] at h3
  unfold Fixed.ideal at h3
  rw [hL] at h3
  cases strong
  · rw [if_neg Bool.false_ne_true] at h3 ⊢
    exact written_arith t h1.1 h3
  · rw [if_pos rfl] at h3 ⊢
    exact written_arith t h1.2 h3
end ExactSeeds.Proof
