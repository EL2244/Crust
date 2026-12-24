-- Counterpart under static corruption: `MoulinHelped.Proof.LinkHideAll`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideFive
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideSix
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideOrder
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Shared.Games Common Shared.Gauss MoulinHelped.Adaptive.OnBytes.Linking.Hide

theorem hideName : HideName := fun G k C v N n b hv hN hn hb => by
  have card : Fintype.card (Hd (N + 1)) ≤ b := by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  have : Nonempty (layer (N + 1) false k).σ := ⟨(({ seeds := 0 }, {}), [])⟩
  have near := KemSeed.keys_atop (N := Common.Dig) (may (N + 1)) (fun _ : Rest => unif Stream) b
    (fun _ => (Finset.card_le_univ _).trans card) (layer (N + 1) false k) (w := 8) (Hide.profile false k) (Hide.steps false k) hv hN (n := n) (by omega)
  have dig : (Fintype.card Common.Dig : ℝ) = 2 ^ 512 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  have sq : (Fintype.card (Hd (N + 1)) : ℝ) ^ 2 / (2 * 2 ^ 512) ≤ (b : ℝ) ^ 2 / 2 ^ 513 := by
    rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' ..]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 card) 2) (by positivity)
  rw [dig] at near
  have up := (near.mono (le_max_right 0 _) (add_le_add (le_max_right 0 _) sq))
  exact (Real.sqrt_le_sqrt ((order_le k C).trans ((five_le k C hN (Nat.le_succ N)).trans (tail_le k C)))).trans
    (up.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (le_six k C hN (Nat.le_succ N)) le_rfl)) le_rfl))
end MoulinHelped.Adaptive.OnBytes.Linking
