import Common.Hops.Proof.Eval
import Common.OracleGames.Proof.Chains
import Common.Tools.Prog
import Rime.Estimates.Proof.KeyGeneration.Plan
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Keygen.Join
open Classical Finset Function Shared.Games Common
theorem near_add {a b c x e d : ℝ} (h : Near a b x e) (l : b ≤ c + d) : Near a c x (e + d) := chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl h
theorem near_near {a b c x x' e e' : ℝ} (h : Near a b x e) (h' : Near b c x' e') (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (he' : 0 ≤ e')
    (hx : 0 ≤ x') : Near a c (x + x') (e + e') := chains.2.1 _ _ _ _ _ _ _ hb (add_nonneg hc he') he hx h h'
theorem near_fin {a b x e y x' : ℝ} (ha : 0 ≤ a) (h : Near a b x e) (l : b + e ≤ y) (l' : x ≤ x') : a ≤ (√y + x') ^ 2 := by
  simpa using chains.2.2.2 _ _ _ _ ha (chains.2.2.1 a b y x x' e 0 (by linarith) l' h)
theorem hop_pos {v : Gains} (p : Pos v) (n b m s : ℕ) :
    0 ≤ v.hideX 1 n (b / 2 ^ s) ∧ 0 ≤ v.hideE 1 n (b / 2 ^ s) + m ^ 2 / (2 * 2 ^ s) :=
  ⟨((p 1 n).1 _ (by positivity)).1, add_nonneg ((p 1 n).1 _ (by positivity)).2.1 (by positivity)⟩
theorem near_hop {v : Gains} (p : Pos v) {n b m s : ℕ} {a l r x e : ℝ} (h : Near a l x e) (h' : Hop v n l r b m s) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (he : 0 ≤ e) : Near a r (x + v.hideX 1 n (b / 2 ^ s)) (e + (v.hideE 1 n (b / 2 ^ s) + m ^ 2 / (2 * 2 ^ s))) ∧
    0 ≤ e + (v.hideE 1 n (b / 2 ^ s) + m ^ 2 / (2 * 2 ^ s)) :=
  ⟨near_near h h' hl hr he (hop_pos p ..).2 (hop_pos p n b m s).1, add_nonneg he (hop_pos p ..).2⟩
theorem pos_under {v : Gains} (p : Pos v) (c : ℕ → ℕ) (n : ℕ) : Pos (v.under c n) := fun _ _ => p _ _
theorem sq_le {a b x : ℝ} (h : a ≤ b) (hx : 0 ≤ x) : (√a + x) ^ 2 ≤ (√b + x) ^ 2 :=
  pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_sqrt h]) 2
end Rime.Estimates.Keygen.Join
