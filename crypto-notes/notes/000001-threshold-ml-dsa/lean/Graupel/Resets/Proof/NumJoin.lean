import Graupel.Adaptive.Whole.Proof.Natural
import Graupel.Adaptive.Whole.Proof.SignCount
import Graupel.Proof.Top.NumSizes
import Graupel.Resets.Proof.Plan
/-! # Graupel under copies: the hops add up to the bound, and the counts of the reductions' calls -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common Graupel.Proof Graupel.Falls
open _root_.Real (one_le_rpow rpow_le_rpow)
open Common (Sends)

set_option exponentiation.threshold 600 in
/-- The sum of the terms of all hops lies below the bound, for q oracle calls and M other moves. -/
theorem numbers {p out ε all core S q M : ℝ} (one : p ≤ 1) (c0 : 0 ≤ out) (e0 : 0 ≤ ε) (a0 : 0 ≤ all) (k0 : 0 ≤ core) (S0 : 0 ≤ S)
    (q0 : 0 ≤ q) (M0 : 0 ≤ M) {n q₁ m k k' s : ℝ} (hn : n = 2 * q + 2 ^ 22 * M + 2 ^ 66) (h1 : q₁ = q + 3) (hm : m = 2 ^ 13 * M)
    (hk : k = q + 2 ^ 15 * (M + 2)) (hk' : k' = q₁ + 2 ^ 8 * (m + 2)) (hs : s = q₁ + 148 * m + 4614)
    (inner : s ≤ 2 ^ 256 → S ≤ splitFactor * (all + 1.25 * (s + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 + rejection core))
    (main : p ≤ out + 1 / 2 ^ 257 + 2 * (k * (k - 1) / 2 / 2 ^ 512) + (ε + 1 / 2 ^ 193 + (1.04 * S) ^ (4095 / 4096 : ℝ) +
      (q₁ + m) / 2 ^ 441 + (k' / 2 ^ 319 + 1 / 2 ^ 250 + k' * (k' - 1) / 2 / 2 ^ 512) + (q₁ + 112 * m) / 2 ^ 256)) :
    p ≤ bound n ε out all core := by
  have j := rejection_nonneg k0
  have n0 : 2 ^ 66 ≤ n := by linarith
  unfold bound
  rcases le_total (2 ^ 256) n with top | top
  · have : 1 ≤ n / 2 ^ 255 := (one_le_div (by positivity)).2 (by linarith)
    have := one_le_rpow (x := 1.048 * (all + n / 2 ^ 255 + rejection core)) (z := 4095 / 4096) (by linarith) (by norm_num)
    linarith
  have square {x : ℝ} (x0 : 0 ≤ x) (l : x ≤ n / 2) : x * (x - 1) / 2 / 2 ^ 512 ≤ n / 2 ^ 259 := by
    have : x * (x - 1) ≤ n / 2 * 2 ^ 255 :=
      (mul_le_mul_of_nonneg_left (by linarith) x0).trans (mul_le_mul_of_nonneg_right l (by positivity))
    linarith
  have s0 : 0 ≤ s := by linarith
  have Z0 : 0 ≤ all + 1.25 * (s + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 + rejection core := by positivity
  have f : 1.04 * splitFactor ≤ 1.048 := by norm_num [splitFactor]
  have u := rpow_le_rpow (by positivity) ((mul_le_mul_of_nonneg_left (inner (by linarith)) (by norm_num)).trans
    ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right f Z0))) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have v := square (x := k) (by linarith) (by linarith)
  have v' := square (x := k') (by linarith) (by linarith)
  generalize k * (k - 1) / 2 / 2 ^ 512 = a at main v
  generalize k' * (k' - 1) / 2 / 2 ^ 512 = a' at main v'
  generalize (1.04 * S) ^ (4095 / 4096 : ℝ) = b at main u
  refine (fold (δ := n / 2 ^ 255 - 1.25 * (s + 2 ^ 66) / 2 ^ 256 - 1 / 2 ^ 197) (c := 1.048) (θ := 4095 / 4096) one (by positivity)
    (by linarith) Z0 (by norm_num) (by norm_num) (by norm_num) ?_).trans (add_le_add_right (rpow_le_rpow (by linarith) ?_ (by norm_num)) _)
  all_goals linarith
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {A : Adversary E} {q M : ℕ}
/-- The weight of the calls that reach the ideal signer. -/
theorem central_costs (h1 : Fronted) (h2 : Imitated) (h3 : Sums.Paid) (b : Bounded A q M) (d s g i) :
    Proof.Whole.Costs (Signer.Call.rate d s g) (central F T N C A i)
      (3 * d + (d * (q + 3) + (40 * d + 3 * (35 * d + g)) * (2 ^ 13 * M) + (3 * d + 128 * (35 * d + g)) + 0)) :=
  let c := h1 E F T N C A q M b
  Signer.costs_run (h3 E T d s g) (h2 E F T N C _ _ _ d s _ c.1 c.2) i
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Proof.Whole.Costs in
theorem joined : Joined := fun h E F T N C ε A q M k l l' t e0 right b => by
  obtain ⟨c1, c2⟩ := h.fronted E F T N C A q M b
  have all (i) : Law.Calls (fun _ => true) ((front F T N C).run A i) (1 * (q + 3) + 1 * (2 ^ 13 * M)) :=
    (costs_of_two (c1 i) (c2 i)).calls fun x => by split_ifs <;> rfl
  have low (i) := (central_costs (F := F) (T := T) (N := N) (C := C) h.fronted h.imitated h.paid b 1 1 1 i).calls Signer.le_rate
  have m0 := h.outer E F T N C A q M t l l' b k
  have m1 := h.mirrors E F T N C A k t l l'
  have m1' := h.entered E F T N C k.late ((front F T N C).run A) t l l'
  have m2 := h.gates E F T N C k.late _ t l l' _ _ c1 c2
  have m3 := h.seals E F T N C k.late _ t l l' _ _ c1 c2
  have m4 := h.waits E F T N C k.late ((front F T N C).run A) t l l'
  have m5 := h.tosses E F T N C k.late _ t l l' _ all
  have m6 := h.pads E F T N C k.late ((front F T N C).run A) t l l'
  have m7 := h.joins E F T N C k.late ((front F T N C).run A) t l l'
  have m8 := h.smudged E T ε k.late ((Wide.imitate F T N C).run ((front F T N C).run A)) (by omega) (l.trans l') e0 right
  have m9 := h.chain k.late _ _ low (h.hinted E F T N C A)
  have one : forge F T N C k A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
  have core : 0 ≤ (if k.late then 2 ^ (1.21 : ℝ) else 1) * Signer.advForgery k.late (central F T N C A) :=
    mul_nonneg (by split_ifs <;> positivity) ENNReal.toReal_nonneg
  refine numbers (out := advPrf F T N C A k + advCollision F T N C A) one (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) e0
    (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)) core
    (Hop.chance_nonneg (Signer.sign caps engine k.late) (central F T N C A))
    (Nat.cast_nonneg q) (Nat.cast_nonneg M) rfl rfl rfl rfl rfl rfl (fun top => (m9 ?_).trans_eq ?_) ?_
  · have : ((3 * 1 + (1 * (q + 3) + (40 * 1 + 3 * (35 * 1 + 1)) * (2 ^ 13 * M) + (3 * 1 + 128 * (35 * 1 + 1)) + 0) : ℕ) : ℝ) ≤ 2 ^ 256 := by
      push_cast; linarith
    exact_mod_cast this
  · push_cast; congr 5; ring
  · beta_reduce at m1' m4 m6 m7
    dsimp only at m0 m3
    push_cast at m2 m3 m5
    unfold central
    linarith
attribute [local irreducible] Law.Calls Proof.Whole.Costs in
theorem counted : Counted := fun h1 h2 h3 h4 E F T N C A q M k b =>
  ⟨h3 E F T N C A q M k b, Signer.opening_asks _ _, Signer.circular_asks _ _, Signer.asks_blocks _ _, Signer.asks_lock _ _, fun x =>
    Law.calls_mono (Signer.asks_forger _ _ (central_costs h1 h2 h4 b 1 0 35) x) (by omega)⟩
end Graupel.Resets
