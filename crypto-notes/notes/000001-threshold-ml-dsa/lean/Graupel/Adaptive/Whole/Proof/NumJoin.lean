import Graupel.Adaptive.Whole.Proof.Natural
import Graupel.Adaptive.Whole.Proof.Plan
import Graupel.Adaptive.Whole.Proof.SignCount
import Graupel.Proof.Top.NumSizes
/-! # Graupel under adaptive corruption: the hops add up to the bound -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Threshold Graupel.Adaptive Graupel.Proof Real
open Common (Sends)

set_option exponentiation.threshold 600 in
/-- The sum of the terms of all hops lies below the bound, for q oracle calls and M other moves. -/
theorem numbers {p col ε all core S q M : ℝ} (one : p ≤ 1) (c0 : 0 ≤ col) (e0 : 0 ≤ ε) (a0 : 0 ≤ all) (k0 : 0 ≤ core) (S0 : 0 ≤ S)
    (q0 : 0 ≤ q) (M0 : 0 ≤ M) {n q₁ m k k' s : ℝ} (hn : n = 2 * q + 2 ^ 32 * M + 2 ^ 68) (h1 : q₁ = q + 2 ^ 14 * M + 3) (hm : m = 2 ^ 21 * M)
    (hk : k = q + 2 ^ 15 * (M + 2)) (hk' : k' = q₁ + 2 ^ 8 * (m + 2)) (hs : s = q₁ + 408 * m + 6)
    (inner : s ≤ 2 ^ 256 → S ≤ splitFactor * (all + 1.25 * (s + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 + rejection core))
    (main : p ≤ col + 1 / 2 ^ 257 + k * (k - 1) / 2 / 2 ^ 512 + (ε + 1 / 2 ^ 193 + (1.04 * S) ^ (4095 / 4096 : ℝ) + (q₁ + m) / 2 ^ 441 +
      (k' / 2 ^ 319 + 1 / 2 ^ 250 + k' * (k' - 1) / 2 / 2 ^ 512) + (q₁ + 56 * m) / 2 ^ 256 + q₁ / 2 ^ 256)) :
    p ≤ bound n ε (col + n / 2 ^ 256) all core := by
  have j := rejection_nonneg k0
  have n0 : 2 ^ 68 ≤ n := by linarith
  unfold bound
  rcases le_total (2 ^ 256) n with top | top
  · have : 1 ≤ n / 2 ^ 256 := (one_le_div (by positivity)).2 top
    have := rpow_nonneg (x := 1.048 * (all + n / 2 ^ 255 + rejection core)) (by positivity) (4095 / 4096)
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
  refine (fold (δ := n / 2 ^ 257) (c := 1.048) (θ := 4095 / 4096) one (by positivity) (by positivity) Z0 (by norm_num) (by norm_num)
    (by norm_num) ?_).trans (add_le_add_right (rpow_le_rpow (by positivity) ?_ (by norm_num)) _)
  all_goals linarith
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {A : Adaptive.Adversary F T N} {q M : ℕ}
/-- The weight of the calls that reach the ideal signer. -/
theorem central_costs (h1 : Fronted) (h2 : Imitated) (h3 : Sums.Paid) (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (b : Adaptive.Bounded F T N A q M)
    (d s g i) : Proof.Whole.Costs (Signer.Call.rate d s g) (Adaptive.central F T N A i)
      (3 * d + (max d s * (q + 2 ^ 14 * M + 3) + (40 * d + 260 * s + 3 * (35 * d + g)) * (2 ^ 21 * M) + 3 * d + 0)) :=
  let c := h1 E F T N A q M t l l' b
  Signer.costs_run (h3 E T d s g) (h2 E F T N _ _ _ d s _ c.1 c.2) i
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Proof.Whole.Costs in
theorem limited (h : Hops) (rel : Bool) {ε : ℝ} (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (e0 : 0 ≤ ε) (right : E.Correct ε)
    (b : Adaptive.Bounded F T N A q M) : forging F T N rel A ≤ Adaptive.limit F T N A rel ε q M := by
  obtain ⟨c1, c2⟩ := h.fronted E F T N A q M t l l' b
  have all (i) : Law.Calls (fun _ => true) ((front F T N).run A i) (1 * (q + 2 ^ 14 * M + 3) + 1 * (2 ^ 21 * M)) :=
    (costs_of_two (c1 i) (c2 i)).calls fun x => by split_ifs <;> rfl
  have low (i) := (central_costs h.fronted h.imitated h.paid t l l' b 1 1 1 i).calls Signer.le_rate
  have m0 := h.mirrors E F T N A q M t l l' b rel
  have m1 := h.keys E F T N rel _ t l l' _ c1
  have m2 := h.gates E F T N rel _ t l l' _ _ c1 c2
  have m3 := h.seals E F T N rel _ t l l' _ _ c1 c2
  have m4 := h.waits E F T N rel ((front F T N).run A) t l l'
  have m5 := h.tosses E F T N rel _ t l l' _ all
  have m6 := h.pads E F T N rel ((front F T N).run A) t l l'
  have m7 := h.joins E F T N rel ((front F T N).run A) t l l'
  have m8 := h.smudged E T ε rel ((Wide.imitate F T N).run ((front F T N).run A)) t (l.trans l') e0 right
  have m9 := h.chain rel _ _ low (h.hinted E F T N A)
  have one : forging F T N rel A ≤ 1 := by
    unfold forging; split_ifs <;> exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
  have core : 0 ≤ (if rel then 2 ^ (1.21 : ℝ) else 1) * Signer.advForgery rel (Adaptive.central F T N A) :=
    mul_nonneg (by split_ifs <;> positivity) ENNReal.toReal_nonneg
  refine numbers (col := Adaptive.advCollision F T N A) one ENNReal.toReal_nonneg e0 (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)) core (Hop.chance_nonneg (Signer.sign caps engine rel) (Adaptive.central F T N A))
    (Nat.cast_nonneg q) (Nat.cast_nonneg M) rfl rfl rfl rfl rfl rfl (fun top => (m9 ?_).trans_eq ?_) ?_
  · have : ((3 * 1 + (max 1 1 * (q + 2 ^ 14 * M + 3) + (40 * 1 + 260 * 1 + 3 * (35 * 1 + 1)) * (2 ^ 21 * M) + 3 * 1 + 0) : ℕ) : ℝ) ≤ 2 ^ 256 := by
      push_cast; rw [max_self]; linarith
    exact_mod_cast this
  · push_cast; rw [max_self]; congr 5; ring
  · beta_reduce at m4 m6 m7
    dsimp only at m0 m3
    push_cast at m1 m2 m3 m5
    unfold Adaptive.central
    linarith
theorem joined : Joined := fun h =>
  ⟨fun _ _ _ _ _ _ _ _ t l l' e r b => limited h false t l l' e r b, fun _ _ _ _ _ _ _ _ t l l' e r b => limited h true t l l' e r b⟩
end Graupel.Falls
