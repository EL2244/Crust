import Fips204.Proof.Derived.Around
import Fips204.Proof.Derived.Back
import Fips204.Proof.Derived.Until
import Fips204.Proof.Derived.Size
/-! # DerivedQuantum and DerivedBackQuantum

The step between Games 0 and 1 is in root form (Hop, Back), and the step between Game 1 and the ideal game adds its terms
inside the root (Until). A quantum forger meets both premises on gains. -/
noncomputable section
namespace Fips204
open Common Derived Derived.Hops
set_option exponentiation.threshold 512

theorem near_add {a a' c x e f : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c + e) (hf : 0 ≤ f) (h : a ≤ a' + f) (h0 : 0 ≤ a') (n : Near a' c x e) :
    √a ≤ √(c + (e + f)) + x := by
  have s := chains.2.2.2 _ _ _ _ h0 n
  have m : √(c + e) ≤ √(c + (e + f)) := Real.sqrt_le_sqrt (by linarith)
  have e1 := Real.sq_sqrt hc
  have e2 := Real.sq_sqrt (show 0 ≤ c + (e + f) by linarith)
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
variable {G : Bytes → ℕ → Fin 256} {b : Bound} {q d h N : ℕ}
theorem outer_eq : hopX (.quantum q d h) N = outer q d N := by
  simp only [hopX, Gains.quantum, outer, Nat.cast_one, one_mul, mul_one_div, mul_div_assoc]
theorem inner_eq : hopE (.quantum q d h) N + (matrixFails G b + keyFails b +
    max 0 ((Gains.quantum q d h).search 1 (N * (2 * b.tries + 1) + 5) (ballFails b))) = inner G b q d h N := by
  rw [max_eq_right (by simp only [Gains.quantum]; positivity)]
  simp only [hopE, Gains.quantum, inner, Nat.cast_one, one_mul]
  push_cast; ring
theorem gains_nonneg (μ : ℝ) (hμ : 0 ≤ μ) :
    0 ≤ (Gains.quantum q d h).hideX 1 (N + 2) μ ∧ 0 ≤ (Gains.quantum q d h).hideE 1 (N + 2) μ := by
  simp only [Gains.quantum]; constructor <;> positivity
theorem game_nonneg {Q : Type} {A : Q → Type} (strong : Bool) (Γ : SigScheme Q A) (E : Env Q A) (B) : 0 ≤ forge strong Γ E B := by
  cases strong <;> exact Env.pr_nonneg _ _
theorem fails_nonneg {x : ℝ} : 0 ≤ matrixFails G b + keyFails b + max 0 x :=
  add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (le_max_left _ _)

theorem derivedQuantum : DerivedQuantum := by
  intro strong full G b q d h N 𝒜 hb hs ht u
  have e : (toRealQ G b 𝒜).shadow = toReal full b.tries G b 𝒜.shadow :=
    (shadow_around ..).trans (funext fun pk => Eq.trans (congrArg (fun g => (fun r : Bytes × Sig => (r.1, encodeSig r.2)) <$>
      (𝒜.shadow (keyOf G b pk)).via g) (funext fun x => by rcases x with (_ | _) | _ <;> rfl)) (toReal_eq ..).symm)
  have c : Counts (toRealQ G b 𝒜) 1 q d h N := by
    rw [← one_mul h]
    refine counts_around _ ?_ ?_ ?_ _ u
    · rintro ((y | y) | m) hx
      exacts [⟨rfl, Nat.one_pos, fun _ => trivial⟩, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, nomatch hx]
    · rintro ((y | y) | m) <;> exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩
    · rintro ((y | y) | m) <;> exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩
  refine ⟨e, c, ?_⟩
  have hv := (Hop.meets _ _ _ _ _).2 _ q d h c.1
  have hw := (Hop.back.2.1 _ _ _ _ _).2 _ q d h c.1
  have n := hop_back strong full G hw c.2 ht gains_nonneg
  have i := ideal_le_search (strong := strong) 𝒜.shadow hb hs (e ▸ hv) (e ▸ c.2)
  rw [realChance_eq, ← inner_eq, ← outer_eq (h := h)]
  refine near_add ?_ (add_nonneg (game_nonneg ..) ?_) fails_nonneg (e ▸ i) (game_nonneg ..) n
  · rw [outer_eq, outer]; positivity
  · simp only [hopE, Gains.quantum]; positivity

theorem derivedBackQuantum : DerivedBackQuantum := by
  intro strong full G b q d h N 𝒜 hb hs ht u
  have e : (toIdealQ full 𝒜).shadow = toIdeal full b.tries G b 𝒜.shadow := (shadow_around ..).trans (toIdeal_eq ..).symm
  refine ⟨e, counts_around _ ?_ ?_ ?_ _ u, ?_⟩
  · rintro (y | m) hx
    exacts [⟨rfl, Nat.two_pos, fun _ => ⟨rfl, Nat.one_pos, fun _ => trivial⟩⟩, nomatch hx]
  · rintro (y | m)
    exacts [⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩,
      ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩]
  · rintro (y | m)
    exacts [⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩,
      ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩]
  have n := (hop_quantum strong full G 𝒜 u.1 u.2 ht).1
  have i := game1_le_search (strong := strong) (full := full) (G := G) 𝒜.shadow hb hs ((Hop.meets _ _ _ _ _).2 _ q d h u.1) u.2
  rw [realChance_eq, ← inner_eq, ← outer_eq (h := h), idealChance, e]
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl n

theorem quantumSize : QuantumSize := by
  intro G q d h N hq hh hN
  have hk := keyFails_least
  have hb : ballFails Bound.least ≤ 1 / 2 ^ 340 := ballFails_least
  have b0 : 0 ≤ ballFails Bound.least := ENNReal.toReal_nonneg
  have Q : (d : ℝ) * q ≤ 2 ^ 128 := by exact_mod_cast hq
  have H : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have S : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  have root {x y : ℝ} (hy : 0 ≤ y) (e : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨hy, e⟩
  have r1 : √((d : ℝ) * q / 2 ^ 256) ≤ 1 / 2 ^ 64 := root (by positivity) ((by gcongr : _ ≤ (2 : ℝ) ^ 128 / 2 ^ 256).trans (by norm_num))
  have r2 : √((d : ℝ) * q * (N + 1) / 2 ^ 512) ≤ 1 / 2 ^ 64 :=
    root (by positivity) ((by gcongr : _ ≤ (2 : ℝ) ^ 128 * (2 ^ 64 + 1) / 2 ^ 512).trans (by norm_num))
  have r3 : √(((N : ℝ) * (2 * (814 : ℕ) + 1) + 5 + h) * ballFails Bound.least) ≤ 1 / 2 ^ 100 := root (by positivity)
    ((by gcongr : _ ≤ ((2 : ℝ) ^ 64 * (2 * (814 : ℕ) + 1) + 5 + 2 ^ 128) * (1 / 2 ^ 340)).trans (by norm_num))
  have r4 : √((d : ℝ) * q * ballFails Bound.least) ≤ 1 / 2 ^ 100 :=
    root (by positivity) ((by gcongr : _ ≤ (2 : ℝ) ^ 128 * (1 / 2 ^ 340)).trans (by norm_num))
  refine ⟨by rw [outer]; linarith, ?_⟩
  rw [inner, show Bound.least.tries = 814 from rfl]
  have t : (11 : ℝ) / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 256 + (2 ^ 64 + 1) * 2 ^ 64 / 2 ^ 512 +
      (2 ^ 64 + 2 + 2 ^ 128) * (1 / 2 ^ 256 + (2 ^ 64 + 1) / 2 ^ 512) + (1 / 2 ^ 100 + 2 * (1 / 2 ^ 100)) ^ 2 ≤ 1 / 2 ^ 126 := by
    norm_num
  calc _ ≤ matrixFails G Bound.least + 11 / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 256 + (2 ^ 64 + 1) * 2 ^ 64 / 2 ^ 512 +
      (2 ^ 64 + 2 + 2 ^ 128) * (1 / 2 ^ 256 + (2 ^ 64 + 1) / 2 ^ 512) + (1 / 2 ^ 100 + 2 * (1 / 2 ^ 100)) ^ 2 := by gcongr
    _ ≤ _ := by linarith

end Fips204
