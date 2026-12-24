import Model.Reject.Basic3
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace Asm
open Classical

noncomputable def ER (E : ((Nat → ℝ) → ℝ) → ℝ) (vs : Nat → Bool) (G : (Nat → ℝ) → ℝ) (y : Nat → ℝ) : ℝ :=
  E (fun y' => G (merge vs y y'))
noncomputable def Ga (E : ((Nat → ℝ) → ℝ) → ℝ) (vs : Nat → Bool) (G : (Nat → ℝ) → ℝ) (y : Nat → ℝ) : ℝ :=
  sqrt (ER E vs (fun z => G z * G z) y)

variable {E : ((Nat → ℝ) → ℝ) → ℝ} {vs : Nat → Bool}

theorem le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  apply Classical.byContradiction; intro hn
  have h1 : 0 < a - b := by grind
  have h2 : 0 < a + b := by grind
  have := mul_pos' h1 h2
  grind

theorem pow21 (x : ℝ) : x ^ (2 * 1) = x * x := Semiring.pow_two x

theorem iv_01 (p : Prop) : (0 : ℝ) ≤ iv p ∧ (iv p : ℝ) ≤ 1 := by
  unfold iv; split <;> constructor <;> grind

theorem Ga_spec (hE : Mean E) (G : (Nat → ℝ) → ℝ) (y : Nat → ℝ) :
    0 ≤ Ga E vs G y ∧ Ga E vs G y * Ga E vs G y = ER E vs (fun z => G z * G z) y :=
  sqrt_spec ((Pos.of_mean hE).nonneg (fun _ => sq_nn _))

theorem ab_ER_le (hE : Mean E) (G : (Nat → ℝ) → ℝ) (y : Nat → ℝ) : ab (ER E vs G y) ≤ Ga E vs G y := by
  have s := Ga_spec (vs := vs) hE G y
  apply le_of_sq s.1
  rw [ab_sq, s.2]
  exact jensen_sq hE (fun y' => G (merge vs y y'))

theorem ab_ER_mul (hE : Mean E) (G Ω : (Nat → ℝ) → ℝ) (y : Nat → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : E (fun y' => Ω y' * Ω y') ≤ a * a) : ab (E (fun y' => G (merge vs y y') * Ω y')) ≤ Ga E vs G y * a := by
  have s := Ga_spec (vs := vs) hE G y
  exact (Pos.of_mean hE).cs (fun y' => G (merge vs y y')) Ω s.1 ha (by rw [s.2]; exact Std.le_refl _) h

theorem Ga_sum (hE : Mean E) (m : Nat) (G : Nat → (Nat → ℝ) → ℝ) (y : Nat → ℝ) :
    Ga E vs (fun z => sumTo m (fun j => G j z)) y ≤ sumTo m (fun j => Ga E vs (G j) y) := by
  have s := Ga_spec (vs := vs) hE (fun z => sumTo m (fun j => G j z)) y
  have k := (Pos.of_mean hE).mink_sum 1 (by omega) m (fun j y' => G j (merge vs y y')) (fun j => Ga E vs (G j) y)
    (fun j _ => (Ga_spec hE (G j) y).1)
    (fun j _ => by
      simp only [pow21]
      rw [(Ga_spec (vs := vs) hE (G j) y).2]; exact Std.le_refl _)
  simp only [pow21] at k
  apply le_of_sq (sumTo_nonneg (fun j _ => (Ga_spec hE (G j) y).1))
  rw [s.2]; exact k

theorem markov_pt {g t : ℝ} (hg : 0 ≤ g) (ht : 0 < t) (i j : Nat) :
    iv (t < g) * g ^ i * t ^ (i + j) ≤ t ^ i * g ^ (i + j) := by
  have a := pow_nonneg' hg i
  have b := pow_nonneg' (Std.le_of_lt ht) i
  have c := pow_nonneg' hg j
  rw [Semiring.pow_add, Semiring.pow_add]
  unfold iv; split
  · next h =>
    have d := pow_le_pow_left' (Std.le_of_lt ht) (Std.le_of_lt h) j
    have := mul_le_left (mul_nonneg' a b) d
    grind
  · have := mul_nonneg' b (mul_nonneg' a c)
    grind

structure Pcs (E : ((Nat → ℝ) → ℝ) → ℝ) (vs : Nat → Bool) (J : Nat) (F : Nat → (Nat → ℝ) → ℝ) (q : Nat → Nat)
    (t T : Nat → ℝ) (κ τ : ℝ) : Prop where
  mean : Mean E
  mrg : ∀ G, E (fun y => E (fun y' => G (merge vs y y'))) = E G
  hq : ∀ j, j < J → 0 < q j
  ht : ∀ j, j < J → 0 < t j
  hT : ∀ j, j < J → 0 ≤ T j
  sum_t : sumTo J t ≤ κ
  sum_T : sumTo J T ≤ τ
  tail : ∀ j, j < J → E (fun y => F j y ^ (2 * q j)) ≤ T j * t j ^ (2 * q j)

def good0 (E : ((Nat → ℝ) → ℝ) → ℝ) (vs : Nat → Bool) (J : Nat) (F : Nat → (Nat → ℝ) → ℝ) (t : Nat → ℝ) (y : Nat → ℝ) : Prop :=
  ∀ j, j < J → Ga E vs (F j) y ≤ t j
noncomputable def Xs (E : ((Nat → ℝ) → ℝ) → ℝ) (vs : Nat → Bool) (J : Nat) (F : Nat → (Nat → ℝ) → ℝ) (t : Nat → ℝ)
    (y : Nat → ℝ) : ℝ := sumTo J (fun j => iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y)

theorem sumTo_part {f : Nat → ℝ} {J a m : Nat} (h : a + m ≤ J) (h0 : ∀ j, j < J → 0 ≤ f j) :
    sumTo m (fun j => f (a + j)) ≤ sumTo J f := by
  obtain ⟨c, rfl⟩ : ∃ c, J = a + m + c := ⟨J - (a + m), by omega⟩
  rw [sumTo_split, sumTo_split]
  have := sumTo_nonneg (n := a) (f := f) (fun j hj => h0 j (by omega))
  have := sumTo_nonneg (n := c) (f := fun i => f (a + m + i)) (fun j hj => h0 _ (by omega))
  grind

theorem term_le {f : Nat → ℝ} {J j : Nat} (hj : j < J) (h0 : ∀ j, j < J → 0 ≤ f j) : f j ≤ sumTo J f := by
  have := sumTo_part (f := f) (a := j) (m := 1) (J := J) (by omega) h0
  rw [sumTo_succ, sumTo_zero] at this
  simp only [Nat.add_zero] at this
  grind

variable {J : Nat} {F : Nat → (Nat → ℝ) → ℝ} {q : Nat → Nat} {t T : Nat → ℝ} {κ τ : ℝ}

theorem E_Ga_pow (hE : Mean E) (hm : ∀ G, E (fun y => E (fun y' => G (merge vs y y'))) = E G)
    (G : (Nat → ℝ) → ℝ) (q : Nat) : E (fun y => Ga E vs G y ^ (2 * q)) ≤ E (fun y => G y ^ (2 * q)) := by
  rw [← hm (fun y => G y ^ (2 * q))]
  apply hE.mono; intro y
  rw [Noise.pow_mul', Semiring.pow_two, (Ga_spec hE G y).2]
  refine Std.le_trans (jensen_pow hE (fun y' => sq_nn (G (merge vs y y'))) q) (hE.mono _ _ (fun y' => ?_))
  rw [Noise.pow_mul', Semiring.pow_two]; exact Std.le_refl _

theorem E_Ga_sq (hE : Mean E) (hm : ∀ G, E (fun y => E (fun y' => G (merge vs y y'))) = E G)
    (G : (Nat → ℝ) → ℝ) : E (fun y => Ga E vs G y * Ga E vs G y) ≤ E (fun y => G y * G y) := by
  have := E_Ga_pow hE hm G 1
  simpa only [pow21] using this

namespace Pcs
variable (P : Pcs E vs J F q t T κ τ)
include P

theorem t_le {j : Nat} (hj : j < J) : t j ≤ κ :=
  Std.le_trans (term_le hj (fun j hj => Std.le_of_lt (P.ht j hj))) P.sum_t
theorem kap_nonneg : 0 ≤ κ := Std.le_trans (sumTo_nonneg (fun j hj => Std.le_of_lt (P.ht j hj))) P.sum_t
theorem tau_nonneg : 0 ≤ τ := Std.le_trans (sumTo_nonneg P.hT) P.sum_T

theorem markov {j : Nat} (hj : j < J) {i : Nat} (hi : i ≤ 2) :
    E (fun y => iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y ^ i) ≤ t j ^ i * T j := by
  have hq := P.hq j hj
  have ht := P.ht j hj
  obtain ⟨c, hc⟩ : ∃ c, 2 * q j = i + c := ⟨2 * q j - i, by omega⟩
  have a := P.mean.mono _ _ (fun y => markov_pt (Ga_spec (vs := vs) P.mean (F j) y).1 ht i c)
  rw [lin_mul_right P.mean.toLinExp, P.mean.smul, ← hc] at a
  have b := mul_le_left (pow_nonneg' (Std.le_of_lt ht) i)
    (Std.le_trans (E_Ga_pow P.mean P.mrg (F j) (q j)) (P.tail j hj))
  apply Noise.le_of_mul_le (Noise.pow_pos' ht (2 * q j))
  generalize E _ = u at *
  generalize E _ = w at *
  generalize t j ^ (2 * q j) = z at *
  generalize t j ^ i = z' at *
  grind

theorem Xs_nonneg (y : Nat → ℝ) : 0 ≤ Xs E vs J F t y :=
  sumTo_nonneg (fun j _ => mul_nonneg' (iv_01 _).1 (Ga_spec P.mean (F j) y).1)

theorem Xs_good {y : Nat → ℝ} (h : good0 E vs J F t y) : Xs E vs J F t y = 0 :=
  sumTo_eq_zero (fun j hj => by rw [iv_false (by have := h j hj; grind), Semiring.zero_mul])

theorem Ga_part {a m : Nat} (h : a + m ≤ J) (y : Nat → ℝ) :
    Ga E vs (fun z => sumTo m (fun j => F (a + j) z)) y ≤ κ + Xs E vs J F t y := by
  have a1 := Ga_sum (vs := vs) P.mean m (fun j => F (a + j)) y
  have a2 := sumTo_part (f := fun j => Ga E vs (F j) y) h (fun j _ => (Ga_spec P.mean (F j) y).1)
  have a3 : sumTo J (fun j => Ga E vs (F j) y) ≤ sumTo J (fun j => t j + iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y) :=
    sumTo_le (fun j hj => by
      have := P.ht j hj
      unfold iv; split <;> grind)
  rw [sumTo_add] at a3
  have := P.sum_t
  unfold Xs; grind

theorem bad_pt (y : Nat → ℝ) :
    (1 : ℝ) - iv (good0 E vs J F t y) ≤ sumTo J (fun j => iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y ^ 0) := by
  have h0 : ∀ j, j < J → (0 : ℝ) ≤ iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y ^ 0 := fun j _ => by
    rw [Semiring.pow_zero, Semiring.mul_one]; exact (iv_01 _).1
  by_cases h : good0 E vs J F t y
  · rw [iv_true h]; have := sumTo_nonneg h0; grind
  · rw [iv_false h]
    have : ∃ j, j < J ∧ t j < Ga E vs (F j) y := by
      apply Classical.byContradiction; intro hn
      exact h (fun j hj => by
        apply Classical.byContradiction; intro hh
        exact hn ⟨j, hj, by grind⟩)
    obtain ⟨j, hj, hlt⟩ := this
    have := term_le hj h0
    rw [iv_true hlt, Semiring.pow_zero] at this
    grind

theorem E_bad : E (fun y => 1 - iv (good0 E vs J F t y)) ≤ τ := by
  have a := P.mean.mono _ _ P.bad_pt
  rw [lin_sumTo P.mean.toLinExp] at a
  have b := sumTo_le (n := J) (g := T) (fun j hj => by
    have := P.markov hj (i := 0) (by omega)
    rwa [Semiring.pow_zero (t j), Semiring.one_mul] at this)
  exact Std.le_trans a (Std.le_trans b P.sum_T)

theorem sum_tT : sumTo J (fun j => t j * T j) ≤ κ * τ := by
  have a := sumTo_le (n := J) (f := fun j => t j * T j) (g := fun j => κ * T j)
    (fun j hj => mul_le_right (P.hT j hj) (P.t_le hj))
  rw [sumTo_mul_left] at a
  exact Std.le_trans a (mul_le_left P.kap_nonneg P.sum_T)

theorem E_X1 {j : Nat} (hj : j < J) : E (fun y => iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y) ≤ t j * T j := by
  have := P.markov hj (i := 1) (by omega)
  simpa only [Semiring.pow_one] using this

theorem E_Xs : E (Xs E vs J F t) ≤ κ * τ := by
  show E (fun y => sumTo J (fun j => iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y)) ≤ _
  rw [lin_sumTo P.mean.toLinExp]
  exact Std.le_trans (sumTo_le (fun j hj => P.E_X1 hj)) P.sum_tT

variable {M : (Nat → ℝ) → ℝ} (hM : ∀ y, 0 ≤ M y)
include hM

theorem EM_bad {m1 : ℝ} (h1 : E (fun y => iv (8 < M y) * M y) ≤ m1) :
    E (fun y => M y * (1 - iv (good0 E vs J F t y))) ≤ 8 * τ + m1 := by
  have a := P.mean.mono (fun y => M y * (1 - iv (good0 E vs J F t y)))
    (fun y => 8 * (1 - iv (good0 E vs J F t y)) + iv (8 < M y) * M y) (fun y => by
      have := hM y
      by_cases g : good0 E vs J F t y <;> by_cases c : 8 < M y <;>
        simp only [iv, g, c, if_true, if_false] <;> grind)
  rw [P.mean.add, P.mean.smul] at a
  have := P.E_bad
  grind

theorem EM_Xs {m2 : ℝ} (h2 : E (fun y => iv (8 < M y) * (M y * M y)) ≤ m2) :
    E (fun y => M y * Xs E vs J F t y) ≤ κ * (17 / 2 * τ + m2 / 2) := by
  have m0 : 0 ≤ m2 := Std.le_trans ((Pos.of_mean P.mean).nonneg (fun y => mul_nonneg' (iv_01 _).1 (sq_nn _))) h2
  have one : ∀ j, j < J → E (fun y => M y * (iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y))
      ≤ 17 / 2 * (t j * T j) + m2 / 2 * t j := fun j hj => by
    have ht := P.ht j hj
    have it := Noise.inv_pos' ht
    have mt := Field.mul_inv_cancel (a := t j) (by grind)
    have a := P.mean.mono (fun y => M y * (iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y))
      (fun y => 8 * (iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y) + (t j / 2 * (iv (8 < M y) * (M y * M y))
        + (t j)⁻¹ / 2 * (iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y ^ 2))) (fun y => by
        have g0 := (Ga_spec (vs := vs) P.mean (F j) y).1
        have m := hM y
        rw [Semiring.pow_two]
        generalize Ga E vs (F j) y = g at *
        generalize M y = x at *
        have s1 := mul_nonneg' (Std.le_of_lt ht) (sq_nn x)
        have s2 := mul_nonneg' (Std.le_of_lt it) (sq_nn g)
        have s3 := mul_nonneg' (Std.le_of_lt it) (sq_nn (t j * x - g))
        have e : (t j)⁻¹ * ((t j * x - g) * (t j * x - g))
            = (t j * (t j)⁻¹) * (t j * (x * x)) - 2 * (t j * (t j)⁻¹) * (x * g) + (t j)⁻¹ * (g * g) := by grind
        rw [e, mt] at s3
        by_cases c1 : t j < g <;> by_cases c2 : 8 < x <;> simp only [iv, c1, c2, if_true, if_false]
        · grind
        · have := mul_le_right g0 (show x ≤ 8 by grind); grind
        · grind
        · grind)
    rw [P.mean.add, P.mean.add, P.mean.smul, P.mean.smul, P.mean.smul] at a
    have b1 := P.E_X1 hj
    have b2 := mul_le_left (c := (t j)⁻¹ / 2) (by grind) (P.markov hj (i := 2) (by omega))
    have b3 := mul_le_left (c := t j / 2) (by grind) h2
    have e : (t j)⁻¹ / 2 * (t j ^ 2 * T j) = (t j * (t j)⁻¹) * (t j * T j) / 2 := by grind
    rw [e, mt] at b2
    grind
  have a : E (fun y => M y * Xs E vs J F t y)
      = sumTo J (fun j => E (fun y => M y * (iv (t j < Ga E vs (F j) y) * Ga E vs (F j) y))) := by
    rw [← lin_sumTo P.mean.toLinExp]
    congr 1; funext y; unfold Xs; rw [sumTo_mul_left]
  have b := sumTo_le one
  rw [sumTo_add, sumTo_mul_left, sumTo_mul_left] at b
  have c := P.sum_tT
  have d := mul_le_left (c := m2 / 2) (by grind) P.sum_t
  grind

theorem EM_sq {m3 : ℝ} (h3 : E (fun y => iv (3 < M y) * M y) ≤ m3) (G : (Nat → ℝ) → ℝ)
    (hG : ∀ y, Ga E vs G y ≤ κ + Xs E vs J F t y) :
    E (fun y => M y * (iv (good0 E vs J F t y) * (Ga E vs G y * Ga E vs G y))) ≤ 3 * E (fun y => G y * G y) + κ * κ * m3 := by
  have a := P.mean.mono (fun y => M y * (iv (good0 E vs J F t y) * (Ga E vs G y * Ga E vs G y)))
    (fun y => 3 * (Ga E vs G y * Ga E vs G y) + κ * κ * (iv (3 < M y) * M y)) (fun y => by
      have g0 := (Ga_spec (vs := vs) P.mean G y).1
      have m := hM y
      have s := sq_nn (Ga E vs G y)
      have k := mul_nonneg' (sq_nn κ) m
      by_cases g : good0 E vs J F t y
      · have g1 := hG y
        rw [P.Xs_good g] at g1
        have s2 := Noise.mul_le_mul4 g0 (show Ga E vs G y ≤ κ by grind) g0 (show Ga E vs G y ≤ κ by grind)
        have s3 := mul_le_left m s2
        by_cases c : 3 < M y <;> simp only [iv, g, c, if_true, if_false]
        · grind
        · have := mul_le_right s (show M y ≤ 3 by grind); grind
      · by_cases c : 3 < M y <;> simp only [iv, g, c, if_true, if_false] <;> grind)
  rw [P.mean.add, P.mean.smul, P.mean.smul] at a
  have b := E_Ga_sq P.mean P.mrg G
  have c := mul_le_left (sq_nn κ) h3
  grind

end Pcs
end Asm
end Rej
