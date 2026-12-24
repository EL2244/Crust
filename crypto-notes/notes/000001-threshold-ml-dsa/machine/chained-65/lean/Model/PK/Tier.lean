import Model.Theorem
namespace E2E.Fig
open Skel

theorem add_form {x C e κ φ : Rat} {b Q : Nat} (h : x ^ (b + 1) ≤ (Q : Rat) ^ (b + 1) * C * e ^ b) (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hφ : 0 ≤ φ) (hC : C ≤ ((b : Rat) + 1) * κ ^ b * φ) : x ≤ Q * (κ * e + φ) := by
  have u0 : 0 ≤ κ * e := Rat.mul_nonneg hκ he
  have s0 : 0 ≤ κ * e + φ := Rat.add_nonneg u0 hφ
  have q0 : (0 : Rat) ≤ (Q : Rat) ^ (b + 1) := Rat.pow_nonneg Rat.natCast_nonneg
  refine le_of_pow_le_pow b (Rat.mul_nonneg Rat.natCast_nonneg s0) (Rat.le_trans h ?_)
  rw [mul_pow' (Q : Rat), Rat.mul_assoc]
  refine Rat.mul_le_mul_of_nonneg_left ?_ q0
  have t := tangent (κ * e + φ) (κ * e) s0 u0 b
  have c := Rat.mul_le_mul_of_nonneg_right hC (Rat.pow_nonneg (n := b) he)
  have p : 0 ≤ (κ * e) ^ (b + 1) := Rat.pow_nonneg u0
  rw [Rat.pow_succ (κ * e) b, mul_pow' κ e b] at t p
  generalize (κ * e + φ) ^ (b + 1) = z at *
  generalize κ ^ b = k at *
  generalize e ^ b = w at *
  grind

/-- Up to N blocks (N / 8 batches) and 2^129 calls of H, the factor is κ and the additive terms of one key are at most a. -/
def Tier (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  0 ≤ κ ∧ ∀ n q : Nat, n ≤ N → q ≤ 2 ^ 129 → ∃ φ, 0 ≤ φ ∧ H.C n ≤ ((H.b : Rat) + 1) * κ ^ H.b * φ ∧ H.δ n q + φ ≤ a

theorem ar_pos {eps z r q δ x φ a s : Rat} (d : q * (δ + φ) ≤ q * a) (h : eps - (z + (r + q * (δ + s))) ≤ q * (x + φ)) :
    eps ≤ q * (x + a + s) + (z + r) := by grind
theorem ar_neg {eps z r q δ x φ a s : Rat} (d : q * (δ + φ) ≤ q * a) (p : 0 ≤ q * (x + φ)) (c : ¬ 0 ≤ eps - (z + (r + q * (δ + s)))) :
    eps ≤ q * (x + a + s) + (z + r) := by grind
theorem loss_eq (H : AnaL) (cap : Caps) (qH qM : Nat) : H.loss cap qH qM =
    cap.run * (1 / 2 ^ 249) + cap.kg * (H.δ cap.blk (qH + 400 * qM + 5) + seedLoss cap qH qM) := by
  unfold AnaL.loss AnaL.δs seedLoss
  rw [show qH + 384 * qM + 3 + 2 * (8 * qM) + 2 = qH + 400 * qM + 5 by omega]
theorem Tier.bound {H : AnaL} {N : Nat} {κ a : Rat} (T : Tier H N κ a) {cap : Caps} {eps z : Rat} {qH qM : Nat} {B}
    (hn : cap.blk ≤ N) (hH : qH ≤ 2 ^ 128 + 2 ^ 127) (hM : qM ≤ 2 ^ 100) (h : Bounded H cap eps (z + H.loss cap qH qM) B) :
    eps ≤ cap.kg * (κ * succKL B + a + seedLoss cap qH qM) + (z + cap.run * (1 / 2 ^ 249)) := by
  obtain ⟨φ, f0, hC, hδ⟩ := T.2 _ (qH + 400 * qM + 5) hn (by omega)
  have e0 := PG.succKL_nonneg B
  have q0 : (0 : Rat) ≤ (cap.kg : Rat) := Rat.natCast_nonneg
  have d := Rat.mul_le_mul_of_nonneg_left hδ q0
  have p := Rat.mul_nonneg q0 (Rat.add_nonneg (Rat.mul_nonneg T.1 e0) f0)
  rw [loss_eq] at h
  by_cases c : 0 ≤ eps - (z + (cap.run * (1 / 2 ^ 249) + cap.kg * (H.δ cap.blk (qH + 400 * qM + 5) + seedLoss cap qH qM)))
  · exact ar_pos d (add_form (h _ c Rat.le_refl).1 e0 T.1 f0 hC)
  · exact ar_neg d p c

end E2E.Fig
