import AllLive.Proof.Facts.RateBall
/-! # Moments of a quadratic form with no diagonal over the challenge set -/
noncomputable section
namespace AllLive.Proof.Rate
open Classical Common Function
open Finset hiding image
variable (σ : Pl → Pl → ℤ)
def Q (c : Ch) : ℤ := ∑ a, ∑ b, σ a b * c a * c b
def β (a b : Pl) : ℤ := σ a b + σ b a
def ℓ (p : Pl) (c : Ch) : ℤ := ∑ m, β σ p m * c m
theorem β_comm (a b : Pl) : β σ a b = β σ b a := add_comm ..
theorem flip_eq (p : Pl) (c : Ch) (m : Pl) : flip p c m = c m - if m = p then 2 * c p else 0 := by
  by_cases h : m = p
  · subst h; rw [flip_self, if_pos rfl]; ring
  · rw [flip_ne h, if_neg h, sub_zero]
theorem ℓ_flip (q p : Pl) (c : Ch) : ℓ σ q (flip p c) = ℓ σ q c - 2 * β σ q p * c p := by
  simp only [ℓ, flip_eq, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]; ring
variable {σ} (h0 : ∀ a, σ a a = 0)
include h0
theorem β_self (a : Pl) : β σ a a = 0 := by simp [β, h0]
theorem Q_flip (p : Pl) (c : Ch) : Q σ (flip p c) = Q σ c - 2 * c p * ℓ σ p c := by
  simp only [Q, ℓ, β, flip_eq, mul_sub, sub_mul, sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq',
    mem_univ, if_true, add_mul, sum_add_distrib, mul_add, mul_sum, sum_ite_irrel, sum_const_zero, h0, ite_self, sub_zero]
  have e (f g : Pl → ℤ) (h : ∀ a, f a = g a) : ∑ a, f a = ∑ a, g a := sum_congr rfl fun a _ => h a
  rw [e (fun a => σ p a * (2 * c p) * c a) (fun a => 2 * c p * (σ p a * c a)) fun a => by ring,
    e (fun a => σ a p * c a * (2 * c p)) (fun a => 2 * c p * (σ a p * c a)) fun a => by ring]
  ring
/-- Four distinct places. -/
theorem S_four_sq {p q r s : Pl} (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    S (fun c => c p * c q * c r * c s * Q σ c ^ 2) = 2 * (β σ p q * β σ r s + β σ p r * β σ q s + β σ p s * β σ q r) * n4 := by
  let g (c : Ch) := c p * c q * c r * c s
  have o1 : ∀ c, g (flip p c) = -g c := fun c => by simp only [g, flip_self, flip_ne pq.symm, flip_ne pr.symm, flip_ne ps.symm]; ring
  have o2 : ∀ c, g (flip q c) = -g c := fun c => by simp only [g, flip_self, flip_ne pq, flip_ne qr.symm, flip_ne qs.symm]; ring
  have o3 : ∀ c, g (flip r c) = -g c := fun c => by simp only [g, flip_self, flip_ne pr, flip_ne qr, flip_ne rs.symm]; ring
  have o4 : ∀ c, g (flip s c) = -g c := fun c => by simp only [g, flip_self, flip_ne ps, flip_ne qs, flip_ne rs]; ring
  have e := S_odd_mul p o1 (odd q (odd r (odd s fun c => Q σ c ^ 2)))
  rw [S_odd_mul q o2, S_odd_mul r o3, S_odd_mul s o4] at e
  have pt : ∀ c, g c * odd p (odd q (odd r (odd s fun c => Q σ c ^ 2))) c =
      (32 * (β σ p q * β σ r s + β σ p r * β σ q s + β σ p s * β σ q r)) * (c p ^ 2 * c q ^ 2 * c r ^ 2 * c s ^ 2) := fun c => by
    simp only [g, odd, Q_flip h0, ℓ_flip, flip_ne pq.symm, flip_ne pr.symm, flip_ne ps.symm, flip_ne qr.symm, flip_ne qs.symm,
      flip_ne rs.symm, β_comm σ q p, β_comm σ r p, β_comm σ s p, β_comm σ r q, β_comm σ s q, β_comm σ s r]
    ring
  simp only [pt] at e
  rw [S_mul, S_four pq pr ps qr qs rs] at e
  simp only [g] at e
  linarith
omit h0
/-- A weight that reads no sign. -/
def Even (w : Ch → ℤ) : Prop := ∀ p c, w (flip p c) = w c
variable {w : Ch → ℤ} (hw : Even w)
include hw
theorem Even.sq (a : Pl) : Even fun c => w c * c a ^ 2 := fun p c => by simp only [hw p c, flip_sq]
theorem S_cross {a b : Pl} (h : a ≠ b) : S (fun c => w c * (c a * c b)) = 0 :=
  S_odd a fun c => by rw [hw, flip_self, flip_ne h.symm]; ring
theorem S_cℓ (a b : Pl) : S (fun c => w c * (c a * ℓ σ b c)) = β σ b a * S (fun c => w c * c a ^ 2) := by
  have : ∀ c, w c * (c a * ℓ σ b c) = ∑ m, β σ b m * (w c * (c a * c m)) := fun c => by
    simp only [ℓ, mul_sum]; exact sum_congr rfl fun m _ => by ring
  simp only [this, S_sum, S_mul]
  rw [sum_eq_single a (fun m _ hm => by rw [S_cross hw (Ne.symm hm), mul_zero]) (by simp)]
  simp only [sq]
theorem S_ℓℓ (p r : Pl) : S (fun c => w c * (ℓ σ p c * ℓ σ r c)) = ∑ m, β σ p m * β σ r m * S (fun c => w c * c m ^ 2) := by
  have : ∀ c, w c * (ℓ σ p c * ℓ σ r c) = ∑ m, β σ p m * (w c * (c m * ℓ σ r c)) := fun c => by
    rw [ℓ, sum_mul, mul_sum]; exact sum_congr rfl fun m _ => by ring
  simp only [this, S_sum, S_mul, S_cℓ hw, mul_assoc]
include h0
theorem S_Q : S (fun c => w c * Q σ c) = 0 := by
  have : ∀ c, w c * Q σ c = ∑ a, ∑ b, σ a b * (w c * (c a * c b)) := fun c => by
    simp only [Q, mul_sum]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [this, S_sum, S_mul]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases h : a = b
  · subst h; rw [h0, zero_mul]
  · rw [S_cross hw h, mul_zero]
/-- Two distinct places. -/
theorem S_two_sq {p r : Pl} (pr : p ≠ r) : S (fun c => w c * (c p * c r) * Q σ c ^ 2) =
    2 * ∑ m, β σ p m * β σ r m * S (fun c => w c * c p ^ 2 * c r ^ 2 * c m ^ 2) := by
  let g (c : Ch) := w c * (c p * c r)
  have o1 : ∀ c, g (flip p c) = -g c := fun c => by simp only [g, hw p c, flip_self, flip_ne pr.symm]; ring
  have o2 : ∀ c, g (flip r c) = -g c := fun c => by simp only [g, hw r c, flip_self, flip_ne pr]; ring
  have e := S_odd_mul p o1 (odd r fun c => Q σ c ^ 2)
  rw [S_odd_mul r o2] at e
  have hw' := (hw.sq p).sq r
  have pt : ∀ c, g c * odd p (odd r fun c => Q σ c ^ 2) c =
      8 * (w c * c p ^ 2 * c r ^ 2 * (ℓ σ p c * ℓ σ r c)) + 8 * β σ p r * (w c * c p ^ 2 * c r ^ 2 * Q σ c) -
        16 * β σ p r * (w c * c p ^ 2 * c r ^ 2 * (c p * ℓ σ p c)) - 16 * β σ p r * (w c * c p ^ 2 * c r ^ 2 * (c r * ℓ σ r c)) +
        16 * β σ p r ^ 2 * (w c * c p ^ 2 * c r ^ 2 * (c p * c r)) := fun c => by
    simp only [g, odd, Q_flip h0, ℓ_flip, flip_ne pr.symm, β_comm σ r p]
    ring
  simp only [pt, S_add, S_sub, S_mul, S_ℓℓ hw', S_Q h0 hw', S_cℓ hw', S_cross hw' pr, β_self h0] at e
  simp only [g] at e
  linarith
end AllLive.Proof.Rate
