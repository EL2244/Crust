import AllLive.Witness.RateMean
/-! # Moments of a quadratic form with no diagonal, from sign changes alone -/
noncomputable section
namespace AllLive.Witness.Pass
open Classical Function Finset
variable {J : Type} [Fintype J] [DecidableEq J] {m : J → ℝ} (σ : J → J → ℝ)
def Q (c : J → ℝ) : ℝ := ∑ a, ∑ b, σ a b * c a * c b
def β (a b : J) : ℝ := σ a b + σ b a
def ℓ (p : J) (c : J → ℝ) : ℝ := ∑ k, β σ p k * c k
omit [Fintype J] [DecidableEq J] in
theorem β_comm (a b : J) : β σ a b = β σ b a := add_comm ..
omit [Fintype J] in
theorem flip_eq (p : J) (c : J → ℝ) (k : J) : flip p c k = c k - if k = p then 2 * c p else 0 := by
  by_cases h : k = p
  · subst h; rw [flip_self, if_pos rfl]; ring
  · rw [flip_ne h, if_neg h, sub_zero]
theorem ℓ_flip (q p : J) (c : J → ℝ) : ℓ σ q (flip p c) = ℓ σ q c - 2 * β σ q p * c p := by
  simp only [ℓ, flip_eq, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]; ring
variable {σ} (h0 : ∀ a, σ a a = 0)
include h0
omit [Fintype J] [DecidableEq J] in
theorem β_self (a : J) : β σ a a = 0 := by simp [β, h0]
theorem Q_flip (p : J) (c : J → ℝ) : Q σ (flip p c) = Q σ c - 2 * c p * ℓ σ p c := by
  simp only [Q, ℓ, β, flip_eq, mul_sub, sub_mul, sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq',
    mem_univ, if_true, add_mul, sum_add_distrib, mul_add, mul_sum, sum_ite_irrel, sum_const_zero, h0, ite_self, sub_zero]
  have e (f g : J → ℝ) (h : ∀ a, f a = g a) : ∑ a, f a = ∑ a, g a := sum_congr rfl fun a _ => h a
  rw [e (fun a => σ p a * (2 * c p) * c a) (fun a => 2 * c p * (σ p a * c a)) fun a => by ring,
    e (fun a => σ a p * c a * (2 * c p)) (fun a => 2 * c p * (σ a p * c a)) fun a => by ring]
  ring
/-- Four distinct places. -/
theorem E_four_sq {p q r s : J} (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    E m (fun c => c p * c q * c r * c s * Q σ c ^ 2) = 2 * (β σ p q * β σ r s + β σ p r * β σ q s + β σ p s * β σ q r) *
      E m fun c => c p ^ 2 * c q ^ 2 * c r ^ 2 * c s ^ 2 := by
  let g (c : J → ℝ) := c p * c q * c r * c s
  have o1 : ∀ c, g (flip p c) = -g c := fun c => by simp only [g, flip_self, flip_ne pq.symm, flip_ne pr.symm, flip_ne ps.symm]; ring
  have o2 : ∀ c, g (flip q c) = -g c := fun c => by simp only [g, flip_self, flip_ne pq, flip_ne qr.symm, flip_ne qs.symm]; ring
  have o3 : ∀ c, g (flip r c) = -g c := fun c => by simp only [g, flip_self, flip_ne pr, flip_ne qr, flip_ne rs.symm]; ring
  have o4 : ∀ c, g (flip s c) = -g c := fun c => by simp only [g, flip_self, flip_ne ps, flip_ne qs, flip_ne rs]; ring
  have e := E_odd_mul (m := m) p o1 (odd q (odd r (odd s fun c => Q σ c ^ 2)))
  rw [E_odd_mul q o2, E_odd_mul r o3, E_odd_mul s o4] at e
  have pt : ∀ c, g c * odd p (odd q (odd r (odd s fun c => Q σ c ^ 2))) c =
      (32 * (β σ p q * β σ r s + β σ p r * β σ q s + β σ p s * β σ q r)) * (c p ^ 2 * c q ^ 2 * c r ^ 2 * c s ^ 2) := fun c => by
    simp only [g, odd, Q_flip h0, ℓ_flip, flip_ne pq.symm, flip_ne pr.symm, flip_ne ps.symm, flip_ne qr.symm, flip_ne qs.symm,
      flip_ne rs.symm, β_comm σ q p, β_comm σ r p, β_comm σ s p, β_comm σ r q, β_comm σ s q, β_comm σ s r]
    ring
  simp only [pt] at e
  rw [E_mul] at e
  simp only [g] at e
  linarith
omit h0
/-- A weight that reads no sign. -/
def Even (w : (J → ℝ) → ℝ) : Prop := ∀ p c, w (flip p c) = w c
variable {w : (J → ℝ) → ℝ} (hw : Even w)
include hw
omit [Fintype J] in
theorem Even.sq (a : J) : Even fun c => w c * c a ^ 2 := fun p c => by simp only [hw p c, flip_sq]
theorem E_cross {a b : J} (h : a ≠ b) : E m (fun c => w c * (c a * c b)) = 0 :=
  E_odd a fun c => by rw [hw, flip_self, flip_ne h.symm]; ring
theorem E_cℓ (a b : J) : E m (fun c => w c * (c a * ℓ σ b c)) = β σ b a * E m (fun c => w c * c a ^ 2) := by
  have : ∀ c, w c * (c a * ℓ σ b c) = ∑ k, β σ b k * (w c * (c a * c k)) := fun c => by
    simp only [ℓ, mul_sum]; exact sum_congr rfl fun k _ => by ring
  simp only [this, E_sum, E_mul]
  rw [sum_eq_single a (fun k _ hk => by rw [E_cross hw (Ne.symm hk), mul_zero]) (by simp)]
  simp only [sq]
theorem E_ℓℓ (p r : J) : E m (fun c => w c * (ℓ σ p c * ℓ σ r c)) = ∑ k, β σ p k * β σ r k * E m (fun c => w c * c k ^ 2) := by
  have : ∀ c, w c * (ℓ σ p c * ℓ σ r c) = ∑ k, β σ p k * (w c * (c k * ℓ σ r c)) := fun c => by
    rw [ℓ, sum_mul, mul_sum]; exact sum_congr rfl fun k _ => by ring
  simp only [this, E_sum, E_mul, E_cℓ hw, mul_assoc]
include h0
theorem E_Q : E m (fun c => w c * Q σ c) = 0 := by
  have : ∀ c, w c * Q σ c = ∑ a, ∑ b, σ a b * (w c * (c a * c b)) := fun c => by
    simp only [Q, mul_sum]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [this, E_sum, E_mul]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases h : a = b
  · subst h; rw [h0, zero_mul]
  · rw [E_cross hw h, mul_zero]
/-- Two distinct places. -/
theorem E_two_sq {p r : J} (pr : p ≠ r) : E m (fun c => w c * (c p * c r) * Q σ c ^ 2) =
    2 * ∑ k, β σ p k * β σ r k * E m (fun c => w c * c p ^ 2 * c r ^ 2 * c k ^ 2) := by
  let g (c : J → ℝ) := w c * (c p * c r)
  have o1 : ∀ c, g (flip p c) = -g c := fun c => by simp only [g, hw p c, flip_self, flip_ne pr.symm]; ring
  have o2 : ∀ c, g (flip r c) = -g c := fun c => by simp only [g, hw r c, flip_self, flip_ne pr]; ring
  have e := E_odd_mul (m := m) p o1 (odd r fun c => Q σ c ^ 2)
  rw [E_odd_mul r o2] at e
  have hw' := (hw.sq p).sq r
  have pt : ∀ c, g c * odd p (odd r fun c => Q σ c ^ 2) c =
      8 * (w c * c p ^ 2 * c r ^ 2 * (ℓ σ p c * ℓ σ r c)) + 8 * β σ p r * (w c * c p ^ 2 * c r ^ 2 * Q σ c) -
        16 * β σ p r * (w c * c p ^ 2 * c r ^ 2 * (c p * ℓ σ p c)) - 16 * β σ p r * (w c * c p ^ 2 * c r ^ 2 * (c r * ℓ σ r c)) +
        16 * β σ p r ^ 2 * (w c * c p ^ 2 * c r ^ 2 * (c p * c r)) := fun c => by
    simp only [g, odd, Q_flip h0, ℓ_flip, flip_ne pr.symm, β_comm σ r p]
    ring
  simp only [pt, E_add, E_sub, E_mul, E_ℓℓ hw', E_Q h0 hw', E_cℓ hw', E_cross hw' pr, β_self h0] at e
  simp only [g] at e
  linarith
end AllLive.Witness.Pass
