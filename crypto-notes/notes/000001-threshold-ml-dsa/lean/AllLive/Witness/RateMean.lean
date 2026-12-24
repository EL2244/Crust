import Mathlib
/-! # Means over independent coefficients, each uniform on `[-4, 4]` or zero -/
noncomputable section
namespace AllLive.Witness.Pass
open Classical Function Finset
variable {J : Type} [Fintype J] [DecidableEq J] (m : J → ℝ)

/-- The coefficients from digits, under the mask `m`. -/
def value (ω : J → Fin 9) : J → ℝ := fun j => m j * ((ω j : ℝ) - 4)
/-- The mean of `f`. -/
def E (f : (J → ℝ) → ℝ) : ℝ := (∑ ω : J → Fin 9, f (value m ω)) / Fintype.card (J → Fin 9)
variable {m}
theorem card_pos' : (0 : ℝ) < Fintype.card (J → Fin 9) := by exact_mod_cast Fintype.card_pos
theorem E_add (f g : (J → ℝ) → ℝ) : E m (fun c => f c + g c) = E m f + E m g := by simp only [E, sum_add_distrib, add_div]
theorem E_sub (f g : (J → ℝ) → ℝ) : E m (fun c => f c - g c) = E m f - E m g := by simp only [E, sum_sub_distrib, sub_div]
theorem E_mul (k : ℝ) (f : (J → ℝ) → ℝ) : E m (fun c => k * f c) = k * E m f := by simp only [E, ← mul_sum, mul_div_assoc]
theorem E_sum {ι : Type} (s : Finset ι) (f : ι → (J → ℝ) → ℝ) : E m (fun c => ∑ i ∈ s, f i c) = ∑ i ∈ s, E m (f i) := by
  simp only [E, ← sum_div]; rw [sum_comm]
theorem E_const (k : ℝ) : E m (fun _ => k) = k := by
  simp only [E, sum_const, card_univ, nsmul_eq_mul]; exact mul_div_cancel_left₀ _ card_pos'.ne'
theorem E_congr {f g : (J → ℝ) → ℝ} (h : ∀ c, f c = g c) : E m f = E m g := congrArg _ (funext h)
theorem E_mono {f g : (J → ℝ) → ℝ} (h : ∀ c, f c ≤ g c) : E m f ≤ E m g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) card_pos'.le

/-- The sign at place `p` is changed. -/
def flip (p : J) (c : J → ℝ) : J → ℝ := update c p (-c p)
omit [Fintype J] in
theorem flip_self (p : J) (c : J → ℝ) : flip p c p = -c p := update_self ..
omit [Fintype J] in
theorem flip_ne {p q : J} (h : q ≠ p) (c : J → ℝ) : flip p c q = c q := update_of_ne h ..
omit [Fintype J] in
theorem flip_sq (p q : J) (c : J → ℝ) : flip p c q ^ 2 = c q ^ 2 := by
  by_cases h : q = p
  · subst h; rw [flip_self, neg_sq]
  · rw [flip_ne h]
omit [Fintype J] in
theorem flip_flip (p : J) (c : J → ℝ) : flip p (flip p c) = c := by
  funext q
  by_cases h : q = p
  · subst h; rw [flip_self, flip_self, neg_neg]
  · rw [flip_ne h, flip_ne h]
theorem E_flip (p : J) (f : (J → ℝ) → ℝ) : E m (fun c => f (flip p c)) = E m f := by
  have inv : Involutive fun ω : J → Fin 9 => update ω p (ω p).rev := fun ω => by simp
  unfold E; congr 1
  rw [← Equiv.sum_comp inv.toPerm]
  refine sum_congr rfl fun ω _ => congrArg f (funext fun q => ?_)
  by_cases h : q = p
  · subst h
    have : ((ω q).rev : ℝ) = 8 - ω q := by rw [Fin.val_rev, Nat.cast_sub (by have := (ω q).2; omega)]; push_cast; ring
    simp only [flip_self, value, Involutive.coe_toPerm, update_self, this]; ring
  · simp only [flip_ne h, value, Involutive.coe_toPerm, update_of_ne h]
theorem E_odd (p : J) {f : (J → ℝ) → ℝ} (h : ∀ c, f (flip p c) = -f c) : E m f = 0 := by
  have := E_flip (m := m) p f
  simp only [h] at this
  have e : E m (fun c => -f c) = -E m f := by rw [← neg_one_mul, ← E_mul]; exact E_congr fun c => by ring
  linarith
/-- The part of `f` that is odd at the place `p`, doubled. -/
def odd (p : J) (f : (J → ℝ) → ℝ) (c : J → ℝ) : ℝ := f c - f (flip p c)
theorem E_odd_mul (p : J) {g : (J → ℝ) → ℝ} (h : ∀ c, g (flip p c) = -g c) (f : (J → ℝ) → ℝ) :
    E m (fun c => g c * odd p f c) = 2 * E m (fun c => g c * f c) := by
  have := E_flip (m := m) p fun c => g c * f (flip p c)
  simp only [h, flip_flip] at this
  have e : E m (fun c => -g c * f c) = -E m (fun c => g c * f c) := by
    rw [← neg_one_mul, ← E_mul]; exact E_congr fun c => by ring
  simp only [odd, mul_sub, E_sub]; linarith

/-- `f` does not read the place `p`. -/
def Free (p : J) (f : (J → ℝ) → ℝ) : Prop := ∀ c v, f (update c p v) = f c
/-- A factor that reads one place alone splits off. -/
theorem E_split (p : J) (g : ℝ → ℝ) {f : (J → ℝ) → ℝ} (h : Free p f) :
    E m (fun c => g (c p) * f c) = (∑ v : Fin 9, g (m p * ((v : ℝ) - 4))) / 9 * E m f := by
  have key (F : (J → Fin 9) → ℝ) : ∑ ω, ∑ v, F (update ω p v) = 9 * ∑ ω, F ω := by
    have inv : Involutive fun x : (J → Fin 9) × Fin 9 => (update x.1 p x.2, x.1 p) := fun x => by simp
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp inv.toPerm]
    simp only [Involutive.coe_toPerm, update_idem, update_eq_self, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sum]; rfl
  have e := key fun ω => g (value m ω p) * f (value m ω)
  have u (ω : J → Fin 9) (v : Fin 9) : value m (update ω p v) = update (value m ω) p (m p * ((v : ℝ) - 4)) := by
    funext q
    by_cases c : q = p
    · subst c; simp [value]
    · simp [value, update_of_ne c]
  simp only [u, update_self, h _ _, ← sum_mul, ← mul_sum] at e
  unfold E
  rw [← mul_div_assoc, div_mul_eq_mul_div, e, mul_div_cancel_left₀ _ (by norm_num : (9 : ℝ) ≠ 0)]
/-- The second and fourth moments of one coefficient. -/
def s2 : ℝ := 20 / 3
def s4 : ℝ := 708 / 9
variable (hm : ∀ j, m j = 0 ∨ m j = 1)
include hm
theorem E_two (p : J) {f : (J → ℝ) → ℝ} (h : Free p f) : E m (fun c => c p ^ 2 * f c) = m p * s2 * E m f := by
  rw [E_split p (· ^ 2) h]; congr 1
  rcases hm p with e | e <;> simp [e, s2, Fin.sum_univ_succ] <;> norm_num
theorem E_four (p : J) {f : (J → ℝ) → ℝ} (h : Free p f) : E m (fun c => c p ^ 4 * f c) = m p * s4 * E m f := by
  rw [E_split p (· ^ 4) h]; congr 1
  rcases hm p with e | e <;> simp [e, s4, Fin.sum_univ_succ] <;> norm_num
omit [Fintype J] [DecidableEq J] in
theorem m_nonneg (p : J) : 0 ≤ m p := by rcases hm p with e | e <;> simp [e]
omit [Fintype J] [DecidableEq J] in
theorem m_le (p : J) : m p ≤ 1 := by rcases hm p with e | e <;> simp [e]
theorem E_sq1 (p : J) : E m (fun c => c p ^ 2) = m p * s2 := by
  have := E_two hm p (f := fun _ => 1) fun _ _ => rfl
  simpa only [mul_one, E_const] using this
theorem E_sq2 {p q : J} (pq : p ≠ q) : E m (fun c => c p ^ 2 * c q ^ 2) = m p * m q * s2 ^ 2 := by
  rw [E_two hm p fun c v => by rw [update_of_ne pq.symm], E_sq1 hm]; ring
theorem E_sq3 {p q r : J} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    E m (fun c => c p ^ 4 * (c q ^ 2 * c r ^ 2)) = m p * m q * m r * (s4 * s2 ^ 2) := by
  rw [E_four hm p fun c v => by rw [update_of_ne pq.symm, update_of_ne pr.symm], E_sq2 hm qr]; ring
theorem E_sq4 {p q r s : J} (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    E m (fun c => c p ^ 2 * c q ^ 2 * c r ^ 2 * c s ^ 2) = m p * m q * m r * m s * s2 ^ 4 := by
  rw [E_congr (g := fun c => c p ^ 2 * (c q ^ 2 * (c r ^ 2 * c s ^ 2))) fun c => by ring,
    E_two hm p fun c v => by rw [update_of_ne pq.symm, update_of_ne pr.symm, update_of_ne ps.symm],
    E_two hm q fun c v => by rw [update_of_ne qr.symm, update_of_ne qs.symm], E_sq2 hm rs]; ring
/-- The square of a coefficient less its mean. -/
def U (m : J → ℝ) (p : J) (c : J → ℝ) : ℝ := c p ^ 2 - m p * s2
theorem E_U (p : J) {f : (J → ℝ) → ℝ} (h : Free p f) : E m (fun c => U m p c * f c) = 0 := by
  simp only [U, sub_mul, E_sub, E_mul, E_two hm p h, sub_self]
theorem E_UU (p : J) {f : (J → ℝ) → ℝ} (h : Free p f) : E m (fun c => U m p c ^ 2 * f c) = m p * (s4 - s2 ^ 2) * E m f := by
  rw [E_congr (g := fun c => c p ^ 4 * f c - 2 * (m p * s2) * (c p ^ 2 * f c) + (m p * s2) ^ 2 * f c) fun c => by unfold U; ring,
    E_add, E_sub, E_mul, E_mul, E_four hm p h, E_two hm p h]
  rcases hm p with e | e <;> rw [e] <;> ring
end AllLive.Witness.Pass
