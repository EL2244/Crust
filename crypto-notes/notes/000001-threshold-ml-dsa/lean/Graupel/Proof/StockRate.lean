import Graupel.Proof.StockRateEdge
noncomputable section
namespace Graupel.Proof.Sign.Stock
open Classical Finset Function
open Graupel (chance)
open scoped symmDiff ENNReal
set_option maxRecDepth 20000

def Z (k : Fin 256) (a : Ix) (ω : Draw Ix) : ℝ := side k a * (co (back k a) ω * co (back 0 a) ω)
def A (k : Fin 256) (ω : Draw Ix) : ℝ := ∑ a, heavy a * Z k a ω
def S (ω : Draw Ix) : ℝ := ∑ k ∈ K, A k ω ^ 2
def cy (c : Ix) (ω : Draw Ix) : ℝ := co c ω ^ 2 - s2
abbrev mid : ℝ := 4500000
abbrev tilt : ℝ := 1 / 3600
def g (a : Ix) : ℝ := 49 * heavy a + 254 * tilt * s2 * heavy a ^ 2
def L (ω : Draw Ix) : ℝ := ∑ a, g a * cy a ω
def C (ω : Draw Ix) : ℝ := ∑ x ∈ K ×ˢ (univ : Finset Ix), heavy x.2 ^ 2 * (cy (back x.1 x.2) ω * cy (back 0 x.2) ω)
def W (t : Fin 256 × Ix × Ix) (ω : Draw Ix) : ℝ := heavy t.2.1 * heavy t.2.2 * (Z t.1 t.2.1 ω * Z t.1 t.2.2 ω)
def Q (ω : Draw Ix) : ℝ := ∑ t ∈ Tq, W t ω
def mu : ℝ := 49 * s2 * (∑ a, heavy a) + mid + tilt * (127 * s2 ^ 2 * ∑ a, heavy a ^ 2)

theorem A_eq (ω : Draw Ix) (k : Fin 256) : ((correlation 1 36 (keyOf ω) (keyOf ω) k : ℤ) : ℝ) = A k ω := by
  rw [paired_eq]; exact sum_congr rfl fun a _ => by rw [Z]; ring
theorem sides_eq (ω : Draw Ix) :
    ((sideSum (fun k => correlation 1 36 (keyOf ω) (keyOf ω) k ^ 2) : ℤ) : ℝ) = S ω := by
  simp only [sideSum, S, K_def, Int.cast_sum, Int.cast_pow, A_eq]
theorem sum_back (k : Fin 256) (f : Ix → ℝ) : ∑ a, f (back k a) = ∑ a, f a := by
  exact Equiv.sum_comp (Involutive.toPerm _ (back_back k)) f
theorem heavy_back (k : Fin 256) (a : Ix) : heavy (back k a) = heavy a := rfl
theorem side_sq (k : Fin 256) (a : Ix) : side k a * side k a = 1 := by
  simp only [side]; split_ifs <;> norm_num
theorem side_zero (a : Ix) : side 0 a = 1 := by
  rcases eq_or_ne a.2 0 with h | h
  · simp [side, h]
  · have : ¬ a.2 ≤ 0 := fun h' => h (le_antisymm h' (Fin.zero_le _))
    simp [side, h, this]
theorem A_zero (ω : Draw Ix) : A 0 ω = ∑ a, heavy a * co a ω ^ 2 := by
  rw [← sum_back 0 fun a => heavy a * co a ω ^ 2]
  exact sum_congr rfl fun a _ => by rw [Z, side_zero, heavy_back]; ring
theorem sum_Tq (F : Fin 256 × Ix × Ix → ℝ) : ∑ t ∈ Tq, F t = ∑ k ∈ K, ∑ a, ∑ b ∈ univ.erase a, F (k, a, b) := by
  rw [Tq_def, sum_product]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter]
  congr 1
  ext b
  simp [eq_comm]
theorem sq_sum (x : Ix → ℝ) : (∑ a, x a) ^ 2 = ∑ a, x a ^ 2 + ∑ a, ∑ b ∈ univ.erase a, x a * x b := by
  rw [sq, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← add_sum_erase _ _ (mem_univ a), sq]
theorem term_sq (k : Fin 256) (a : Ix) (ω : Draw Ix) :
    (heavy a * Z k a ω) ^ 2 = heavy a ^ 2 * (cy (back k a) ω * cy (back 0 a) ω) + s2 * (heavy a ^ 2 * cy (back k a) ω) +
      s2 * (heavy a ^ 2 * cy (back 0 a) ω) + s2 ^ 2 * heavy a ^ 2 := by
  have := side_sq k a
  simp only [Z, cy]
  linear_combination (heavy a ^ 2 * co (back k a) ω ^ 2 * co (back 0 a) ω ^ 2) * this
theorem S_eq (ω : Draw Ix) :
    S ω = C ω + 254 * s2 * (∑ a, heavy a ^ 2 * cy a ω) + 127 * s2 ^ 2 * (∑ a, heavy a ^ 2) + Q ω := by
  have hb (k : Fin 256) : ∑ a, heavy a ^ 2 * cy (back k a) ω = ∑ a, heavy a ^ 2 * cy a ω :=
    sum_back k fun a => heavy a ^ 2 * cy a ω
  have hQ : Q ω = ∑ k ∈ K, ∑ a, ∑ b ∈ univ.erase a, heavy a * Z k a ω * (heavy b * Z k b ω) := by
    rw [Q, sum_Tq]
    exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [W]; ring
  simp only [S, A, sq_sum, sum_add_distrib, term_sq, ← mul_sum, hb, C, sum_product, hQ]
  rw [sum_const, card_K]
  simp only [sum_const, card_K, nsmul_eq_mul]
  push_cast; ring
theorem decomp (ω : Draw Ix) : 49 * A 0 ω + mid + tilt * S ω = mu + L ω + tilt * C ω + tilt * Q ω := by
  have h0 : A 0 ω = (∑ a, heavy a * cy a ω) + s2 * ∑ a, heavy a := by
    rw [A_zero, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by rw [cy]; ring
  have hL : L ω = 49 * (∑ a, heavy a * cy a ω) + 254 * tilt * s2 * ∑ a, heavy a ^ 2 * cy a ω := by
    rw [L, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by rw [g]; ring
  rw [h0, S_eq, hL, mu]; ring

theorem co_flip' (c d : Ix) (ω : Draw Ix) : co d (flip c ω) = (if d = c then -1 else 1) * co d ω := by
  split_ifs with h
  · subst h; rw [co_flip]; ring
  · rw [co_flip_ne h, one_mul]
theorem cy_flip (c d : Ix) (ω : Draw Ix) : cy d (flip c ω) = cy d ω := by
  rw [cy, cy, co_flip']; split_ifs <;> ring
theorem Z_flip {k : Fin 256} (hk : k ≠ 0) (a c : Ix) (ω : Draw Ix) :
    Z k a (flip c ω) = (if c ∈ edge k a then -1 else 1) * Z k a ω := by
  have ne := back_ne hk a
  simp only [Z, co_flip', edge, mem_insert, mem_singleton]
  by_cases h1 : back k a = c <;> by_cases h2 : back 0 a = c
  · exact absurd (h1.trans h2.symm) ne
  · simp [h1, h2, Ne.symm h2]; try ring
  · simp [h1, h2, Ne.symm h1]; try ring
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]
theorem sign_mul (c : Ix) (e f : Finset Ix) :
    (if c ∈ e then (-1 : ℝ) else 1) * (if c ∈ f then -1 else 1) = if c ∈ e ∆ f then -1 else 1 := by
  by_cases h1 : c ∈ e <;> by_cases h2 : c ∈ f <;> simp [mem_symmDiff, h1, h2]
theorem W_flip {t : Fin 256 × Ix × Ix} (ht : t ∈ Tq) (c : Ix) (ω : Draw Ix) :
    W t (flip c ω) = (if c ∈ odd t then -1 else 1) * W t ω := by
  have k0 := K_ne (mem_Tq.1 ht).1
  rw [W, W, Z_flip k0, Z_flip k0, odd, ← sign_mul]; ring
theorem mean_even_W {F : Draw Ix → ℝ} (hF : ∀ c ω, F (flip c ω) = F ω) {t : Fin 256 × Ix × Ix} (ht : t ∈ Tq) :
    mean (fun ω => F ω * W t ω) = 0 := by
  obtain ⟨c, hc⟩ := odd_nonempty ht
  exact mean_odd c fun ω => by rw [hF, W_flip ht, if_pos hc]; ring
theorem mean_W_W {t u : Fin 256 × Ix × Ix} (ht : t ∈ Tq) (hu : u ∈ Tq) (h : odd t ≠ odd u) :
    mean (fun ω => W t ω * W u ω) = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, ¬(c ∈ odd t ↔ c ∈ odd u) := by
    by_contra no; simp only [not_exists, not_not] at no; exact h (Finset.ext no)
  refine mean_odd c fun ω => ?_
  rw [W_flip ht, W_flip hu]
  by_cases h1 : c ∈ odd t <;> by_cases h2 : c ∈ odd u <;> simp only [h1, h2, if_true, if_false] at hc ⊢ <;>
    first | exact (hc trivial).elim | ring

theorem reads_cy (c : Ix) : Reads {c} (cy c) := fun ω ω' h => by simp only [cy, co, h c (mem_singleton_self c)]
theorem avoids_cy {c w : Ix} (h : c ≠ w) : Avoids {w} (cy c) := fun ω ω' e => by
  simp only [cy, co, e c (by simpa only [mem_singleton] using h)]
theorem avoids_sq {c w : Ix} (h : c ≠ w) (n : ℕ) : Avoids {w} (fun ω => co c ω ^ n) := fun ω ω' e => by
  simp only [co, e c (by simpa only [mem_singleton] using h)]
theorem reads_sq (c : Ix) (n : ℕ) : Reads {c} (fun ω => co c ω ^ n) := fun ω ω' h => by
  simp only [co, h c (mem_singleton_self c)]
theorem Avoids.mul {U : Finset Ix} {f g : Draw Ix → ℝ} (hf : Avoids U f) (hg : Avoids U g) :
    Avoids U (fun ω => f ω * g ω) := fun ω ω' e => by
  show f ω * g ω = f ω' * g ω'
  rw [hf ω ω' e, hg ω ω' e]
theorem mean_cy (c : Ix) : mean (cy c) = 0 := by
  rw [show cy c = fun ω => co c ω ^ 2 - s2 from rfl, mean_sub, mean_sq, mean_const, sub_self]
theorem mean_cy_sq (c : Ix) : mean (fun ω => cy c ω ^ 2) = m4 - s2 ^ 2 := by
  rw [mean_congr fun ω => show cy c ω ^ 2 = co c ω ^ 4 - 2 * s2 * co c ω ^ 2 + s2 ^ 2 by rw [cy]; ring,
    mean_add, mean_sub, mean_smul, mean_four, mean_sq, mean_const]; ring
theorem mean_cy_mul {w : Ix} {F : Draw Ix → ℝ} (hF : Avoids {w} F) : mean (fun ω => cy w ω * F ω) = 0 := by
  rw [mean_mul (reads_cy w) hF, mean_cy, zero_mul]
theorem mean_cy_cy {a b : Ix} (h : a ≠ b) : mean (fun ω => cy a ω * cy b ω) = 0 :=
  mean_cy_mul (avoids_cy (Ne.symm h))
theorem mean_sq_sq {u v : Ix} (h : u ≠ v) (n : ℕ) :
    mean (fun ω => co u ω ^ n * co v ω ^ n) = mean (fun ω => co u ω ^ n) * mean (fun ω => co v ω ^ n) :=
  mean_mul (reads_sq u n) (avoids_sq (Ne.symm h) n)
theorem mean_cy_sq_sq {u v : Ix} (h : u ≠ v) : mean (fun ω => cy u ω ^ 2 * cy v ω ^ 2) = (m4 - s2 ^ 2) ^ 2 := by
  rw [mean_mul (U := {u}) (fun ω ω' e => by simp only [cy, co, e u (mem_singleton_self u)])
    (fun ω ω' e => by simp only [cy, co, e v (by simpa only [mem_singleton] using Ne.symm h)]), mean_cy_sq, mean_cy_sq]; ring

theorem L_flip (c : Ix) (ω : Draw Ix) : L (flip c ω) = L ω := by simp only [L, cy_flip]
theorem C_flip (c : Ix) (ω : Draw Ix) : C (flip c ω) = C ω := by simp only [C, cy_flip]
theorem mean_L : mean L = 0 := by
  rw [show L = fun ω => ∑ a, g a * cy a ω from rfl, mean_sum]
  exact sum_eq_zero fun a _ => by rw [mean_smul, mean_cy, mul_zero]
theorem mean_C : mean C = 0 := by
  rw [show C = fun ω => ∑ x ∈ K ×ˢ (univ : Finset Ix), heavy x.2 ^ 2 * (cy (back x.1 x.2) ω * cy (back 0 x.2) ω) from rfl,
    mean_sum]
  exact sum_eq_zero fun x hx => by
    rw [mean_smul, mean_cy_cy (back_ne (K_ne (mem_product.1 hx).1) x.2), mul_zero]
theorem mean_Q : mean Q = 0 := by
  rw [show Q = fun ω => ∑ t ∈ Tq, W t ω from rfl, mean_sum]
  exact sum_eq_zero fun t ht => by
    simpa only [one_mul] using mean_even_W (F := fun _ => 1) (fun _ _ => rfl) ht
theorem mean_LC : mean (fun ω => L ω * C ω) = 0 := by
  have e (ω : Draw Ix) : L ω * C ω = ∑ a, ∑ x ∈ K ×ˢ (univ : Finset Ix),
      g a * heavy x.2 ^ 2 * (cy a ω * cy (back x.1 x.2) ω * cy (back 0 x.2) ω) := by
    rw [L, C, sum_mul]
    exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [mean_congr e, mean_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [mean_sum]
  refine sum_eq_zero fun x hx => ?_
  have uv := back_ne (K_ne (mem_product.1 hx).1) x.2
  rw [mean_smul]
  by_cases ha : back x.1 x.2 = a
  · rw [mean_congr fun ω => show cy a ω * cy (back x.1 x.2) ω * cy (back 0 x.2) ω =
      cy (back 0 x.2) ω * (cy a ω * cy (back x.1 x.2) ω) by ring,
      mean_cy_mul ((avoids_cy (ha ▸ uv)).mul (avoids_cy uv)), mul_zero]
  · rw [mean_congr fun ω => show cy a ω * cy (back x.1 x.2) ω * cy (back 0 x.2) ω =
      cy (back x.1 x.2) ω * (cy a ω * cy (back 0 x.2) ω) by ring,
      mean_cy_mul ((avoids_cy (Ne.symm ha)).mul (avoids_cy (Ne.symm uv))), mul_zero]
theorem mean_FQ {F : Draw Ix → ℝ} (hF : ∀ c ω, F (flip c ω) = F ω) : mean (fun ω => F ω * Q ω) = 0 := by
  simp only [Q, mul_sum]
  rw [mean_sum]
  exact sum_eq_zero fun t ht => mean_even_W hF ht

theorem mean_nonneg {f : Draw Ix → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ mean f := (mean_const 0).symm.le.trans (mean_le h)
theorem mean_L_sq : mean (fun ω => L ω ^ 2) ≤ (m4 - s2 ^ 2) * ∑ a, g a ^ 2 := by
  refine (mean_sq_sum_le univ (fun a ω => g a * cy a ω) (fun a b => a = b) (fun _ _ => Eq.symm)
    fun a _ b _ h => ?_).trans ?_
  · rw [mean_congr fun ω => show g a * cy a ω * (g b * cy b ω) = g a * g b * (cy a ω * cy b ω) by ring, mean_smul,
      mean_cy_cy h, mul_zero]
  · rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mean_congr fun ω => show (g a * cy a ω) ^ 2 = g a ^ 2 * cy a ω ^ 2 by ring, mean_smul, mean_cy_sq]
    have d : (#{u ∈ (univ : Finset Ix) | a = u} : ℝ) ≤ 1 := by
      exact_mod_cast (card_filter_le_one (fun x _ y _ hx hy => hx.symm.trans hy) : #{u ∈ (univ : Finset Ix) | a = u} ≤ 1)
    have : 0 ≤ g a ^ 2 * (m4 - s2 ^ 2) := by norm_num; positivity
    nlinarith
theorem mean_edge_zero {u v u' v' : Ix} (huv : v ≠ u) (hu' : u' ≠ u) (hv' : v' ≠ u) :
    mean (fun ω => cy u ω * cy v ω * (cy u' ω * cy v' ω)) = 0 := by
  rw [mean_congr fun ω => show cy u ω * cy v ω * (cy u' ω * cy v' ω) = cy u ω * (cy v ω * (cy u' ω * cy v' ω)) by ring]
  exact mean_cy_mul ((avoids_cy huv).mul ((avoids_cy hu').mul (avoids_cy hv')))
theorem mean_C_sq : mean (fun ω => C ω ^ 2) ≤ 127 * (∑ a, heavy a ^ 4) * (m4 - s2 ^ 2) ^ 2 := by
  refine (mean_sq_sum_le (K ×ˢ (univ : Finset Ix))
    (fun x ω => heavy x.2 ^ 2 * (cy (back x.1 x.2) ω * cy (back 0 x.2) ω)) (fun x y => edge x.1 x.2 = edge y.1 y.2)
    (fun _ _ => Eq.symm) fun x hx y hy h => ?_).trans ?_
  · have kx := K_ne (mem_product.1 hx).1
    have ky := K_ne (mem_product.1 hy).1
    have nsub : ¬ edge x.1 x.2 ⊆ edge y.1 y.2 := fun s =>
      h (eq_of_subset_of_card_le s (by rw [card_edge kx, card_edge ky]))
    obtain ⟨w, wx, wy⟩ := not_subset.1 nsub
    simp only [edge, mem_insert, mem_singleton, not_or] at wx wy
    rw [mean_congr fun ω => show heavy x.2 ^ 2 * (cy (back x.1 x.2) ω * cy (back 0 x.2) ω) *
        (heavy y.2 ^ 2 * (cy (back y.1 y.2) ω * cy (back 0 y.2) ω)) = heavy x.2 ^ 2 * heavy y.2 ^ 2 *
        (cy (back x.1 x.2) ω * cy (back 0 x.2) ω * (cy (back y.1 y.2) ω * cy (back 0 y.2) ω)) by ring, mean_smul]
    rcases wx with rfl | rfl
    · rw [mean_edge_zero (back_ne kx x.2).symm (Ne.symm wy.1) (Ne.symm wy.2), mul_zero]
    · rw [mean_congr fun ω => show cy (back x.1 x.2) ω * cy (back 0 x.2) ω * (cy (back y.1 y.2) ω * cy (back 0 y.2) ω) =
          cy (back 0 x.2) ω * cy (back x.1 x.2) ω * (cy (back y.1 y.2) ω * cy (back 0 y.2) ω) by ring,
        mean_edge_zero (back_ne kx x.2) (Ne.symm wy.1) (Ne.symm wy.2), mul_zero]
  · calc _ ≤ ∑ x ∈ K ×ˢ (univ : Finset Ix), heavy x.2 ^ 4 * (m4 - s2 ^ 2) ^ 2 := sum_le_sum fun x hx => by
          have kx := K_ne (mem_product.1 hx).1
          have d : (#{y ∈ K ×ˢ (univ : Finset Ix) | edge x.1 x.2 = edge y.1 y.2} : ℝ) ≤ 1 := by
            exact_mod_cast (card_filter_le_one fun y hy z hz ey ez => by
              obtain ⟨e1, e2⟩ := edge_inj (mem_product.1 hy).1 (mem_product.1 hz).1 (ey.symm.trans ez)
              exact Prod.ext e1 e2 : #{y ∈ K ×ˢ (univ : Finset Ix) | edge x.1 x.2 = edge y.1 y.2} ≤ 1)
          rw [mean_congr fun ω => show (heavy x.2 ^ 2 * (cy (back x.1 x.2) ω * cy (back 0 x.2) ω)) ^ 2 =
            heavy x.2 ^ 4 * (cy (back x.1 x.2) ω ^ 2 * cy (back 0 x.2) ω ^ 2) by ring, mean_smul,
            mean_cy_sq_sq (back_ne kx x.2)]
          have : 0 ≤ heavy x.2 ^ 4 * (m4 - s2 ^ 2) ^ 2 := by positivity
          nlinarith
      _ = _ := by
          simp only [sum_product, ← sum_mul, sum_const, card_K, nsmul_eq_mul]; push_cast; ring

theorem W_sq (t : Fin 256 × Ix × Ix) (ω : Draw Ix) : W t ω ^ 2 = heavy t.2.1 ^ 2 * heavy t.2.2 ^ 2 *
    (co (back t.1 t.2.1) ω ^ 2 * co (back 0 t.2.1) ω ^ 2 * (co (back t.1 t.2.2) ω ^ 2 * co (back 0 t.2.2) ω ^ 2)) := by
  have h1 := side_sq t.1 t.2.1
  have h2 := side_sq t.1 t.2.2
  simp only [W, Z]
  linear_combination (heavy t.2.1 ^ 2 * heavy t.2.2 ^ 2 * (co (back t.1 t.2.1) ω ^ 2 * co (back 0 t.2.1) ω ^ 2 *
    (co (back t.1 t.2.2) ω ^ 2 * co (back 0 t.2.2) ω ^ 2)) * side t.1 t.2.2 ^ 2) * h1 +
    (heavy t.2.1 ^ 2 * heavy t.2.2 ^ 2 * (co (back t.1 t.2.1) ω ^ 2 * co (back 0 t.2.1) ω ^ 2 *
    (co (back t.1 t.2.2) ω ^ 2 * co (back 0 t.2.2) ω ^ 2))) * h2
theorem mean_four_sq {p q r s : Ix} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    mean (fun ω => co p ω ^ 2 * co q ω ^ 2 * (co r ω ^ 2 * co s ω ^ 2)) = s2 ^ 4 := by
  rw [mean_congr fun ω => show co p ω ^ 2 * co q ω ^ 2 * (co r ω ^ 2 * co s ω ^ 2) =
    co p ω ^ 2 * (co q ω ^ 2 * (co r ω ^ 2 * co s ω ^ 2)) by ring,
    mean_mul (reads_sq p 2) ((avoids_sq hpq.symm 2).mul ((avoids_sq hpr.symm 2).mul (avoids_sq hps.symm 2))),
    mean_mul (reads_sq q 2) ((avoids_sq hqr.symm 2).mul (avoids_sq hqs.symm 2)), mean_sq_sq hrs 2,
    mean_sq, mean_sq, mean_sq, mean_sq]
  ring
theorem mean_four_le {p q r s : Ix} (hpq : p ≠ q) (hrs : r ≠ s) :
    mean (fun ω => co p ω ^ 2 * co q ω ^ 2 * (co r ω ^ 2 * co s ω ^ 2)) ≤ m4 ^ 2 := by
  calc _ ≤ mean (fun ω => 1 / 2 * (co p ω ^ 4 * co q ω ^ 4) + 1 / 2 * (co r ω ^ 4 * co s ω ^ 4)) :=
        mean_le fun ω => by nlinarith [sq_nonneg (co p ω ^ 2 * co q ω ^ 2 - co r ω ^ 2 * co s ω ^ 2)]
    _ = m4 ^ 2 := by
        rw [mean_add, mean_smul, mean_smul, mean_sq_sq hpq 4, mean_sq_sq hrs 4, mean_four, mean_four, mean_four,
          mean_four]; ring
theorem Q_term {t : Fin 256 × Ix × Ix} (ht : t ∈ Tq) :
    (#{u ∈ Tq | odd t = odd u} : ℝ) * mean (fun ω => W t ω ^ 2) ≤
      6 * s2 ^ 4 * (heavy t.2.1 ^ 2 * heavy t.2.2 ^ 2) +
        if ¬Disjoint (edge t.1 t.2.1) (edge t.1 t.2.2) then 508 * m4 ^ 2 * (heavy t.2.1 ^ 2 * heavy t.2.2 ^ 2) else 0 := by
  have deg := fiber_le ht
  rw [filter_congr fun u _ => eq_comm] at deg
  rw [mean_congr (W_sq t), mean_smul]
  have k0 := K_ne (mem_Tq.1 ht).1
  have hh : 0 ≤ heavy t.2.1 ^ 2 * heavy t.2.2 ^ 2 := by positivity
  have m0 : 0 ≤ mean (fun ω => co (back t.1 t.2.1) ω ^ 2 * co (back 0 t.2.1) ω ^ 2 *
      (co (back t.1 t.2.2) ω ^ 2 * co (back 0 t.2.2) ω ^ 2)) := mean_nonneg fun ω => by positivity
  rcases odd_cases ht with ⟨c4, d⟩ | ⟨c2, d⟩
  · rw [if_pos c4] at deg
    have dj : ∀ x ∈ edge t.1 t.2.1, ∀ y ∈ edge t.1 t.2.2, x ≠ y := fun x hx y hy e =>
      Finset.disjoint_left.1 d hx (e ▸ hy)
    have p1 : back t.1 t.2.1 ∈ edge t.1 t.2.1 := mem_edge.2 (.inl (back_back _ _).symm)
    have p2 : back 0 t.2.1 ∈ edge t.1 t.2.1 := mem_edge.2 (.inr (back_back _ _).symm)
    have q1 : back t.1 t.2.2 ∈ edge t.1 t.2.2 := mem_edge.2 (.inl (back_back _ _).symm)
    have q2 : back 0 t.2.2 ∈ edge t.1 t.2.2 := mem_edge.2 (.inr (back_back _ _).symm)
    rw [mean_four_sq (back_ne k0 _) (dj _ p1 _ q1) (dj _ p1 _ q2) (dj _ p2 _ q1) (dj _ p2 _ q2) (back_ne k0 _),
      if_neg (not_not.2 d), add_zero]
    have : (#{u ∈ Tq | odd t = odd u} : ℝ) ≤ 6 := by exact_mod_cast deg
    have : 0 ≤ heavy t.2.1 ^ 2 * heavy t.2.2 ^ 2 * s2 ^ 4 := mul_nonneg hh (by norm_num)
    nlinarith
  · have n4 : #(odd t) ≠ 4 := by omega
    rw [if_neg n4] at deg
    rw [if_pos d]
    have m1 := mean_four_le (back_ne k0 t.2.1) (back_ne k0 t.2.2)
    have d508 : (#{u ∈ Tq | odd t = odd u} : ℝ) ≤ 508 := by exact_mod_cast deg
    have : 0 ≤ 6 * s2 ^ 4 * (heavy t.2.1 ^ 2 * heavy t.2.2 ^ 2) := mul_nonneg (by norm_num) hh
    calc _ ≤ 508 * (heavy t.2.1 ^ 2 * heavy t.2.2 ^ 2 * m4 ^ 2) :=
          mul_le_mul d508 (mul_le_mul_of_nonneg_left m1 hh) (mul_nonneg hh m0) (by norm_num)
      _ ≤ _ := by nlinarith
theorem near_sum (k : Fin 256) (a : Ix) :
    ∑ b ∈ univ.erase a, (if ¬Disjoint (edge k a) (edge k b) then 508 * m4 ^ 2 * (heavy a ^ 2 * heavy b ^ 2) else 0) ≤
      2 * (508 * m4 ^ 2 * heavy a ^ 4) := by
  rw [← sum_filter]
  have hb : ∀ b ∈ (univ.erase a).filter (fun b => ¬Disjoint (edge k a) (edge k b)),
      508 * m4 ^ 2 * (heavy a ^ 2 * heavy b ^ 2) = 508 * m4 ^ 2 * heavy a ^ 4 := fun b hb => by
    rw [mem_filter, mem_erase] at hb
    rcases near hb.1.1 hb.2 with rfl | rfl <;> simp only [heavy_back] <;> ring
  rw [sum_congr rfl hb, sum_const, nsmul_eq_mul]
  have c : #((univ.erase a).filter (fun b => ¬Disjoint (edge k a) (edge k b))) ≤ 2 :=
    (card_le_card fun b hb => by
      rw [mem_filter, mem_erase] at hb; rw [mem_filter]; exact ⟨mem_univ b, hb.1.1, hb.2⟩).trans (near_le k a)
  have : (#((univ.erase a).filter (fun b => ¬Disjoint (edge k a) (edge k b))) : ℝ) ≤ 2 := by exact_mod_cast c
  have : 0 ≤ 508 * m4 ^ 2 * heavy a ^ 4 := by positivity
  nlinarith
theorem mean_Q_sq :
    mean (fun ω => Q ω ^ 2) ≤ 127 * (6 * s2 ^ 4 * (∑ a, heavy a ^ 2) ^ 2 + 1016 * m4 ^ 2 * ∑ a, heavy a ^ 4) := by
  refine (mean_sq_sum_le Tq W (fun t u => odd t = odd u) (fun _ _ => Eq.symm)
    fun t ht u hu h => mean_W_W ht hu h).trans ?_
  refine (sum_le_sum fun t ht => Q_term ht).trans ?_
  rw [sum_add_distrib, sum_Tq, sum_Tq]
  have first : ∑ k ∈ K, ∑ a, ∑ b ∈ univ.erase a, 6 * s2 ^ 4 * (heavy (k, a, b).2.1 ^ 2 * heavy (k, a, b).2.2 ^ 2) ≤
      127 * (6 * s2 ^ 4 * (∑ a, heavy a ^ 2) ^ 2) := by
    have e : ∑ a : Ix, ∑ b : Ix, 6 * s2 ^ 4 * (heavy a ^ 2 * heavy b ^ 2) = 6 * s2 ^ 4 * (∑ a, heavy a ^ 2) ^ 2 := by
      rw [sq (∑ a, heavy a ^ 2), sum_mul_sum, mul_sum]
      exact sum_congr rfl fun a _ => by rw [mul_sum]
    calc _ ≤ ∑ k ∈ K, ∑ a : Ix, ∑ b : Ix, 6 * s2 ^ 4 * (heavy a ^ 2 * heavy b ^ 2) :=
          sum_le_sum fun k _ => sum_le_sum fun a _ =>
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => by positivity
      _ = _ := by rw [e, sum_const, card_K, nsmul_eq_mul]; norm_num
  have second : ∑ k ∈ K, ∑ a, ∑ b ∈ univ.erase a, (if ¬Disjoint (edge (k, a, b).1 (k, a, b).2.1) (edge (k, a, b).1 (k, a, b).2.2)
      then 508 * m4 ^ 2 * (heavy (k, a, b).2.1 ^ 2 * heavy (k, a, b).2.2 ^ 2) else 0) ≤
      127 * (1016 * m4 ^ 2 * ∑ a, heavy a ^ 4) := by
    calc _ ≤ ∑ k ∈ K, ∑ a : Ix, 2 * (508 * m4 ^ 2 * heavy a ^ 4) := sum_le_sum fun k _ => sum_le_sum fun a _ => near_sum k a
      _ = _ := by rw [sum_const, card_K, nsmul_eq_mul, ← mul_sum, ← mul_sum]; norm_num; ring
  linarith

def X (ω : Draw Ix) : ℝ := L ω + tilt * C ω + tilt * Q ω
def V : ℝ := (m4 - s2 ^ 2) * (∑ a, g a ^ 2) + tilt ^ 2 * (127 * (∑ a, heavy a ^ 4) * (m4 - s2 ^ 2) ^ 2) +
  tilt ^ 2 * (127 * (6 * s2 ^ 4 * (∑ a, heavy a ^ 2) ^ 2 + 1016 * m4 ^ 2 * ∑ a, heavy a ^ 4))
theorem X_eq (ω : Draw Ix) : X ω = 49 * A 0 ω + mid + tilt * S ω - mu := by rw [decomp, X]; ring
theorem mean_X : mean X = 0 := by
  rw [show X = fun ω => L ω + tilt * C ω + tilt * Q ω from rfl, mean_add, mean_add, mean_smul, mean_smul,
    mean_L, mean_C, mean_Q]; ring
theorem mean_X_sq : mean (fun ω => X ω ^ 2) ≤ V := by
  rw [mean_congr fun ω => show X ω ^ 2 = L ω ^ 2 + tilt ^ 2 * C ω ^ 2 + tilt ^ 2 * Q ω ^ 2 + 2 * tilt * (L ω * C ω) +
      2 * tilt * (L ω * Q ω) + 2 * tilt ^ 2 * (C ω * Q ω) by rw [X]; ring]
  rw [mean_add, mean_add, mean_add, mean_add, mean_add, mean_smul, mean_smul, mean_smul, mean_smul, mean_smul,
    mean_LC, mean_FQ L_flip, mean_FQ C_flip, V]
  have := mean_L_sq
  have := mean_C_sq
  have := mean_Q_sq
  have : 0 ≤ tilt ^ 2 := by positivity
  nlinarith

theorem V_nonneg : 0 ≤ V := (mean_nonneg fun ω => sq_nonneg (X ω)).trans mean_X_sq
theorem cantelli {lam : ℝ} (hl : 0 < lam) :
    (#{ω : Draw Ix | lam < X ω} : ℝ) / Fintype.card (Draw Ix) ≤ V / (V + lam ^ 2) := by
  have V0 := V_nonneg
  set u := V / lam with hu
  have u0 : 0 ≤ u := div_nonneg V0 hl.le
  have t0 : 0 < (lam + u) ^ 2 := by positivity
  have c := count_le (P := fun ω => lam < X ω) (F := fun ω => (X ω + u) ^ 2) t0 (fun ω => sq_nonneg _)
    fun ω h => by
      have : lam + u ≤ X ω + u := by linarith
      nlinarith
  have mF : mean (fun ω => (X ω + u) ^ 2) ≤ V + u ^ 2 := by
    rw [mean_congr fun ω => show (X ω + u) ^ 2 = X ω ^ 2 + 2 * u * X ω + u ^ 2 by ring, mean_add, mean_add, mean_smul,
      mean_const, mean_X]
    linarith [mean_X_sq]
  calc _ ≤ mean (fun ω => (X ω + u) ^ 2) / (lam + u) ^ 2 := c
    _ ≤ (V + u ^ 2) / (lam + u) ^ 2 := div_le_div_of_nonneg_right mF t0.le
    _ = V / (V + lam ^ 2) := by
        rw [hu]
        have : V + lam ^ 2 ≠ 0 := by positivity
        field_simp
        ring

theorem sum_heavy_fn (f : ℝ → ℝ) : ∑ a : Ix, f (heavy a) = 1280 * f 1 + 1536 * f 36 := by
  rw [Fintype.sum_prod_type]
  simp only [heavy]
  simp [Fin.sum_univ_succ]
  ring
theorem V_val : V = 1252151483019362192 / 1366875 := by
  have h1 := sum_heavy_fn fun h => h ^ 2
  have h2 := sum_heavy_fn fun h => h ^ 4
  have h3 := sum_heavy_fn fun h => (49 * h + 254 * tilt * s2 * h ^ 2) ^ 2
  rw [V, show (∑ a, g a ^ 2) = ∑ a, (49 * heavy a + 254 * tilt * s2 * heavy a ^ 2) ^ 2 from rfl, h1, h2, h3]
  norm_num
theorem mu_val : mu = 2114476832 / 81 := by
  have h0 := sum_heavy_fn fun h => h
  have h1 := sum_heavy_fn fun h => h ^ 2
  rw [mu, h0, h1]
  norm_num

theorem pass_eq : keyTestRate =
    (#{ω : Draw Ix | KeyTest (keyOf ω)} : ℝ) / Fintype.card (Draw Ix) := by
  rw [keyTestRate, chance_stock, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
theorem S_nonneg (ω : Draw Ix) : 0 ≤ S ω := sum_nonneg fun _ _ => sq_nonneg _
theorem tested_iff (ω : Draw Ix) (b : ℝ) :
    49 * (correlation 1 36 (keyOf ω) (keyOf ω) 0 : ℝ) + 2 * √(1250 * sideSum (correlation 1 36 (keyOf ω) (keyOf ω) · ^ 2)) ≤ b ↔
      49 * A 0 ω + 2 * √(1250 * S ω) ≤ b := by
  rw [A_eq, ← sides_eq]
theorem root_le (ω : Draw Ix) : 2 * √(1250 * S ω) ≤ mid + tilt * S ω := by
  have s0 := S_nonneg ω
  have r0 := Real.sqrt_nonneg (1250 * S ω)
  have r2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1250 * S ω)
  show 2 * √(1250 * S ω) ≤ 4500000 + 1 / 3600 * S ω
  nlinarith [sq_nonneg (√(1250 * S ω) - 4500000)]
theorem fails (ω : Draw Ix) (h : ¬ KeyTest (keyOf ω)) : 143673568 / 81 < X ω := by
  have h' : ¬ (49 * A 0 ω + 2 * √(1250 * S ω) ≤ 5280 ^ 2) := by
    rw [← tested_iff]; exact h
  rw [X_eq, mu_val]
  have := root_le ω
  have h'' := not_le.1 h'
  norm_num at h'' this ⊢
  linarith

set_option linter.constructorNameAsVariable false in
theorem rate : 3 / 4 ≤ keyTestRate := by
  rw [pass_eq]
  have n := card_pos (ι := Ix)
  have split : #{ω : Draw Ix | KeyTest (keyOf ω)} + #{ω : Draw Ix | ¬ KeyTest (keyOf ω)} =
      Fintype.card (Draw Ix) := by rw [card_filter_add_card_filter_not, card_univ]
  have sub : #{ω : Draw Ix | ¬ KeyTest (keyOf ω)} ≤ #{ω : Draw Ix | 143673568 / 81 < X ω} :=
    card_le_card fun ω hω => by
      simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact fails ω hω
  have ct := cantelli (lam := 143673568 / 81) (by norm_num)
  rw [V_val] at ct
  have sub' : (#{ω : Draw Ix | ¬ KeyTest (keyOf ω)} : ℝ) ≤ #{ω : Draw Ix | 143673568 / 81 < X ω} := by
    exact_mod_cast sub
  have split' : (#{ω : Draw Ix | KeyTest (keyOf ω)} : ℝ) + #{ω : Draw Ix | ¬ KeyTest (keyOf ω)} =
      Fintype.card (Draw Ix) := by exact_mod_cast split
  have q : (1252151483019362192 / 1366875 : ℝ) / (1252151483019362192 / 1366875 + (143673568 / 81) ^ 2) ≤ 1 / 4 := by
    norm_num
  have ct' := ct.trans q
  rw [div_le_iff₀ n] at ct'
  rw [le_div_iff₀ n]
  linarith

end Graupel.Proof.Sign.Stock
