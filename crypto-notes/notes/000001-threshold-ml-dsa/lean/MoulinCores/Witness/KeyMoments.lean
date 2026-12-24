import MoulinCores.Statement.Numbers
import Graupel.Proof.StockRate

/-! # The first two moments of the two values that the key test reads

The steps are those for the key test of Graupel, with the weight 1 on `s₁` and any weight on `s₂`. Serac takes the weight 0. -/
noncomputable section
namespace MoulinCores.Witness.Moments
open Classical Finset Function
open Graupel.Proof.Sign.Stock hiding A S C W Q L g A_zero term_sq S_eq W_flip mean_even_W mean_W_W C_flip mean_C mean_Q mean_FQ mean_C_sq W_sq Q_term near_sum mean_Q_sq L_flip mean_L mean_LC mean_L_sq X V X_eq mean_X mean_X_sq cantelli V_val rate fails A_eq sides_eq
open scoped symmDiff ENNReal
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

/-- The weight on `s₂`. -/
class Weight where second : ℝ
section Weighted
variable [Weight]
def light (a : Ix) : ℝ := if (a.1 : ℕ) < 5 then 1 else Weight.second
def A (k : Fin 256) (ω : Draw Ix) : ℝ := ∑ a, light a * Z k a ω
def S (ω : Draw Ix) : ℝ := ∑ k ∈ K, A k ω ^ 2
def C (ω : Draw Ix) : ℝ := ∑ x ∈ K ×ˢ (univ : Finset Ix), light x.2 ^ 2 * (cy (back x.1 x.2) ω * cy (back 0 x.2) ω)
def W (t : Fin 256 × Ix × Ix) (ω : Draw Ix) : ℝ := light t.2.1 * light t.2.2 * (Z t.1 t.2.1 ω * Z t.1 t.2.2 ω)
def Q (ω : Draw Ix) : ℝ := ∑ t ∈ Tq, W t ω
theorem light_back (k : Fin 256) (a : Ix) : light (back k a) = light a := rfl
theorem A_zero (ω : Draw Ix) : A 0 ω = ∑ a, light a * co a ω ^ 2 := by
  rw [← sum_back 0 fun a => light a * co a ω ^ 2]
  exact sum_congr rfl fun a _ => by rw [Z, side_zero, light_back]; ring
theorem term_sq (k : Fin 256) (a : Ix) (ω : Draw Ix) :
    (light a * Z k a ω) ^ 2 = light a ^ 2 * (cy (back k a) ω * cy (back 0 a) ω) + s2 * (light a ^ 2 * cy (back k a) ω) +
      s2 * (light a ^ 2 * cy (back 0 a) ω) + s2 ^ 2 * light a ^ 2 := by
  have := side_sq k a
  simp only [Z, cy]
  linear_combination (light a ^ 2 * co (back k a) ω ^ 2 * co (back 0 a) ω ^ 2) * this
theorem S_eq (ω : Draw Ix) :
    S ω = C ω + 254 * s2 * (∑ a, light a ^ 2 * cy a ω) + 127 * s2 ^ 2 * (∑ a, light a ^ 2) + Q ω := by
  have hb (k : Fin 256) : ∑ a, light a ^ 2 * cy (back k a) ω = ∑ a, light a ^ 2 * cy a ω :=
    sum_back k fun a => light a ^ 2 * cy a ω
  have hQ : Q ω = ∑ k ∈ K, ∑ a, ∑ b ∈ univ.erase a, light a * Z k a ω * (light b * Z k b ω) := by
    rw [Q, sum_Tq]
    exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [W]; ring
  simp only [S, A, sq_sum, sum_add_distrib, term_sq, ← mul_sum, hb, C, sum_product, hQ]
  rw [sum_const, card_K]
  simp only [sum_const, card_K, nsmul_eq_mul]
  push_cast; ring
theorem W_flip {t : Fin 256 × Ix × Ix} (ht : t ∈ Tq) (c : Ix) (ω : Draw Ix) :
    W t (Graupel.Proof.Sign.Stock.flip c ω) = (if c ∈ odd t then -1 else 1) * W t ω := by
  have k0 := K_ne (mem_Tq.1 ht).1
  rw [W, W, Z_flip k0, Z_flip k0, odd, ← sign_mul]; ring
theorem mean_even_W {F : Draw Ix → ℝ} (hF : ∀ c ω, F (Graupel.Proof.Sign.Stock.flip c ω) = F ω) {t : Fin 256 × Ix × Ix} (ht : t ∈ Tq) :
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
theorem C_flip (c : Ix) (ω : Draw Ix) : C (Graupel.Proof.Sign.Stock.flip c ω) = C ω := by simp only [C, cy_flip]
theorem mean_C : mean C = 0 := by
  rw [show C = fun ω => ∑ x ∈ K ×ˢ (univ : Finset Ix), light x.2 ^ 2 * (cy (back x.1 x.2) ω * cy (back 0 x.2) ω) from rfl,
    mean_sum]
  exact sum_eq_zero fun x hx => by
    rw [mean_smul, mean_cy_cy (back_ne (K_ne (mem_product.1 hx).1) x.2), mul_zero]
theorem mean_Q : mean Q = 0 := by
  rw [show Q = fun ω => ∑ t ∈ Tq, W t ω from rfl, mean_sum]
  exact sum_eq_zero fun t ht => by
    simpa only [one_mul] using mean_even_W (F := fun _ => 1) (fun _ _ => rfl) ht
theorem mean_FQ {F : Draw Ix → ℝ} (hF : ∀ c ω, F (Graupel.Proof.Sign.Stock.flip c ω) = F ω) : mean (fun ω => F ω * Q ω) = 0 := by
  simp only [Q, mul_sum]
  rw [mean_sum]
  exact sum_eq_zero fun t ht => mean_even_W hF ht
theorem mean_C_sq : mean (fun ω => C ω ^ 2) ≤ 127 * (∑ a, light a ^ 4) * (m4 - s2 ^ 2) ^ 2 := by
  refine (mean_sq_sum_le (K ×ˢ (univ : Finset Ix))
    (fun x ω => light x.2 ^ 2 * (cy (back x.1 x.2) ω * cy (back 0 x.2) ω)) (fun x y => edge x.1 x.2 = edge y.1 y.2)
    (fun _ _ => Eq.symm) fun x hx y hy h => ?_).trans ?_
  · have kx := K_ne (mem_product.1 hx).1
    have ky := K_ne (mem_product.1 hy).1
    have nsub : ¬ edge x.1 x.2 ⊆ edge y.1 y.2 := fun s =>
      h (eq_of_subset_of_card_le s (by rw [card_edge kx, card_edge ky]))
    obtain ⟨w, wx, wy⟩ := not_subset.1 nsub
    simp only [edge, mem_insert, mem_singleton, not_or] at wx wy
    rw [mean_congr fun ω => show light x.2 ^ 2 * (cy (back x.1 x.2) ω * cy (back 0 x.2) ω) *
        (light y.2 ^ 2 * (cy (back y.1 y.2) ω * cy (back 0 y.2) ω)) = light x.2 ^ 2 * light y.2 ^ 2 *
        (cy (back x.1 x.2) ω * cy (back 0 x.2) ω * (cy (back y.1 y.2) ω * cy (back 0 y.2) ω)) by ring, mean_smul]
    rcases wx with rfl | rfl
    · rw [mean_edge_zero (back_ne kx x.2).symm (Ne.symm wy.1) (Ne.symm wy.2), mul_zero]
    · rw [mean_congr fun ω => show cy (back x.1 x.2) ω * cy (back 0 x.2) ω * (cy (back y.1 y.2) ω * cy (back 0 y.2) ω) =
          cy (back 0 x.2) ω * cy (back x.1 x.2) ω * (cy (back y.1 y.2) ω * cy (back 0 y.2) ω) by ring,
        mean_edge_zero (back_ne kx x.2) (Ne.symm wy.1) (Ne.symm wy.2), mul_zero]
  · calc _ ≤ ∑ x ∈ K ×ˢ (univ : Finset Ix), light x.2 ^ 4 * (m4 - s2 ^ 2) ^ 2 := sum_le_sum fun x hx => by
          have kx := K_ne (mem_product.1 hx).1
          have d : (#{y ∈ K ×ˢ (univ : Finset Ix) | edge x.1 x.2 = edge y.1 y.2} : ℝ) ≤ 1 := by
            exact_mod_cast (card_filter_le_one fun y hy z hz ey ez => by
              obtain ⟨e1, e2⟩ := edge_inj (mem_product.1 hy).1 (mem_product.1 hz).1 (ey.symm.trans ez)
              exact Prod.ext e1 e2 : #{y ∈ K ×ˢ (univ : Finset Ix) | edge x.1 x.2 = edge y.1 y.2} ≤ 1)
          rw [mean_congr fun ω => show (light x.2 ^ 2 * (cy (back x.1 x.2) ω * cy (back 0 x.2) ω)) ^ 2 =
            light x.2 ^ 4 * (cy (back x.1 x.2) ω ^ 2 * cy (back 0 x.2) ω ^ 2) by ring, mean_smul,
            mean_cy_sq_sq (back_ne kx x.2)]
          have : 0 ≤ light x.2 ^ 4 * (m4 - s2 ^ 2) ^ 2 := by positivity
          nlinarith
      _ = _ := by
          simp only [sum_product, ← sum_mul, sum_const, card_K, nsmul_eq_mul]; push_cast; ring
theorem W_sq (t : Fin 256 × Ix × Ix) (ω : Draw Ix) : W t ω ^ 2 = light t.2.1 ^ 2 * light t.2.2 ^ 2 *
    (co (back t.1 t.2.1) ω ^ 2 * co (back 0 t.2.1) ω ^ 2 * (co (back t.1 t.2.2) ω ^ 2 * co (back 0 t.2.2) ω ^ 2)) := by
  have h1 := side_sq t.1 t.2.1
  have h2 := side_sq t.1 t.2.2
  simp only [W, Z]
  linear_combination (light t.2.1 ^ 2 * light t.2.2 ^ 2 * (co (back t.1 t.2.1) ω ^ 2 * co (back 0 t.2.1) ω ^ 2 *
    (co (back t.1 t.2.2) ω ^ 2 * co (back 0 t.2.2) ω ^ 2)) * side t.1 t.2.2 ^ 2) * h1 +
    (light t.2.1 ^ 2 * light t.2.2 ^ 2 * (co (back t.1 t.2.1) ω ^ 2 * co (back 0 t.2.1) ω ^ 2 *
    (co (back t.1 t.2.2) ω ^ 2 * co (back 0 t.2.2) ω ^ 2))) * h2
theorem Q_term {t : Fin 256 × Ix × Ix} (ht : t ∈ Tq) :
    (#{u ∈ Tq | odd t = odd u} : ℝ) * mean (fun ω => W t ω ^ 2) ≤
      6 * s2 ^ 4 * (light t.2.1 ^ 2 * light t.2.2 ^ 2) +
        if ¬Disjoint (edge t.1 t.2.1) (edge t.1 t.2.2) then 508 * m4 ^ 2 * (light t.2.1 ^ 2 * light t.2.2 ^ 2) else 0 := by
  have deg := fiber_le ht
  rw [filter_congr fun u _ => eq_comm] at deg
  rw [mean_congr (W_sq t), mean_smul]
  have k0 := K_ne (mem_Tq.1 ht).1
  have hh : 0 ≤ light t.2.1 ^ 2 * light t.2.2 ^ 2 := by positivity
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
    have : 0 ≤ light t.2.1 ^ 2 * light t.2.2 ^ 2 * s2 ^ 4 := mul_nonneg hh (by norm_num)
    nlinarith
  · have n4 : #(odd t) ≠ 4 := by omega
    rw [if_neg n4] at deg
    rw [if_pos d]
    have m1 := mean_four_le (back_ne k0 t.2.1) (back_ne k0 t.2.2)
    have d508 : (#{u ∈ Tq | odd t = odd u} : ℝ) ≤ 508 := by exact_mod_cast deg
    have : 0 ≤ 6 * s2 ^ 4 * (light t.2.1 ^ 2 * light t.2.2 ^ 2) := mul_nonneg (by norm_num) hh
    calc _ ≤ 508 * (light t.2.1 ^ 2 * light t.2.2 ^ 2 * m4 ^ 2) :=
          mul_le_mul d508 (mul_le_mul_of_nonneg_left m1 hh) (mul_nonneg hh m0) (by norm_num)
      _ ≤ _ := by nlinarith
theorem near_sum (k : Fin 256) (a : Ix) :
    ∑ b ∈ univ.erase a, (if ¬Disjoint (edge k a) (edge k b) then 508 * m4 ^ 2 * (light a ^ 2 * light b ^ 2) else 0) ≤
      2 * (508 * m4 ^ 2 * light a ^ 4) := by
  rw [← sum_filter]
  have hb : ∀ b ∈ (univ.erase a).filter (fun b => ¬Disjoint (edge k a) (edge k b)),
      508 * m4 ^ 2 * (light a ^ 2 * light b ^ 2) = 508 * m4 ^ 2 * light a ^ 4 := fun b hb => by
    rw [mem_filter, mem_erase] at hb
    rcases near hb.1.1 hb.2 with rfl | rfl <;> simp only [light_back] <;> ring
  rw [sum_congr rfl hb, sum_const, nsmul_eq_mul]
  have c : #((univ.erase a).filter (fun b => ¬Disjoint (edge k a) (edge k b))) ≤ 2 :=
    (card_le_card fun b hb => by
      rw [mem_filter, mem_erase] at hb; rw [mem_filter]; exact ⟨mem_univ b, hb.1.1, hb.2⟩).trans (near_le k a)
  have : (#((univ.erase a).filter (fun b => ¬Disjoint (edge k a) (edge k b))) : ℝ) ≤ 2 := by exact_mod_cast c
  have : 0 ≤ 508 * m4 ^ 2 * light a ^ 4 := by positivity
  nlinarith
theorem mean_Q_sq :
    mean (fun ω => Q ω ^ 2) ≤ 127 * (6 * s2 ^ 4 * (∑ a, light a ^ 2) ^ 2 + 1016 * m4 ^ 2 * ∑ a, light a ^ 4) := by
  refine (mean_sq_sum_le Tq W (fun t u => odd t = odd u) (fun _ _ => Eq.symm)
    fun t ht u hu h => mean_W_W ht hu h).trans ?_
  refine (sum_le_sum fun t ht => Q_term ht).trans ?_
  rw [sum_add_distrib, sum_Tq, sum_Tq]
  have first : ∑ k ∈ K, ∑ a, ∑ b ∈ univ.erase a, 6 * s2 ^ 4 * (light (k, a, b).2.1 ^ 2 * light (k, a, b).2.2 ^ 2) ≤
      127 * (6 * s2 ^ 4 * (∑ a, light a ^ 2) ^ 2) := by
    have e : ∑ a : Ix, ∑ b : Ix, 6 * s2 ^ 4 * (light a ^ 2 * light b ^ 2) = 6 * s2 ^ 4 * (∑ a, light a ^ 2) ^ 2 := by
      rw [sq (∑ a, light a ^ 2), sum_mul_sum, mul_sum]
      exact sum_congr rfl fun a _ => by rw [mul_sum]
    calc _ ≤ ∑ k ∈ K, ∑ a : Ix, ∑ b : Ix, 6 * s2 ^ 4 * (light a ^ 2 * light b ^ 2) :=
          sum_le_sum fun k _ => sum_le_sum fun a _ =>
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => by positivity
      _ = _ := by rw [e, sum_const, card_K, nsmul_eq_mul]; norm_num
  have second : ∑ k ∈ K, ∑ a, ∑ b ∈ univ.erase a, (if ¬Disjoint (edge (k, a, b).1 (k, a, b).2.1) (edge (k, a, b).1 (k, a, b).2.2)
      then 508 * m4 ^ 2 * (light (k, a, b).2.1 ^ 2 * light (k, a, b).2.2 ^ 2) else 0) ≤
      127 * (1016 * m4 ^ 2 * ∑ a, light a ^ 4) := by
    calc _ ≤ ∑ k ∈ K, ∑ a : Ix, 2 * (508 * m4 ^ 2 * light a ^ 4) := sum_le_sum fun k _ => sum_le_sum fun a _ => near_sum k a
      _ = _ := by rw [sum_const, card_K, nsmul_eq_mul, ← mul_sum, ← mul_sum]; norm_num; ring
  linarith

section Linear
variable (g : Ix → ℝ)
omit [Weight] in
def L (ω : Draw Ix) : ℝ := ∑ a, g a * cy a ω
omit [Weight] in
theorem L_flip (c : Ix) (ω : Draw Ix) : L g (Graupel.Proof.Sign.Stock.flip c ω) = L g ω := by simp only [L, cy_flip]
omit [Weight] in
theorem mean_L : mean (L g) = 0 := by
  rw [show L g = fun ω => ∑ a, g a * cy a ω from rfl, mean_sum]
  exact sum_eq_zero fun a _ => by rw [mean_smul, mean_cy, mul_zero]
theorem mean_LC : mean (fun ω => L g ω * C ω) = 0 := by
  have e (ω : Draw Ix) : L g ω * C ω = ∑ a, ∑ x ∈ K ×ˢ (univ : Finset Ix),
      g a * light x.2 ^ 2 * (cy a ω * cy (back x.1 x.2) ω * cy (back 0 x.2) ω) := by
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
omit [Weight] in
theorem mean_L_sq : mean (fun ω => L g ω ^ 2) ≤ (m4 - s2 ^ 2) * ∑ a, g a ^ 2 := by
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
end Linear

omit [Weight] in
/-- Cantelli's inequality. -/
theorem cantelli {X : Draw Ix → ℝ} {V lam : ℝ} (hl : 0 < lam) (h0 : mean X = 0) (h2 : mean (fun ω => X ω ^ 2) ≤ V) :
    (#{ω : Draw Ix | lam ≤ X ω} : ℝ) / Fintype.card (Draw Ix) ≤ V / (V + lam ^ 2) := by
  have V0 : 0 ≤ V := (mean_nonneg fun ω => sq_nonneg (X ω)).trans h2
  set u := V / lam with hu
  have u0 : 0 ≤ u := div_nonneg V0 hl.le
  have t0 : 0 < (lam + u) ^ 2 := pow_pos (add_pos_of_pos_of_nonneg hl u0) 2
  have c := count_le (P := fun ω => lam ≤ X ω) (F := fun ω => (X ω + u) ^ 2) t0 (fun ω => sq_nonneg _)
    fun ω h => by
      have : lam + u ≤ X ω + u := by linarith
      nlinarith
  have mF : mean (fun ω => (X ω + u) ^ 2) ≤ V + u ^ 2 := by
    rw [mean_congr fun ω => show (X ω + u) ^ 2 = X ω ^ 2 + 2 * u * X ω + u ^ 2 by ring, mean_add, mean_add, mean_smul,
      mean_const, h0]
    linarith
  calc _ ≤ mean (fun ω => (X ω + u) ^ 2) / (lam + u) ^ 2 := c
    _ ≤ (V + u ^ 2) / (lam + u) ^ 2 := div_le_div_of_nonneg_right mF t0.le
    _ = V / (V + lam ^ 2) := by
        rw [hu]
        have : V + lam ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos V0 (pow_pos hl 2)).ne'
        have := hl.ne'
        clear c mF h0 h2
        field_simp
        ring

theorem sum_light (f : ℝ → ℝ) : ∑ a : Ix, f (light a) = 1280 * f 1 + 1536 * f Weight.second := by
  rw [Fintype.sum_prod_type]
  simp only [light]
  simp [Fin.sum_univ_succ]
  ring

/-- The tail of the constant term. -/
theorem zero_tail {lam : ℝ} (hl : 0 < lam) : (#{ω : Draw Ix | lam + s2 * (1280 + 1536 * Weight.second) ≤ A 0 ω} : ℝ) / Fintype.card (Draw Ix) ≤
    (m4 - s2 ^ 2) * (1280 + 1536 * Weight.second ^ 2) / ((m4 - s2 ^ 2) * (1280 + 1536 * Weight.second ^ 2) + lam ^ 2) := by
  have c := cantelli hl (mean_L light) (mean_L_sq light)
  rw [sum_light fun h => h ^ 2, one_pow, mul_one] at c
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) card_pos.le) c
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  have e : A 0 ω = L light ω + s2 * ∑ a, light a := by
    rw [A_zero, L, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by rw [cy]; ring
  rw [sum_light fun h => h] at e
  linarith
/-- The tail of the sum of squares, for a bound `V` on its variance. -/
theorem side_tail {lam V : ℝ} (hl : 0 < lam) (hV : (m4 - s2 ^ 2) * ((254 * s2) ^ 2 * (1280 + 1536 * Weight.second ^ 4)) +
      127 * (1280 + 1536 * Weight.second ^ 4) * (m4 - s2 ^ 2) ^ 2 +
      127 * (6 * s2 ^ 4 * (1280 + 1536 * Weight.second ^ 2) ^ 2 + 1016 * m4 ^ 2 * (1280 + 1536 * Weight.second ^ 4)) ≤ V) :
    (#{ω : Draw Ix | lam + 127 * s2 ^ 2 * (1280 + 1536 * Weight.second ^ 2) ≤ S ω} : ℝ) / Fintype.card (Draw Ix) ≤ V / (V + lam ^ 2) := by
  let g (a : Ix) : ℝ := 254 * s2 * light a ^ 2
  have h0 : mean (fun ω => L g ω + C ω + Q ω) = 0 := by rw [mean_add, mean_add, mean_L, mean_C, mean_Q]; ring
  have h2 : mean (fun ω => (L g ω + C ω + Q ω) ^ 2) ≤ V := by
    rw [mean_congr fun ω => show (L g ω + C ω + Q ω) ^ 2 = L g ω ^ 2 + C ω ^ 2 + Q ω ^ 2 + 2 * (L g ω * C ω) +
        2 * (L g ω * Q ω) + 2 * (C ω * Q ω) by ring, mean_add, mean_add, mean_add, mean_add, mean_add, mean_smul, mean_smul, mean_smul,
      mean_LC, mean_FQ (L_flip g), mean_FQ C_flip]
    have a := mean_L_sq g
    have b := mean_C_sq
    have c := mean_Q_sq
    rw [show ∑ a, g a ^ 2 = _ from sum_light fun h => (254 * s2 * h ^ 2) ^ 2] at a
    rw [sum_light fun h => h ^ 4] at b c
    rw [sum_light fun h => h ^ 2] at c
    have e : 1280 * (254 * s2 * 1 ^ 2) ^ 2 + 1536 * (254 * s2 * Weight.second ^ 2) ^ 2 = (254 * s2) ^ 2 * (1280 + 1536 * Weight.second ^ 4) := by ring
    rw [e] at a
    simp only [one_pow, mul_one] at b c
    linarith
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) card_pos.le) (cantelli hl h0 h2)
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  have e : L g ω = 254 * s2 * ∑ a, light a ^ 2 * cy a ω := by rw [L, mul_sum]; exact sum_congr rfl fun a _ => by ring
  have s := S_eq ω
  rw [sum_light fun h => h ^ 2, ← e] at s
  linarith
end Weighted

/-- Serac's weight. -/
local instance unweighted : Weight := ⟨0⟩
theorem second_zero : Weight.second = 0 := rfl
theorem A_eq (ω : Draw Ix) (k : Fin 256) : ((cross (keyOf ω).1 (keyOf ω).1 k : ℤ) : ℝ) = A k ω := by
  have e : cross (keyOf ω).1 (keyOf ω).1 k =
      ∑ j, Graupel.polyMul (Common.part (keyOf ω).1 j) (Graupel.polyConj (Common.part (keyOf ω).1 j)) k := by
    rw [cross, Finset.sum_apply]; rfl
  rw [e, A, Fintype.sum_prod_type]
  refine Eq.trans ?_ (Fin.sum_univ_add (a := 5) (b := 6) _).symm
  rw [sum_eq_zero (s := (univ : Finset (Fin 6))) fun j _ => sum_eq_zero fun i _ => by simp [light, second_zero], add_zero]
  simp only [times_conj, Int.cast_mul, Int.cast_sum, part_one]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [light, Z, side, back, Fin.val_castAdd, j.isLt, if_true]
  split_ifs <;> push_cast <;> ring
theorem sides_eq (ω : Draw Ix) : ((sideSquares (cross (keyOf ω).1 (keyOf ω).1) : ℤ) : ℝ) = S ω := by
  simp only [sideSquares, S, K_def, Int.cast_sum, Int.cast_pow, A_eq]

/-- `Γ₀` passes 9,125 for at most 0.111 of the keys. -/
theorem long : (#{ω : Draw Ix | ¬ cross (keyOf ω).1 (keyOf ω).1 0 ≤ 9125} : ℝ) / Fintype.card (Draw Ix) ≤ 0.111 := by
  have c := zero_tail (lam := 1778 / 3) (by norm_num)
  rw [second_zero] at c
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) card_pos.le) (c.trans (by norm_num))
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  have h : (9126 : ℝ) ≤ A 0 ω := by rw [← A_eq]; exact_mod_cast (by omega : 9126 ≤ cross (keyOf ω).1 (keyOf ω).1 0)
  norm_num; linarith

/-- The sum of squares passes 10,212,485 for at most 0.2883 of the keys. -/
theorem spread : (#{ω : Draw Ix | ¬ sideSquares (cross (keyOf ω).1 (keyOf ω).1) ≤ 10212485} : ℝ) / Fintype.card (Draw Ix) ≤ 0.2883 := by
  have c := side_tail (lam := 2987597) (V := 3614000000000) (by norm_num) (by rw [second_zero]; norm_num)
  rw [second_zero] at c
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) card_pos.le) (c.trans (by norm_num))
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  have h : (10212486 : ℝ) ≤ S ω := by
    rw [← sides_eq]; exact_mod_cast (by omega : 10212486 ≤ sideSquares (cross (keyOf ω).1 (keyOf ω).1))
  norm_num; linarith

end MoulinCores.Witness.Moments
