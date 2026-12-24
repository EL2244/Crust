import Graupel.Proof.NoiseSplitDot
import Graupel.Proof.NoiseSplitNear
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Finset Graupel.Proof.Rows Graupel.Proof.Noise.Name Graupel.Proof.Rows.Name
open Graupel (RQ)
open Graupel.RingOk (X zeta7 zeta11)

theorem up_elt (y : Coefficients) : RingSk.element (fun _ => -y) = RingSk.ofOk (RingOk.element y) := by
  rw [← one_mul (RingSk.ofOk _), ← five_neg_one, ← elt_outer]; simp
theorem mk_eq_of_up {a b : RingOk} {k : RingSk} (h : RingSk.ofOk a = RingSk.ofOk b + Q * k) : mk a = mk b := by
  obtain ⟨v, hv⟩ := RingOk.element_bijective.2 (a - b)
  have d := (dvd_elt Q fun _ => -v).1 ⟨k, by rw [up_elt, hv, map_sub, h]; ring⟩ 0
  choose u hu using fun i => dvd_neg.1 (d i)
  refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨RingOk.element u, ?_⟩)
  rw [← hv, show v = (Q : ℤ) • u from funext hu, RingOk.element_smul, Int.cast_natCast]
theorem exists_extension (σ : RingOk →+* ℂ) : ∃ τ : Emb, τ RingSk.zeta5 = unitRoot 5 ∧ ∀ y, τ (RingSk.ofOk y) = σ y := by
  have g : IsPrimitiveRoot (σ RingOk.gen) 39424 := by
    rw [← Bind.homEquiv_apply]; exact (mem_primitiveRoots (by norm_num)).1 (Bind.homEquiv σ).2
  have p {e a b m : ℕ} (h : 39424 = a * m) (he : e = a * b) (co : b.Coprime m) : IsPrimitiveRoot (σ (RingOk.gen ^ e)) m := by
    rw [map_pow, he, pow_mul]; exact (g.pow (by norm_num) h).pow_of_coprime b co
  obtain ⟨τ, a, b, c, d⟩ := exists_hom (unitRoot_prim (m := 5) (by norm_num))
    (RingOk.gen_pow.1 ▸ p (a := 77) (b := 133) (by norm_num) (by norm_num) (by norm_num))
    (RingOk.gen_pow.2.1 ▸ p (a := 5632) (b := 2) (by norm_num) (by norm_num) (by norm_num))
    (RingOk.gen_pow.2.2 ▸ p (a := 3584) (b := 5) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨τ, a, hom_ext2 (φ := τ.comp RingSk.ofOk) b c d⟩
variable (hA : Autos)
include hA
theorem tr5_mul (x : RingSk) (y : RingOk) : tr5 (x * RingSk.ofOk y) = tr5 x * RingSk.ofOk y := by
  simp only [tr5, maps_apply, map_mul, auto_up hA, sum_mul]
theorem tr5_range (x : RingSk) : ∃ y, RingSk.ofOk y = tr5 x := by
  obtain ⟨v, rfl⟩ := elt_surjective x
  have one (a : Fin 4) : tr5 (RingSk.zeta5 ^ 2 ^ a.val) = -1 := by
    simp only [tr5, maps_apply, auto_five hA, Fin.sum_univ_four, pow_mod_of_pow_eq_one zeta5_prim.pow_eq_one (_ * _)]
    fin_cases a <;> simp <;> linear_combination phi5
  exact ⟨-∑ a, RingOk.element (v a), by simp only [elt_parts, map_sum, map_neg, tr5_mul hA, one, neg_one_mul, sum_neg_distrib]⟩
theorem up_folded (m x : RingSk) : ∃ y, RingSk.ofOk y = tr5 (m * x) ∧ folded m x = mk y :=
  ⟨_, (Function.invFun_eq (tr5_range hA (m * x))), by rw [folded, tr5, maps_apply]⟩
theorem fold_norm {m N : RingSk} {e : RingOk} {μ : ℝ} (μ0 : 0 ≤ μ) (hm : ∀ τ : Emb, ∑ a : Fin 4, ‖τ (auto (1, a, 0, 0) m)‖ ^ 2 ≤ μ ^ 2)
    (he : RingSk.ofOk e = tr5 (m * N)) : ‖values2 e‖ ≤ μ * wide N := by
  choose τ t5 tu using exists_extension
  let F (p : (RingOk →+* ℂ) × Fin 4) : Emb := after (τ p.1) (auto (1, p.2, 0, 0))
  have inj : Function.Injective F := fun p q e => by
    have a : p.1 = q.1 := RingHom.ext fun y => by simpa [F, after, auto_up hA, tu] using RingHom.congr_fun e (RingSk.ofOk y)
    have b := RingHom.congr_fun e (RingSk.zeta5 ^ 1)
    simp only [F, after, RingHom.comp_apply, RingHom.coe_coe, auto_five hA, map_pow (τ _), t5, mul_one] at b
    have z := unitRoot_prim (m := 5) (by norm_num)
    rw [pow_mod_of_pow_eq_one z.pow_eq_one, pow_mod_of_pow_eq_one z.pow_eq_one (2 ^ q.2.val)] at b
    exact Prod.ext a ((by decide : ∀ i j : Fin 4, 2 ^ i.val % 5 = 2 ^ j.val % 5 → i = j) _ _
      (z.pow_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) b))
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg μ0 (wide_nonneg N)) ?_
  have each (σ : RingOk →+* ℂ) : ‖σ e‖ ^ 2 ≤ μ ^ 2 * ∑ a : Fin 4, ‖F (σ, a) N‖ ^ 2 := by
    rw [← tu, he, tr5, maps_apply, map_sum]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
    simp only [map_mul, norm_mul]
    exact (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul_of_nonneg_right (hm _) (by positivity))
  rw [values2_sq, mul_pow, wide_sq]
  refine (sum_le_sum fun σ _ => each σ).trans ?_
  rw [← mul_sum, ← Fintype.sum_prod_type' (f := fun σ a => ‖F (σ, a) N‖ ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg μ)
  exact (sum_map univ ⟨F, inj⟩ fun τ => ‖τ N‖ ^ 2).ge.trans (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
theorem Near.fold {h c v B} (H : Near h true c v B) {m : RingSk} {μ : ℝ} (μ0 : 0 ≤ μ)
    (hm : ∀ τ : Emb, ∑ a : Fin 4, ‖τ (auto (1, a, 0, 0) m)‖ ^ 2 ≤ μ ^ 2) {y : RingOk} {k : RingSk} (hy : tr5 (m * v) = RingSk.ofOk y + Q * k) :
    Beside h (folded m c.1, folded m c.2) (mk y) (μ * B) := by
  obtain ⟨N, k', a, b⟩ := H
  obtain ⟨u, hu, eu⟩ := up_folded hA m c.1
  obtain ⟨u', hu', eu'⟩ := up_folded hA m c.2
  obtain ⟨e, he⟩ := tr5_range hA (m * N)
  refine ⟨e, ?_, (fold_norm hA μ0 hm he).trans (mul_le_mul_of_nonneg_left a μ0)⟩
  rw [eu, eu', ← map_mul, ← map_add, ← map_add]
  refine mk_eq_of_up (k := k + tr5 (m * k')) ?_
  have all : tr5 (m * c.1 + m * c.2 * RingSk.ofOk h.S2) = tr5 (m * v + m * N + Q • (m * k')) := by
    rw [phase_apply, show key h true = RingSk.ofOk h.S2 from rfl] at b
    exact congrArg _ (by rw [nsmul_eq_mul]; linear_combination m * b)
  rw [map_add, tr5_mul hA, map_add, map_add, map_nsmul, nsmul_eq_mul] at all
  rw [map_add, map_mul, map_add, hu, hu', he]
  linear_combination all + hy

omit hA in
theorem size_one (τ : Emb) : ∑ a : Fin 4, ‖τ (auto (1, a, 0, 0) 1)‖ ^ 2 ≤ 2 ^ 2 := by norm_num
omit hA in
theorem norm_pack {w : ℂ} (h : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0) :
    (‖1 - w ^ 2 - 2 * w ^ 3 + 2 * w ^ 4‖ : ℂ) ^ 2 = 10 - 5 * (w ^ 2 + w ^ 3) := by
  have five : w ^ 5 = 1 := by linear_combination (w - 1) * h
  have bar : (starRingEnd ℂ) w = w ^ 4 := by
    have := Complex.mul_conj' w
    rw [Complex.norm_eq_one_of_pow_eq_one five (by norm_num)] at this
    push_cast at this
    linear_combination w ^ 4 * this - (starRingEnd ℂ) w * five
  rw [← Complex.mul_conj']
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, bar, ← pow_mul, pow_mod_of_pow_eq_one five (4 * _)]
  linear_combination (-2 * w ^ 2 - 2 * w + 9) * five
theorem size_pack {z : RingSk} {e : ℕ} (hz : z = RingSk.zeta5 ^ e) (he : e = 1 ∨ e = 4) (τ : Emb) :
    ∑ a : Fin 4, ‖τ (auto (1, a, 0, 0) (1 - z ^ 2 - 2 * z ^ 3 + 2 * z ^ 4))‖ ^ 2 ≤ √50 ^ 2 := by
  have phi := congrArg τ phi5
  simp only [map_add, map_pow, map_one, map_zero] at phi
  have five : τ RingSk.zeta5 ^ 5 = 1 := by rw [← map_pow, zeta5_prim.pow_eq_one, map_one]
  have each (a : Fin 4) : (‖τ (auto (1, a, 0, 0) (1 - z ^ 2 - 2 * z ^ 3 + 2 * z ^ 4))‖ : ℂ) ^ 2 =
      10 - 5 * (τ RingSk.zeta5 ^ (2 ^ a.val * e * 2 % 5) + τ RingSk.zeta5 ^ (2 ^ a.val * e * 3 % 5)) := by
    simp only [map_add, map_sub, map_mul, map_pow _ z, map_pow τ, map_one, map_ofNat]
    rw [hz, auto_five hA, map_pow, norm_pack, ← pow_mul, ← pow_mul, ← pow_mod_of_pow_eq_one five, ← pow_mod_of_pow_eq_one five]
    simp only [← pow_mul, pow_mod_of_pow_eq_one five (_ * _)]
    rcases he with rfl | rfl <;> fin_cases a <;> simp <;> linear_combination phi
  refine le_of_eq (Complex.ofReal_injective ?_)
  rw [Real.sq_sqrt (by norm_num)]
  push_cast
  simp only [each, Fin.sum_univ_four]
  rcases he with rfl | rfl <;> simp <;> linear_combination (-10) * phi
end Graupel.Proof.Noise.Walk
