import Graupel.Proof.BindRoots
import Graupel.Reshare.Statement.Sharing
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset
variable {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

def Frame (F : J → I → ℂ) (lo hi : ℝ) : Prop := ∀ v : I → ℂ,
  lo * ∑ i, ‖v i‖ ^ 2 ≤ ∑ j, ‖∑ i, F j i * v i‖ ^ 2 ∧ ∑ j, ‖∑ i, F j i * v i‖ ^ 2 ≤ hi * ∑ i, ‖v i‖ ^ 2
theorem Frame.prod {F : J → I → ℂ} {G : J' → I' → ℂ} {lo hi lo' hi' : ℝ} (hF : Frame F lo hi) (hG : Frame G lo' hi')
    (h1 : 0 ≤ lo) (h2 : 0 ≤ hi) : Frame (fun (j : J × J') (i : I × I') => F j.1 i.1 * G j.2 i.2) (lo * lo') (hi * hi') := by
  intro v
  have e : ∑ j : J × J', ‖∑ i : I × I', F j.1 i.1 * G j.2 i.2 * v i‖ ^ 2 =
      ∑ j', ∑ j, ‖∑ i, F j i * ∑ i', G j' i' * v (i, i')‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    simp only [Fintype.sum_prod_type, mul_sum, mul_assoc]
  have swap (c : ℝ) : ∑ j', c * ∑ i, ‖∑ i', G j' i' * v (i, i')‖ ^ 2 = c * ∑ i, ∑ j', ‖∑ i', G j' i' * v (i, i')‖ ^ 2 := by
    rw [← mul_sum, sum_comm]
  rw [e, Fintype.sum_prod_type (f := fun i => ‖v i‖ ^ 2), mul_assoc, mul_assoc, mul_sum _ _ lo', mul_sum _ _ hi']
  exact ⟨(mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hG fun i' => v (i, i')).1) h1).trans
      ((swap lo).ge.trans (sum_le_sum fun j' _ => (hF fun i => ∑ i', G j' i' * v (i, i')).1)),
    (sum_le_sum fun j' _ => (hF fun i => ∑ i', G j' i' * v (i, i')).2).trans ((swap hi).le.trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hG fun i' => v (i, i')).2) h2))⟩
theorem Frame.of_comp {F : J → I → ℂ} {lo hi : ℝ} {t : J' → J} (ht : Function.Bijective t) (e : I' ≃ I)
    (h : Frame (fun j i => F (t j) (e i)) lo hi) : Frame F lo hi := fun v => by
  have := h fun i => v (e i)
  simp only [e.sum_comp fun i => ‖v i‖ ^ 2, fun j => e.sum_comp fun i => F j i * v i] at this
  rwa [ht.sum_comp fun j => ‖∑ i, F j i * v i‖ ^ 2] at this
theorem parseval {N : ℕ} (hN : N ≠ 0) (a : I → ℂ) (ha : ∀ i, a i ^ N = 1) (hi : Function.Injective a) (v : I → ℂ) :
    ∑ j ∈ range N, ‖∑ i, a i ^ j * v i‖ ^ 2 = N * ∑ i, ‖v i‖ ^ 2 := by
  have orth : ∀ i i', ∑ j ∈ range N, (a i * (starRingEnd ℂ) (a i')) ^ j = if i = i' then (N : ℂ) else 0 := fun i i' => by
    have h1 : a i' * (starRingEnd ℂ) (a i') = 1 := by
      rw [Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one (ha i') hN]; simp
    split_ifs with h
    · simp [h, h1]
    · rw [geom_sum_eq fun h2 => h (hi ?_), mul_pow, ← map_pow, ha, ha, map_one, mul_one, sub_self, zero_div]
      calc a i = a i * (a i' * (starRingEnd ℂ) (a i')) := by rw [h1, mul_one]
        _ = a i' := by linear_combination a i' * h2
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sum, map_mul, map_pow, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have : ∀ i', ∑ j ∈ range N, a i ^ j * v i * ((starRingEnd ℂ) (a i') ^ j * (starRingEnd ℂ) (v i')) =
      (if i = i' then (N : ℂ) else 0) * (v i * (starRingEnd ℂ) (v i')) := fun i' => by
    rw [← orth, sum_mul]
    exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
  simp only [this, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem frame_X {x : ℂ} (hx : IsPrimitiveRoot x 512) :
    Frame (fun (j i : Fin 256) => (x ^ (2 * j.val + 1)) ^ i.val) 256 256 := fun v => by
  have := parseval (N := 256) (by norm_num) (fun i : Fin 256 => x ^ (2 * i.val))
    (fun i => by rw [← pow_mul, hx.pow_eq_one_iff_dvd]; exact ⟨i.val, by ring⟩)
    (fun i i' h => Fin.ext (by have := hx.pow_inj (by omega) (by omega) h; omega)) fun i => x ^ i.val * v i
  simp only [norm_mul, norm_pow, hx.norm'_eq_one (by norm_num), one_pow, one_mul] at this
  rw [sum_range] at this
  have e : ∑ j : Fin 256, ‖∑ i : Fin 256, (x ^ (2 * j.val + 1)) ^ i.val * v i‖ ^ 2 = 256 * ∑ i, ‖v i‖ ^ 2 := by
    refine Eq.trans (sum_congr rfl fun j _ => ?_) this
    congr 2; exact sum_congr rfl fun i _ => by ring
  exact ⟨e.ge, e.le⟩
theorem frame_zeta {z : ℂ} {n g : ℕ} (hz : IsPrimitiveRoot z (n + 1))
    (hg : Function.Injective fun k : Fin n => g ^ k.val % (n + 1)) :
    Frame (fun (j k : Fin n) => (z ^ (j.val + 1)) ^ g ^ k.val) 1 (n + 1) := fun v => by
  have := parseval (N := n + 1) (by omega) (fun k : Fin n => z ^ g ^ k.val)
    (fun k => by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow])
    (fun k k' h => hg (hz.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (by rw [← pow_mod_of_pow_eq_one hz.pow_eq_one, ← pow_mod_of_pow_eq_one hz.pow_eq_one]; exact h))) v
  rw [sum_range_succ', sum_range] at this
  simp only [pow_zero, one_mul, ← pow_mul, mul_comm (g ^ _)] at this
  have h1 : ‖∑ k, v k‖ ^ 2 ≤ n * ∑ k, ‖v k‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
    rw [card_univ, Fintype.card_fin]
  have h2 := sq_nonneg ‖∑ k, v k‖
  simp only [← pow_mul]
  push_cast at this
  constructor <;> linarith

theorem exists_embedding (t : (Fin 6 × Fin 10) × Fin 256) : ∃ σ : RingOk →+* ℂ, σ RingOk.X = unitRoot 512 ^ (2 * t.2.val + 1) ∧
    σ RingOk.zeta7 = unitRoot 7 ^ (t.1.1.val + 1) ∧ σ RingOk.zeta11 = unitRoot 11 ^ (t.1.2.val + 1) :=
  exists_hom ((unitRoot_prim (by norm_num)).pow_of_coprime _ (Nat.Coprime.pow_right 9 (by simp) : Nat.Coprime _ (2 ^ 9)))
    ((unitRoot_prim (by norm_num)).pow_of_coprime _ ((by decide : ∀ a : Fin 6, (a.val + 1).Coprime 7) _))
    ((unitRoot_prim (by norm_num)).pow_of_coprime _ ((by decide : ∀ a : Fin 10, (a.val + 1).Coprime 11) _))
theorem card_embeddings : Fintype.card (RingOk →+* ℂ) = 15360 := card_hom RingOk.gen_prim
theorem frame_basis : Frame (fun (σ : RingOk →+* ℂ) (k : Fin 15360) => σ (RingOk.basis k)) 256 (256 * 77) := by
  choose T h1 h2 h3 using exists_embedding
  have hT : Function.Bijective T := (Fintype.bijective_iff_injective_and_card _).2 ⟨fun t t' h => by
    have a := (unitRoot_prim (by norm_num)).pow_inj (by omega) (by omega) ((h1 t).symm.trans (h ▸ h1 t'))
    have b := (unitRoot_prim (by norm_num)).pow_inj (by omega) (by omega) ((h2 t).symm.trans (h ▸ h2 t'))
    have c := (unitRoot_prim (by norm_num)).pow_inj (by omega) (by omega) ((h3 t).symm.trans (h ▸ h3 t'))
    exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) (Fin.ext (by omega)), by
      rw [card_embeddings, Fintype.card_congr RingOk.place, Fintype.card_fin]⟩
  refine Frame.of_comp hT RingOk.place ?_
  have := ((frame_zeta (g := 3) (n := 6) (unitRoot_prim (by norm_num)) (by decide)).prod
    (frame_zeta (g := 2) (n := 10) (unitRoot_prim (by norm_num)) (by decide)) (by norm_num) (by norm_num)).prod
    (frame_X (unitRoot_prim (by norm_num))) (by norm_num) (by norm_num)
  convert this using 1
  · funext t ⟨⟨a, b⟩, i⟩
    simp only [RingOk.basis_place, map_mul, map_pow, h1, h2, h3]; ring
  · norm_num
  · norm_num
theorem hom_elt (σ : RingOk →+* ℂ) (v : Coefficients) : σ (RingOk.element v) = ∑ k, σ (RingOk.basis k) * v k := by
  rw [RingOk.element, map_sum]; exact sum_congr rfl fun k _ => by rw [map_zsmul, zsmul_eq_mul, mul_comm]
theorem norm_sq (v : Coefficients) : norm v ^ 2 = ∑ k, (v k : ℝ) ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
theorem frame_elt (v : Coefficients) : 256 * norm v ^ 2 ≤ ∑ σ : RingOk →+* ℂ, ‖σ (RingOk.element v)‖ ^ 2 ∧
    ∑ σ : RingOk →+* ℂ, ‖σ (RingOk.element v)‖ ^ 2 ≤ 256 * 77 * norm v ^ 2 := by
  have := frame_basis fun k => v k
  simpa only [hom_elt, norm_sq, Complex.norm_intCast, sq_abs] using this

end Graupel.Proof.Bind
