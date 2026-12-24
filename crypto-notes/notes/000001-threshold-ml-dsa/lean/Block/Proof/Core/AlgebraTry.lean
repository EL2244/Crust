import Block.Proof.Core.AlgebraKeying
import Common.Tools.RingConj
/-! # The messages of an attempt on the true values -/
noncomputable section
namespace Block
open Common Moulin MoulinUnaided Finset Classical Function
open Negacyclic (mul conj)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

/-- `∑ x_j s_j*` modulo `P`. -/
def crossSum {n : ℕ} (x s : Vec n Fp) (k : Fin 256) : Fp := ∑ j, mul (Negacyclic.elt x j) (conj (Negacyclic.elt s j)) k
theorem crossSum_add {n : ℕ} (x s t : Vec n Fp) (k : Fin 256) : crossSum x (s + t) k = crossSum x s k + crossSum x t k := by
  rw [crossSum, crossSum, crossSum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show Negacyclic.elt (s + t) j = Negacyclic.elt s j + Negacyclic.elt t j from rfl, Negacyclic.conj_add, Negacyclic.mul_add']
  rfl
theorem cast_crossSum {n : ℕ} (x s : Vec n ℤ) (k : Fin 256) :
    ((∑ j, (elt x j).mul (elt s j).conj k : ℤ) : Fp) = crossSum (fun i => x i) (fun i => s i) k := by
  rw [Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Poly.mul, Poly.conj, mul, conj, elt, Negacyclic.elt, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → Fp),
    Int.cast_neg]
theorem cast_paired (a b : ℤ) (x s : Pair) (k : Fin 256) :
    (paired a b x s k : Fp) = a * crossSum (modP x).1 (modP s).1 k + b * crossSum (modP x).2 (modP s).2 k := by
  rw [paired, Int.cast_add, Int.cast_mul, Int.cast_mul, cast_crossSum, cast_crossSum]; rfl
theorem sides_eq (f : Poly) : sides f = ∑ i : Fin 127, f (i.succ.castLE (by decide)) := by
  refine (sum_bij (fun (i : Fin 127) _ => i.succ.castLE (by decide)) (fun i _ => ?_) (fun i _ j _ e => ?_) (fun k hk => ?_)
    fun _ _ => rfl).symm
  · exact mem_filter.2 ⟨mem_univ _, Nat.succ_pos _, i.2⟩
  · exact Fin.succ_injective _ (Fin.castLE_injective _ e)
  · have := (mem_filter.1 hk).2
    exact ⟨⟨k.val - 1, by omega⟩, mem_univ _, Fin.ext (by show k.val - 1 + 1 = _; omega)⟩
theorem sum_halves (f : Poly) :
    ∑ j : Fin 128, (if j.val = 0 then 1 else 2) * f ⟨j.val, by omega⟩ = f 0 + 2 * sides f := by
  rw [Fin.sum_univ_succ, sides_eq, mul_sum]
  exact congrArg₂ (· + ·) (one_mul _) rfl
theorem gram_eq {ρ : Moulin.Row} (h : ρ.g₂ = 4 * ρ.g₁) (s : Pair) (k : Fin 256) : gram ρ s k = ρ.g₁ ^ 2 * paired 1 16 s s k := by
  simp only [gram, paired, h]; push_cast; ring
theorem row_scales : row.g₂ = 4 * row.g₁ := by
  show kit.size.row.g₂ = 4 * kit.size.row.g₁
  cases kit.size <;> rfl

/-- **The value `v`.** If the masks and the loaded sums add to the key vector, the linear form on the test row gives the value
that the ideal signer shows. -/
theorem Try.sum_test (y : Try) {ρ : Moulin.Row} (h : ρ.g₂ = 4 * ρ.g₁) (c : Poly) {m d : KeyVec} {s : Pair} (hs : m + d = keyVec s) :
    vConst ρ c d + ∑ j, vCoef ρ c d j * y.test ρ m j = (linearForm c (cross ρ y.x s) (gram ρ s) : ℤ) + y.E + y.r := by
  have e1 : (modP s).1 = m.s1 + d.s1 := by rw [← s1_keyVec, ← hs, KeyVec.s1_add]
  have e2 : (modP s).2 = m.s2 + d.s2 := by rw [← s2_keyVec, ← hs, KeyVec.s2_add]
  have e3 (j : Fin 128) : m.gamma j + d.gamma j = (gammaOf s j : ℤ) := by
    rw [← congrFun (gamma_keyVec s) j, ← hs, KeyVec.gamma_add]; rfl
  have u : ((∑ i, c i * cross ρ y.x s i : ℤ) : Fp) = ρ.g₁ * ∑ k, (modP y.x).1 k * scale c d.s1 k +
      ρ.g₂ * ∑ k, (modP y.x).2 k * scale c d.s2 k + ∑ k, (c k : Fp) * (cross ρ y.x m.pair k : ℤ) := by
    rw [Negacyclic.dot_scale, Negacyclic.dot_scale, Int.cast_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul, cross, cross, cast_paired, cast_paired, KeyVec.modP_pair, e1, e2, crossSum_add, crossSum_add]
    simp only [crossSum]; push_cast; ring
  have g : ((c.mul c.conj 0 * gram ρ s 0 + 2 * sides fun i => c.mul c.conj i * gram ρ s i : ℤ) : Fp) =
      ∑ j : Fin 128, ρ.g₁ ^ 2 * (if j.val = 0 then 1 else 2) * (c.mul c.conj ⟨j.val, by omega⟩ : ℤ) * (m.gamma j + d.gamma j) := by
    rw [← sum_halves fun i => c.mul c.conj i * gram ρ s i, Int.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [e3, gram_eq h, gammaOf]; push_cast; ring
  rw [linearForm, add_assoc (∑ i, _), Int.cast_mul, Int.cast_add, u, g]
  simp only [vConst, Fintype.sum_sum_type, vCoef, Try.test, Sum.elim_inl, Sum.elim_inr, univ_unique, sum_singleton, mul_add,
    sum_add_distrib, mul_sum, one_mul]
  have a1 (f g : Fin (5 * 256) → Fp) (z : Fp) : ∑ k, -12 * z * f k * g k = ∑ k, ((-12 : ℤ) : Fp) * (z * (g k * f k)) :=
    sum_congr rfl fun k _ => by push_cast; ring
  have a2 (f g : Fin (6 * 256) → Fp) (z : Fp) : ∑ k, -12 * z * f k * g k = ∑ k, ((-12 : ℤ) : Fp) * (z * (g k * f k)) :=
    sum_congr rfl fun k _ => by push_cast; ring
  have a3 (f g : Fin 256 → Fp) : ∑ k, -12 * f k * g k = ∑ k, ((-12 : ℤ) : Fp) * (f k * g k) :=
    sum_congr rfl fun k _ => by push_cast; ring
  have a4 (f g w : Fin 128 → Fp) (z : Fp) : ∑ k, -12 * z * w k * f k * g k = ∑ k, ((-12 : ℤ) : Fp) * (z * w k * f k * g k) :=
    sum_congr rfl fun k _ => by push_cast; ring
  rw [a1, a2, a3, a4, a4]
  ring

/-- The errors of the claims of round 3 on an attempt's true values. -/
def Try.errors (y : Try) (ρ : Moulin.Row) (m d : KeyVec) (c : Poly) (mw' : Fin 768 → Fp) (v : Fp) (r : AttemptRow) : F :=
  (attemptClaims ρ d c mw' v r).error (y.carried ρ m r)
theorem Batch.masked_total (x : Batch) (ρ : Moulin.Row) (a : Slot) (d : KeyVec) (c : Poly) (mw' : Fin 768 → Fp) (v : Fp) :
    ((x.total ρ).2.2 a).1.masked (attemptClaims ρ d c mw' v) =
      ∑ r, (x.tries a).Δ.1 r * (x.tries a).errors ρ x.M.1 d c mw' v r - (x.tries a).Δ.2.1 :=
  Cover.masked_total _ _ _
theorem Batch.cover_total (x : Batch) (ρ : Moulin.Row) (a : Slot) (σ : F) :
    ((x.total ρ).2.2 a).1.cover σ = cover ((x.tries a).Δ.2.1 + σ) (x.tries a).Δ.2.2 :=
  Cover.cover_total _ _ _
/-- All errors vanish just when `W` and `v` are true and the attempt is accepted. -/
theorem Try.errors_eq_zero (y : Try) (ρ : Moulin.Row) (m d : KeyVec) (c : Poly) (mw' : Fin 768 → Fp) (v : Fp) :
    y.errors ρ m d c mw' v = 0 ↔ mw' = y.mw ∧ v = vConst ρ c d + ∑ j, vCoef ρ c d j * y.test ρ m j ∧ Accepts ρ v y.r := by
  have d1 (g : Fin 256) : y.errors ρ m d c mw' v (.digit g) = group y.mw g - group mw' g := by
    rw [group_eq_sum y.mw g (by omega)]
    exact congrArg (· - group mw' g) (sum_congr rfl fun a _ => (mul_el _ _).symm)
  have d2 : y.errors ρ m d c mw' v .test = 0 ↔ _ := Cover.openedValue TestMask (vCoef ρ c d) (y.test ρ m) (vConst ρ c d) v
  have d3 : y.errors ρ m d c mw' v .cell = 0 ↔ _ := Cover.acceptBit ρ v y.r
  rw [← d2, ← d3, eq_comm (a := mw'), ← group_eq_iff (n := 256) (by norm_num)]
  simp only [← d1]
  exact ⟨fun h => ⟨fun _ => congrFun h _, congrFun h _, congrFun h _⟩,
    fun h => funext fun | .digit g => h.1 g | .test => h.2.1 | .cell => h.2.2⟩
end Block
