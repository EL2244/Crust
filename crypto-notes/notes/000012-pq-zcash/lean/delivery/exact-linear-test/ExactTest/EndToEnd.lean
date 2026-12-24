import ExactTest.MarkovRadius

/-! Short values over Z, the relation modulo q: the two deterministic steps end to end. -/
open Finset Matrix Polynomial
open scoped Classical
namespace ExactLinearTest

section Rd
variable (B : Type*) [CommRing B]

/-- Z[X]/(X^n + 1) → B[X]/(X^n + 1). -/
noncomputable def rd (n : ℕ) : Rk ℤ n →+* Rk B n :=
  AdjoinRoot.lift (Int.castRingHom _) (Zr B n) (by
    simp only [eval₂_add, eval₂_X_pow, eval₂_one]; rw [Zr_pow]; simp)

theorem rd_Z (n : ℕ) : rd B n (Zr ℤ n) = Zr B n := AdjoinRoot.lift_root _

theorem rd_vec {n j : ℕ} (v : Fin j → ℤ) : rd B n (vec n v) = vec n fun i => (v i : B) := by
  simp [vec, asm, map_sum, rd_Z]

theorem rd_hR {m : ℕ} (s k : ℕ) (h : Pair ℤ m) : rd B _ (hR s k h) = hR s k (red B h) := by
  simp [hR, vec, asm, map_sum, rd_Z, emb_Z, Pair.map]

/-- [.] commutes with reduction of coefficients (B = Z_q) and with inclusion (B = ℝ). -/
theorem coef_br_rd [Nontrivial B] (s : ℕ) {k : ℕ} (hk : 0 < k) (x : Rk ℤ (k * (s + 1))) (i : Fin k) :
    coef hk (br s hk (rd B _ x)) i = (coef hk (br s hk x) i : ℤ) := by
  have hn : 0 < k * (s + 1) := Nat.mul_pos hk s.succ_pos
  show coef hk (parts s hk (rd B _ x) 0) i = ((coef hk (parts s hk x 0) i : ℤ) : B)
  obtain ⟨v, rfl⟩ := (vec_bij hn).2 x
  rw [coef_parts s hk hn, coef_parts s hk hn, rd_vec, coef_vec, coef_vec]
end Rd

variable {p q k m : ℕ} [Fact (1 < q)] {ι : Type*} [Fintype ι] (s : ℕ) (hk : 0 < k)

/-- The norm of [x]. -/
noncomputable def brN (x : Rk ℤ (k * (s + 1))) : ℝ :=
  nrm fun i => ((coef hk (br s hk x) i : ℤ) : ℝ)
/-- The norm of a vector over R. -/
noncomputable def vN (y : ι → Rk ℤ (k * (s + 1))) : ℝ :=
  √(∑ c, sq2 fun i => ((coef (Nat.mul_pos hk s.succ_pos) (y c) i : ℤ) : ℝ))
/-- op(g) ≤ ρ, read on integer vectors. -/
def OpLe (g : ι → Rk ℤ (k * (s + 1))) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ y, brN s hk (y ⬝ᵥ g) ≤ ρ * vN s hk y
/-- op'(g) ≤ ρ, read on integer h. -/
def OpLe' (m : ℕ) (g : Rk ℤ (k * (s + 1))) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ h : Pair ℤ m, brN s hk (hR s k h * g) ≤ ρ * √(sq2 (red ℝ h).1 + sq2 (red ℝ h).2)

theorem brN_sub (x y : Rk ℤ (k * (s + 1))) : brN s hk (x - y) ≤ brN s hk x + brN s hk y := by
  refine le_trans (le_of_eq ?_) (nrm_sub _ _)
  unfold brN; congr 1; funext i; simp

theorem brN_add (x y : Rk ℤ (k * (s + 1))) : brN s hk (x + y) ≤ brN s hk x + brN s hk y := by
  have := brN_sub s hk x (-y)
  rwa [sub_neg_eq_add, show brN s hk (-y) = brN s hk y by simp [brN, nrm]] at this

theorem norm_H (hp : 0 < p) (hkm : k = m + m) {h : Pair ℤ m} (hH : InH p h) :
    √(sq2 (red ℝ h).1 + sq2 (red ℝ h).2) ≤ √k * (p - 1) / 2 := by
  have hp' : (0 : ℝ) ≤ p - 1 := sub_nonneg.mpr (by exact_mod_cast hp)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by positivity), hkm]
  push_cast
  linarith [sq2_le _ hH.1, sq2_le _ hH.2, show sq2 (red ℝ h).1 = sq2 (Int.castRingHom ℝ ∘ h.1) from rfl,
    show sq2 (red ℝ h).2 = sq2 (Int.castRingHom ℝ ∘ h.2) from rfl]

variable (Am : Matrix ι ι (Rk (ZMod q) (k * (s + 1)))) (a0 a1 w U : ι → Rk (ZMod q) (k * (s + 1)))
  (w' y : Rk (ZMod q) (k * (s + 1))) (sk e r fu fb : ι → Rk ℤ (k * (s + 1)))
  (e0 e1 : Rk ℤ (k * (s + 1))) (h' : Pair ℤ m) (Lv : Rk (ZMod q) k)

/-- **x = x0 + ξ with ξ an integer vector**, for every witness. -/
theorem star_int (hw : w = Am *ᵥ (rd _ _ ∘ sk) + rd _ _ ∘ e) (hw' : w' = a1 ⬝ᵥ (rd _ _ ∘ sk) + rd _ _ e1)
    (hy : y = a0 ⬝ᵥ (rd _ _ ∘ sk) + rd _ _ e0)
    (hU : U = a0 + hR s k (red (ZMod q) h') • a1 + (rd _ _ ∘ r) ᵥ* Am + rd _ _ ∘ fu) :
    coef hk (Lv - br s hk (U ⬝ᵥ (rd _ _ ∘ sk))) = fun i =>
      xZero (coef hk (Lv - br s hk ((rd _ _ ∘ r) ⬝ᵥ w))) h' (om s hk (w', y)) i
        + ((coef hk (br s hk (e0 + hR s k h' * e1 + r ⬝ᵥ e - fu ⬝ᵥ sk)) i : ℤ) : ZMod q) := by
  funext i
  rw [star (br s hk) Am _ _ w a0 a1 _ _ U _ _ w' _ (br s hk y) Lv hw hw' (by rw [hy]) hU, map_add,
    coef_x0, ← coef_br_rd (ZMod q)]
  simp only [map_add, map_sub, map_mul, rd_hR, RingHom.map_dotProduct, Pi.add_apply]

/-- With all values the wallet's own and off the tails, |ξ| ≤ R~. -/
theorem xi_le (hp : 0 < p) (hkm : k = m + m) (hH : InH p h') {ρ0 ρ1 ρe ρs Br Bu : ℝ}
    (o0 : brN s hk e0 ≤ ρ0) (o1 : OpLe' s hk m e1 ρ1) (oe : OpLe s hk e ρe) (os : OpLe s hk sk ρs)
    (hr : vN s hk r ≤ Br) (hu : vN s hk fu ≤ Bu) :
    brN s hk (e0 + hR s k h' * e1 + r ⬝ᵥ e - fu ⬝ᵥ sk)
      ≤ ρ0 + ρ1 * (√k * (p - 1) / 2) + ρe * Br + ρs * Bu := by
  linarith [brN_sub s hk (e0 + hR s k h' * e1 + r ⬝ᵥ e) (fu ⬝ᵥ sk),
    brN_add s hk (e0 + hR s k h' * e1) (r ⬝ᵥ e), brN_add s hk e0 (hR s k h' * e1), o1.2 h', oe.2 r,
    os.2 fu, mul_le_mul_of_nonneg_left (norm_H hp hkm hH) o1.1, mul_le_mul_of_nonneg_left hr oe.1,
    mul_le_mul_of_nonneg_left hu os.1]

/-- **A witness that names the issued pair passes every admitted set, whatever the coins.** -/
theorem aimed_complete [Fact p.Prime] (hkm : k = m + m) (fv : Fin k → ℤ) (ω : Om q k)
    (hw : w = Am *ᵥ (rd _ _ ∘ sk) + rd _ _ ∘ e) (hw' : w' = a1 ⬝ᵥ (rd _ _ ∘ sk) + rd _ _ e1)
    (hy : y = a0 ⬝ᵥ (rd _ _ ∘ sk) + rd _ _ e0) (hω : ω = om s hk (w', y)) (ok : Ok p m ω)
    (hH : InH p h') (he : red (ZMod p) h' = hOf m (gam p ω) (zed p ω))
    (hU : U = a0 + hR s k (red (ZMod q) h') • a1 + (rd _ _ ∘ r) ᵥ* Am + rd _ _ ∘ fu)
    (hV : Lv = br s hk ((rd _ _ ∘ r) ⬝ᵥ (w + rd _ _ ∘ fb)) + iv q k (Mv (bet p ω) h') + iv q k fv)
    {ρ0 ρ1 ρe ρs ρb Br Bu Bv R1 side : ℝ} (o0 : brN s hk e0 ≤ ρ0) (o1 : OpLe' s hk m e1 ρ1)
    (oe : OpLe s hk e ρe) (os : OpLe s hk sk ρs) (ob : OpLe s hk fb ρb) (hr : vN s hk r ≤ Br)
    (hu : vN s hk fu ≤ Bu) (hv : ∀ i, |(fv i : ℝ)| ≤ Bv)
    (hR1 : ρ0 + ρ1 * (√k * (p - 1) / 2) + ρe * Br + ρs * Bu + ρb * Br ≤ R1) (c0 : Fin k → ℝ)
    (hC : ∀ z : Fin k → ℝ, (∀ i, |z i| ≤ q / (2 * p) + Bv + theta p k) → ∀ i, |z i - c0 i| ≤ side / 2) :
    Passes (CubeBall c0 side R1) (coef hk (Lv - br s hk (U ⬝ᵥ (rd _ _ ∘ sk)))) := by
  have hx := xi_le s hk sk e r fu e0 e1 h' (Fact.out : p.Prime).pos hkm hH o0 o1 oe os hr hu
  have hc : coef hk (Lv - br s hk ((rd _ _ ∘ r) ⬝ᵥ w)) = fun i =>
      ((coef hk (br s hk (r ⬝ᵥ fb)) i + Mv (bet p ω) h' i + fv i : ℤ) : ZMod q) := by
    funext i
    rw [Int.cast_add, Int.cast_add, ← coef_br_rd (ZMod q), hV, RingHom.map_dotProduct]
    simp only [iv, dotProduct_add, map_add, map_sub, coef_vec, Pi.add_apply, Pi.sub_apply]; ring
  rw [star_int s hk Am a0 a1 w U w' y sk e r fu e0 e1 h' Lv hw hw' hy hU, ← hω, hc]
  refine aimed_passes hkm ω ok h' hH he _ fv _ Bv R1 side c0 hv ?_ hC
  have := brN_add s hk (r ⬝ᵥ fb) (e0 + hR s k h' * e1 + r ⬝ᵥ e - fu ⬝ᵥ sk)
  rw [brN, map_add, map_add] at this
  simp only [Pi.add_apply, Int.cast_add] at this
  linarith [ob.2 r, mul_le_mul_of_nonneg_left hr ob.1]

end ExactLinearTest
