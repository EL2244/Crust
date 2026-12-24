import Ml87.Quantum.Proof.OpensParts
-- A copy of `Quantum.Proof.OpensAddressBase` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Norms, inner products and the mean over one key -/
noncomputable section
namespace Quantum.Opened.Addr
open Classical Finset Function
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
variable {Y J K C B B' : Type} [Fintype Y] [Fintype J] [Fintype K] [Fintype B] [Fintype B']

/-- The norm of a state. -/
def nm (f : Vc J K Y B) : ℝ := √(sq f)
def ip (f g : Vc J K Y B) : ℂ := ∑ w, ∑ b, conj (f w b) * g w b
def toE (f : Vc J K Y B) : EuclideanSpace ℂ (((J → K) × Y) × B) := WithLp.toLp 2 fun x => f x.1 x.2
theorem sq_nonneg' (f : Vc J K Y B) : 0 ≤ sq f := by unfold sq; positivity
theorem nm_nonneg (f : Vc J K Y B) : 0 ≤ nm f := Real.sqrt_nonneg _
theorem nm_sq (f : Vc J K Y B) : nm f ^ 2 = sq f := Real.sq_sqrt (sq_nonneg' f)
theorem nm_eq (f : Vc J K Y B) : nm f = ‖toE f‖ := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]; rfl
theorem nm_add (f g : Vc J K Y B) : nm (f + g) ≤ nm f + nm g := by
  rw [nm_eq, nm_eq, nm_eq]; exact norm_add_le (toE f) (toE g)
theorem nm_sub (f g : Vc J K Y B) : nm (f - g) ≤ nm f + nm g := by
  rw [nm_eq, nm_eq, nm_eq]; exact norm_sub_le (toE f) (toE g)
theorem nm_smul (r : ℝ) (hr : 0 ≤ r) (f : Vc J K Y B) : nm ((r : ℂ) • f) = r * nm f := by
  rw [nm_eq, nm_eq, show toE ((r : ℂ) • f) = (r : ℂ) • toE f from rfl, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
theorem sq_zero : sq (0 : Vc J K Y B) = 0 := by simp [sq]
theorem nm_zero : nm (0 : Vc J K Y B) = 0 := by simp [nm, sq_zero]
theorem nm_le_of_sq {f : Vc J K Y B} {g : Vc J K Y B'} {r : ℝ} (hr : 0 ≤ r) (h : sq f ≤ r ^ 2 * sq g) : nm f ≤ r * nm g := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hr (nm_nonneg g), ?_⟩
  rw [mul_pow, nm_sq]; exact h
theorem nm_mono {f : Vc J K Y B} {g : Vc J K Y B'} (h : sq f ≤ sq g) : nm f ≤ nm g := Real.sqrt_le_sqrt h
theorem sq_le_of_nm {f : Vc J K Y B} {r : ℝ} (h : nm f ≤ r) : sq f ≤ r ^ 2 := by
  rw [← nm_sq]; exact pow_le_pow_left₀ (nm_nonneg f) h 2
theorem norm_add_sq' (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (conj a * b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring
theorem sq_add (f g : Vc J K Y B) : sq (f + g) = sq f + sq g + 2 * (ip f g).re := by
  simp only [sq, ip, Pi.add_apply, norm_add_sq', sum_add_distrib, Complex.re_sum, mul_sum]
theorem sq_add_of_ip {f g : Vc J K Y B} (h : ip f g = 0) : sq (f + g) = sq f + sq g := by rw [sq_add, h]; simp
theorem ip_sum (f : Vc J K Y B) (F : Finset (Finset J)) (Φ : Fam J K Y B) : ip f (∑ T ∈ F, Φ T) = ∑ T ∈ F, ip f (Φ T) := by
  simp only [ip, Finset.sum_apply, mul_sum]
  rw [sum_comm (s := F)]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
theorem ip_comm (f g : Vc J K Y B) : ip g f = conj (ip f g) := by
  simp only [ip, map_sum, map_mul, Complex.conj_conj, mul_comm]

/-! ## The mean over the key of one address -/
/-- A sum over keys is the sum of its means over the key of j. -/
theorem sum_update {M : Type} [AddCommMonoid M] (j : J) (F : (J → K) → M) :
    ∑ k : J → K, ∑ κ, F (update k j κ) = Fintype.card K • ∑ k, F k := by
  have e : ∑ x : (J → K) × K, F (update x.1 j x.2) = ∑ x : (J → K) × K, F x.1 :=
    Fintype.sum_bijective (fun x : (J → K) × K => (update x.1 j x.2, x.1 j))
      (Involutive.bijective fun x => by simp) _ _ fun _ => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  rw [e]; simp [smul_sum]
theorem sum_update' {M : Type} [AddCommMonoid M] (j : J) (F : (J → K) × Y → M) :
    ∑ w : (J → K) × Y, ∑ κ, F (update w.1 j κ, w.2) = Fintype.card K • ∑ w, F w := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, smul_sum]
  exact sum_congr rfl fun y _ => sum_update j fun k => F (k, y)
/-- The state does not read the key of j. -/
def Inv (j : J) (f : Vc J K Y B) : Prop := ∀ (w : (J → K) × Y) κ, f (update w.1 j κ, w.2) = f w
theorem inv_E (j : J) (f : Vc J K Y B) : Inv j (E j f) := fun w κ => by funext b; simp [E]
theorem inv_of_E {j : J} {f : Vc J K Y B} (h : E j f = f) : Inv j f := h ▸ inv_E j f
theorem Inv.add {j : J} {f g : Vc J K Y B} (h : Inv j f) (h' : Inv j g) : Inv j (f + g) := fun w κ => by
  simp only [Pi.add_apply, h w κ, h' w κ]
theorem Inv.sub {j : J} {f g : Vc J K Y B} (h : Inv j f) (h' : Inv j g) : Inv j (f - g) := fun w κ => by
  simp only [Pi.sub_apply, h w κ, h' w κ]
theorem Inv.smul {j : J} {f : Vc J K Y B} (h : Inv j f) (r : ℂ) : Inv j (r • f) := fun w κ => by
  simp only [Pi.smul_apply, h w κ]
theorem E_add (j : J) (f g : Vc J K Y B) : E j (f + g) = E j f + E j g := by
  funext w b; simp [E, sum_add_distrib, add_div]
theorem E_sub (j : J) (f g : Vc J K Y B) : E j (f - g) = E j f - E j g := by
  funext w b; simp [E, sum_sub_distrib, sub_div]
theorem E_smul (j : J) (r : ℂ) (f : Vc J K Y B) : E j (r • f) = r • E j f := by
  funext w b; simp [E, mul_sum, mul_div_assoc, sum_div]
theorem E_zero (j : J) : E j (0 : Vc J K Y B) = 0 := by funext w b; simp [E]
variable [Nonempty K]
theorem card_ne : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
theorem card_pos' : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
theorem E_of_inv {j : J} {f : Vc J K Y B} (h : Inv j f) : E j f = f := by
  funext w b
  simp only [E, h w, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ card_ne
theorem E_rest (j : J) (f : Vc J K Y B) : E j (f - E j f) = 0 := by rw [E_sub, E_of_inv (inv_E j f), sub_self]
/-- A state that does not read the key is orthogonal to one with mean zero. -/
theorem ip_zero {j : J} {u v : Vc J K Y B} (hu : Inv j u) (hv : E j v = 0) : ip u v = 0 := by
  have h := sum_update' j fun w => ∑ b, conj (u w b) * v w b
  have z : ∀ w : (J → K) × Y, ∑ κ, ∑ b, conj (u (update w.1 j κ, w.2) b) * v (update w.1 j κ, w.2) b = 0 := fun w => by
    rw [sum_comm]
    refine sum_eq_zero fun b _ => ?_
    have := congrFun (congrFun hv w) b
    simp only [E, Pi.zero_apply, div_eq_zero_iff, card_ne, or_false] at this
    simp only [hu w, ← mul_sum, this, mul_zero]
  simp only [z, sum_const_zero, nsmul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left card_ne
theorem sq_pair {j : J} {u v : Vc J K Y B} (hu : Inv j u) (hv : E j v = 0) : sq (u + v) = sq u + sq v :=
  sq_add_of_ip (ip_zero hu hv)
theorem sq_E (j : J) (f : Vc J K Y B) : sq f = sq (E j f) + sq (f - E j f) := by
  rw [← sq_pair (inv_E j f) (E_rest j f), add_sub_cancel]
theorem nm_E (j : J) (f : Vc J K Y B) : nm (E j f) ≤ nm f := nm_mono (by linarith [sq_E j f, sq_nonneg' (f - E j f)])
theorem nm_rest (j : J) (f : Vc J K Y B) : nm (f - E j f) ≤ nm f := nm_mono (by linarith [sq_E j f, sq_nonneg' (E j f)])

/-! ## The states of a family are orthogonal -/
theorem ip_of_mem {c : Ctx J K Y C} {Φ : Fam J K Y B} (h : Split c Φ) {T T' : Finset J} {j : J} (a : j ∉ T) (a' : j ∈ T') :
    ip (Φ T) (Φ T') = 0 := by
  by_cases s : j ∈ c.shown
  · simp [ip, h.2 T' j a' s]
  · exact ip_zero (inv_of_E (by rw [h.1 T j s, if_neg a])) (by rw [h.1 T' j s, if_pos a'])
theorem ip_of_ne {c : Ctx J K Y C} {Φ : Fam J K Y B} (h : Split c Φ) {T T' : Finset J} (ne : T ≠ T') :
    ip (Φ T) (Φ T') = 0 := by
  by_cases s : T' ⊆ T
  · obtain ⟨j, a, a'⟩ := not_subset.1 fun s' => ne (Subset.antisymm s' s)
    rw [ip_comm, ip_of_mem h a' a, map_zero]
  · obtain ⟨j, a, a'⟩ := not_subset.1 s
    exact ip_of_mem h a' a
end Quantum.Opened.Addr
namespace Quantum.Opened
open Classical Finset Addr
theorem orth : Orth := fun _ _ _ _ _ _ _ _ _ _ c Φ F h => by
  induction F using Finset.induction_on with
  | empty => simpa using sq_zero
  | insert T F hT ih =>
    rw [sum_insert hT, sum_insert hT, sq_add_of_ip, ih]
    rw [ip_sum]
    exact sum_eq_zero fun T' hT' => ip_of_ne h fun e => hT (e ▸ hT')
end Quantum.Opened
