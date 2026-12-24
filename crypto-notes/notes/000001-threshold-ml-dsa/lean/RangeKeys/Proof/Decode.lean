import RangeKeys.Statement.Progress
import RangeKeys.Proof.Through
import Common.Tools.Mean
import Common.Tools.Prog
/-! # Robust decoding and the test of degree -/
noncomputable section
namespace RangeKeys.Progress
open Common ShortLived Classical Finset Function Polynomial
open scoped ENNReal
variable {G : Setting} {M : Type} [AddCommGroup M] [Module Fq M] {E : Fin G.f ↪ Party G} {n : ℕ}

theorem poly_sub (v v' : M) (c c' : Fin G.f → M) (l : Party G) : poly (v - v') (c - c') l = poly v c l - poly v' c' l := by
  simp only [poly, Pi.sub_apply, smul_sub, sum_sub_distrib]; abel
theorem poly_map {M' : Type} [AddCommGroup M'] [Module Fq M'] (φ : M →ₗ[Fq] M') (v : M) (c : Fin G.f → M) (l : Party G) :
    φ (poly v c l) = poly (φ v) (fun k => φ (c k)) l := by simp only [poly, map_add, map_sum, map_smul]
/-- A polynomial of degree `f` with `f + 1` roots among the parties is zero. -/
theorem poly_zero (hN : G.N ≤ 128) {v : M} {c : Fin G.f → M} {T : Finset (Party G)} (hT : G.f + 1 ≤ #T)
    (h : ∀ l ∈ T, poly v c l = 0) : v = 0 ∧ ∀ l, poly v c l = 0 := by
  have key (φ : Module.Dual Fq M) : φ v = 0 ∧ ∀ l, φ (poly v c l) = 0 := by
    let P : Fq[X] := C (φ v) + ∑ k : Fin G.f, C (φ (c k)) * X ^ (k.val + 1)
    have ev (l : Party G) : P.eval (pointOf l) = φ (poly v c l) := by
      rw [poly_map]
      simp only [P, poly, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X, smul_eq_mul, pointOf, mul_comm]
    have deg : P.natDegree ≤ G.f := (natDegree_add_le _ _).trans (max_le (by simp)
      (natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans k.isLt))
    have zero : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (T.image pointOf) (fun x hx => by
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hx; rw [ev, h l hl, map_zero])
      (by rw [card_image_of_injective _ (pointOf_inj hN)]; omega)
    refine ⟨?_, fun l => by rw [← ev, zero, eval_zero]⟩
    have := congrArg (Polynomial.eval 0) zero
    simpa [P, eval_finsetSum] using this
  exact ⟨(Module.forall_dual_apply_eq_zero_iff Fq v).1 fun φ => (key φ).1,
    fun l => (Module.forall_dual_apply_eq_zero_iff Fq _).1 fun φ => (key φ).2 l⟩
theorem many_honest (hG : G.Fit E n) : 2 * G.f + 1 ≤ #G.Cᶜ := by
  have := hG.card_le; have := hG.three; rw [card_compl, Fintype.card_fin]; omega
theorem agrees (hG : G.Fit E n) {v v' : M} {c c' : Fin G.f → M} {lie} {T : Finset (Party G)} (hT : 2 * G.f + 1 ≤ #T)
    (h : ∀ l ∈ T, sent (poly v c) lie l = poly v' c' l) : v' = v ∧ ∀ l, poly v' c' l = poly v c l := by
  have hc : G.f + 1 ≤ #(T \ G.C) := by have := le_card_sdiff G.C T; have := hG.card_le; omega
  have := poly_zero hG.size.2 (v := v' - v) (c := c' - c) hc fun l hl => by
    rw [poly_sub, ← h l (mem_sdiff.1 hl).1, sent, if_neg (mem_sdiff.1 hl).2, sub_self]
  exact ⟨sub_eq_zero.1 this.1, fun l => sub_eq_zero.1 ((poly_sub ..).symm.trans (this.2 l))⟩
/-- Honest points on a polynomial yield its value at 0. -/
theorem yields_of (hG : G.Fit E n) {u : Party G → M} {v : M} (c : Fin G.f → M) (h : ∀ l ∉ G.C, u l = poly v c l) :
    Yields u v := fun lie => by
  have e : sent u lie = sent (poly v c) lie := funext fun l => by unfold sent; split; exacts [rfl, h l ‹_›]
  rw [e]
  exact ⟨⟨c, G.Cᶜ, many_honest hG, fun l hl => if_neg (mem_compl.1 hl)⟩, fun v' ⟨c', T, hT, x⟩ => (agrees hG hT x).1⟩
theorem robust : Robust := fun _ _ _ hG => ⟨many_honest hG, fun _ _ _ _ c =>
  ⟨yields_of hG c fun _ _ => rfl, fun _ _ _ _ hT h => (agrees hG hT h).2⟩⟩

/-! ## Scores -/
variable {A K : Type} [Fintype A] [Fintype K]
theorem score_poly (w : (A → Fq) × (K → Fq)) (m : Fq) (mc : Fin G.f → Fq) (u : A → K → Fq) (uc : A → K → Fin G.f → Fq)
    (l : Party G) : score w (poly m mc l) (fun a k => poly (u a k) (uc a k) l) =
      poly (score w m u) (fun j => score w (mc j) fun a k => uc a k j) l := by
  simp only [score, poly, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  rw [add_add_add_comm]
  congr 2
  rw [sum_comm (γ := Fin G.f)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
theorem through_poly (hN : G.N ≤ 128) (S : Fin G.f ↪ Party G) (v : Fq) (c : Fin G.f → Fq) (l : Party G) :
    through S v (fun k => poly v c (S k)) l = poly v c l := by
  obtain ⟨u, rfl⟩ := (coefOf_bijective (E := S) hN v).2 c
  have e (l) : poly v (coefOf S v u) l = through S v u l := through_coef hN v u l
  simp only [e, through_at hN]
theorem honestPasses : HonestPasses := by
  intro G E n hG A K _ _ w m mc u uc own
  refine ⟨fun S l => ?_, yields_of hG (fun j => score w 0 fun a k => uc a k j) fun l _ => ?_⟩
  · simp only [own, score_poly]; exact through_poly hG.size.2 S _ _ l
  · have : (0 : Party G → Fq) l = poly 0 (fun _ : Fin G.f => (0 : Fq)) l := by simp [poly]
    simp only [own]; rw [this, score_poly]

theorem card_fq : (Fintype.card Fq : ℝ≥0∞) = q := by rw [ZMod.card]
/-- A linear form that is not zero takes each value with chance `1/q`. -/
theorem linear_le {ι : Type} [Fintype ι] (γ : ι → Fq) {i₀ : ι} (h : γ i₀ ≠ 0) (c : Fq) :
    mean (unif (ι → Fq)) (fun x => ind (c + ∑ i, x i * γ i = 0)) ≤ 1 / q := by
  have shift (t : Fq) : mean (unif (ι → Fq)) (fun x => ind (c + ∑ i, x i * γ i = 0)) =
      mean (unif (ι → Fq)) fun x => ind (t * γ i₀ + (c + ∑ i, x i * γ i) = 0) := by
    conv_lhs => rw [← unif_map_add (Pi.single i₀ t : ι → Fq), mean_map]
    refine congrArg _ (funext fun x => ind_congr ?_)
    simp only [Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    rw [add_left_comm]
  rw [← mean_const (unif Fq) (mean _ _), mean_congr _ fun t _ => shift t, mean_comm]
  refine mean_le _ fun x _ => ?_
  have := mean_unif_set {t : Fq | t * γ i₀ + (c + ∑ i, x i * γ i) = 0} 1 (by
    rw [Nat.cast_one, Set.encard_le_one_iff]
    exact fun t t' a b => mul_right_cancel₀ h (add_right_cancel (a.trans b.symm)))
  simpa only [Set.mem_ofPred_eq, card_fq, Nat.cast_one] using this
theorem score_le (u : A → K → Fq) {a₀ k₀} (h : u a₀ k₀ ≠ 0) (c : Fq) :
    mean (unif ((A → Fq) × (K → Fq))) (fun w => ind (score w c u = 0)) ≤ 2 / q := by
  rw [mean_unif_prod, mean_comm]
  have one (β : K → Fq) : mean (unif (A → Fq)) (fun α => ind (score (α, β) c u = 0)) ≤
      ind (0 + ∑ k, β k * u a₀ k = 0) + 1 / q := by
    by_cases z : ∑ k, β k * u a₀ k = 0
    · rw [ind_pos (by rw [z, add_zero])]; exact (mean_ind_le_one _ _).trans le_self_add
    · exact (linear_le (fun a => ∑ k, β k * u a k) z c).trans le_add_self
  refine (mean_mono _ fun β _ => one β).trans ?_
  rw [mean_add_const, ← one_add_one_eq_two, ENNReal.add_div]
  exact add_le_add (linear_le (u a₀) h 0) le_rfl
theorem all_le {W : Type} [Fintype W] [Nonempty W] {b : ℝ≥0∞} {R : ℕ} (P : Fin R → W → Prop)
    (h : ∀ r, mean (unif W) (fun w => ind (P r w)) ≤ b) :
    mean (unif (Fin R → W)) (fun w => ind (∀ r, P r (w r))) ≤ b ^ R := by
  rw [unif_pi]
  induction R with
  | zero => exact (mean_ind_le_one _ _).trans (pow_zero b).ge
  | succ R ih =>
    simp only [each_succ, mean_bind', mean_pure', Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ind_and, mean_mul]
    rw [mean_mul_const, pow_succ']
    exact mul_le_mul' (h 0) (ih _ fun r => h r.succ)
/-- The values that lie on a polynomial over `H` form a subspace. -/
def onPoly (H : Finset (Party G)) : Submodule Fq (Party G → Fq) where
  carrier := {u | OnPoly H u}
  add_mem' := fun ⟨v, c, h⟩ ⟨v', c', h'⟩ => ⟨v + v', c + c', fun l hl => by
    simp only [Pi.add_apply, h l hl, h' l hl, poly, smul_add, sum_add_distrib]; abel⟩
  zero_mem' := ⟨0, 0, fun l _ => by simp [poly]⟩
  smul_mem' := fun t _ ⟨v, c, h⟩ => ⟨t • v, t • c, fun l hl => by
    simp only [Pi.smul_apply, h l hl, poly, smul_add, smul_sum, smul_comm t]⟩
theorem catches : Catches := by
  intro A K _ _ R
  refine ⟨fun G H m u ⟨a₀, k₀, h⟩ => ?_, fun u u' h => ?_⟩
  · obtain ⟨φ, h1, h2⟩ := (onPoly H).exists_dual_map_eq_bot_of_notMem (x := fun l => u l a₀ k₀) h inferInstance
    rw [← mean_ind]
    refine le_trans (mean_ind_mono _ fun w _ hw r => ?_)
      (all_le (fun r w => score w (φ (m r)) (fun a k => φ fun l => u l a k) = 0) fun r =>
        score_le (a₀ := a₀) (k₀ := k₀) (fun a k => φ fun l => u l a k) h1 _)
    have z : φ (fun l => score (w r) (m r l) (u l)) = 0 := by
      have := Submodule.mem_map_of_mem (f := φ) (show _ ∈ onPoly H from hw r)
      rwa [h2, Submodule.mem_bot] at this
    have e : (fun l => score (w r) (m r l) (u l)) = m r + ∑ a, (w r).1 a • ∑ k, (w r).2 k • fun l => u l a k := by
      funext l; simp only [score, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [e] at z
    simpa only [score, map_add, map_sum, map_smul, smul_eq_mul] using z
  · obtain ⟨a₀, h⟩ := Function.ne_iff.1 h
    obtain ⟨k₀, h⟩ := Function.ne_iff.1 h
    rw [← mean_ind]
    refine le_trans (mean_ind_mono _ fun w _ hw r => ?_)
      (all_le (fun _ w => score w 0 (u - u') = 0) fun _ => score_le (a₀ := a₀) (k₀ := k₀) _ (sub_ne_zero.2 h) _)
    have := sub_eq_zero.2 (hw r)
    simpa only [score, zero_add, Pi.sub_apply, mul_sub, sum_sub_distrib] using this
end RangeKeys.Progress
