import Glaze.Vole.Proof.Tools
import Glaze.Samples.Proof.Polynomial
/-! # The check: its polynomial, honest messages and what they show -/
noncomputable section
namespace Glaze.Vole
open Common Finset Polynomial Function Samples
open scoped Classical ENNReal
variable {F K V L : Type} [Field F] [Field K] [Algebra F K] [Fintype L] {f : L → MvPolynomial V F} {χ : L → K}

theorem eval_aeval' (φ : MvPolynomial V F) (g : V → K[X]) (d : K) : (MvPolynomial.aeval g φ).eval d = MvPolynomial.aeval (fun v => (g v).eval d) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
theorem top_part {e : ℕ} {φ : MvPolynomial V F} (h : φ.IsHomogeneous e) (m : V → K) (w : V → F) :
    Top e (algebraMap F K (MvPolynomial.eval w φ)) (MvPolynomial.aeval (fun v => C (m v) + C (algebraMap F K (w v)) * X) φ) := by
  rw [φ.as_sum, map_sum, map_sum, map_sum]
  refine Top.sum _ fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, h.degree_eq_sum_deg_support hd, map_mul, Finsupp.prod,
    Finsupp.prod, map_prod, Polynomial.algebraMap_apply]
  have := (Top.const (algebraMap F K (φ.coeff d))).mul (Top.prod d.support fun i => (Top.line (m i) (algebraMap F K (w i))).pow (d i))
  simpa using this
theorem top_lifted {φ : MvPolynomial V F} (h : φ.totalDegree ≤ 19) (m : V → K) (w : V → F) : Top 19 (algebraMap F K (MvPolynomial.eval w φ)) (lifted φ m w) := by
  have s : ∑ e ∈ range 20, MvPolynomial.homogeneousComponent e φ = φ := by
    rw [← sum_subset (range_mono (Nat.succ_le_succ h)) fun e _ he =>
      MvPolynomial.homogeneousComponent_eq_zero e φ (by rw [mem_range] at he; omega), MvPolynomial.sum_homogeneousComponent]
  conv => enter [2]; rw [← s, map_sum, map_sum]
  refine Top.sum _ fun e he => ?_
  have := (top_part (MvPolynomial.homogeneousComponent_isHomogeneous e φ) m w).mul (Top.X_pow (19 - e))
  rwa [mul_one, show e + (19 - e) = 19 by rw [mem_range] at he; omega] at this
theorem top_mask (M U : Fin 18 → K) : Top 19 0 (mask M U) := by
  have : Top 19 (∑ _s : Fin 18, 0) (mask M U) := Top.sum _ fun s _ => Top.of_lt ((((Top.line _ _).mul (Top.X_pow _)).1).trans_lt (by have := s.2; omega))
  simpa using this
theorem top_whole (hf : ∀ l, (f l).totalDegree ≤ 19) (m : V → K) (w : V → F) (M U : Fin 18 → K) :
    Top 19 (∑ l, MvPolynomial.eval w (f l) • χ l) (∑ l, C (χ l) * lifted (f l) m w + mask M U) := by
  have := (Top.sum univ fun l _ => by simpa only [zero_add] using (Top.const (χ l)).mul (top_lifted (hf l) m w)).add (top_mask M U)
  simpa only [add_zero, Algebra.smul_def, mul_comm] using this
theorem top_gap (hf : ∀ l, (f l).totalDegree ≤ 19) (m : V → K) (w : V → F) (M U : Fin 18 → K) (Y : Fin 19 → K) :
    Top 19 (∑ l, MvPolynomial.eval w (f l) • χ l) (gap f χ m w M U Y) := by
  have t : Top 19 (∑ _e : Fin 19, 0) (∑ e : Fin 19, C (Y e) * X ^ e.val) := Top.sum _ fun e _ => Top.of_lt
    ((((Top.const _).mul (Top.X_pow _)).1).trans_lt (by have := e.2; omega))
  simpa only [sum_const_zero, sub_zero, gap] using (top_whole hf m w M U).sub t
theorem eval_whole (Δ : K) (m : V → K) (w : V → F) (M U : Fin 18 → K) :
    (∑ l, C (χ l) * lifted (f l) m w + mask M U).eval Δ = side f χ Δ (fun v => m v + w v • Δ) fun s => M s + U s * Δ := by
  simp only [side, lifted, mask, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_aeval', Algebra.smul_def]
theorem passes_iff (Δ : K) (m : V → K) (w : V → F) (M U : Fin 18 → K) (Y : Fin 19 → K) : Passes f χ Δ m w M U Y ↔ (gap f χ m w M U Y).eval Δ = 0 := by
  rw [gap, eval_sub, eval_whole, sub_eq_zero]; simp only [Passes, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
theorem sent_passes (hf : ∀ l, (f l).totalDegree ≤ 19) {w : V → F} (h0 : ∀ l, MvPolynomial.eval w (f l) = 0) (Δ : K) (m : V → K) (M U : Fin 18 → K) :
    Passes f χ Δ m w M U (sent f χ m w M U) := by
  obtain ⟨d, c⟩ := top_whole (χ := χ) hf m w M U
  simp only [h0, zero_smul, sum_const_zero] at c
  rw [Passes, ← eval_whole, eval_eq_sum_range' (Nat.lt_succ_of_le d), sum_range_succ, c, zero_mul, add_zero, sum_range]; rfl
theorem complete : Complete := fun _ _ _ _ _ _ _ _ _ _ m w M U hf =>
  ⟨fun Y => ⟨fun Δ => passes_iff Δ m w M U Y, top_gap hf m w M U Y⟩, fun h0 Δ => sent_passes hf h0 Δ m M U⟩

theorem coeff_mask (M U : Fin 18 → K) (n : ℕ) : (mask M U).coeff n = (if h : n < 18 then M ⟨n, h⟩ else 0) + if h : 0 < n ∧ n - 1 < 18 then U ⟨n - 1, h.2⟩ else 0 := by
  have e (s : Fin 18) : ((C (M s) + C (U s) * X) * X ^ s.val).coeff n = (if n = s then M s else 0) + if n = s + 1 then U s else 0 := by
    rw [add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  simp only [mask, finsetSum_coeff, e, sum_add_distrib]
  congr 1 <;> split_ifs with h
  · rw [sum_eq_single ⟨n, h⟩ (fun s _ ne => if_neg fun e => ne (Fin.ext e.symm)) (by simp), if_pos rfl]
  · exact sum_eq_zero fun s _ => if_neg fun e => h (by have := s.2; omega)
  · rw [sum_eq_single ⟨n - 1, h.2⟩ (fun s _ ne => if_neg fun e => ne (Fin.ext (by simp only; omega))) (by simp), if_pos (by simp only; omega)]
  · exact sum_eq_zero fun s _ => if_neg fun e => h (by have := s.2; omega)
/-- The map from masks to the coefficients 1 to 18 is triangular with a unit diagonal. -/
theorem triangle (A : K[X]) (κ : Fin 18 → K) (Δ : K) : Injective fun (U : Fin 18 → K) (s : Fin 18) => (A + mask (fun s => κ s - U s * Δ) U).coeff (s.val + 1) := by
  intro U U' h
  have step (s : Fin 18) (ih : ∀ t : Fin 18, s < t → U t = U' t) : U s = U' s := by
    have := congrFun h s
    simp only [coeff_add, coeff_mask, Nat.add_sub_cancel, Nat.succ_pos, s.2, and_self, dif_pos, add_right_inj] at this
    split_ifs at this with c
    · rw [ih ⟨s + 1, c⟩ (Nat.lt_succ_self _)] at this; exact add_left_cancel this
    · exact add_left_cancel this
  funext s
  induction s using WellFoundedGT.induction with
  | _ s ih => exact step s ih
theorem pack_bij (e : Module.Basis (Fin 5) F K) : Bijective (pack e) := by
  have : pack e = e.equivFun.symm := funext fun x => (e.equivFun_symm_apply x).symm
  rw [this]; exact LinearEquiv.bijective _

theorem hides : Hides := by
  intro F K V L D J _ _ _ _ _ _ _ _ e
  refine ⟨fun f χ at' w Δ k κ hf h0 => ?_, fun A => ?_⟩
  · let top (d : D → F) (j : J) (U : Fin 18 → K) (s : Fin 18) : K := (∑ l, C (χ d j l) * lifted (f j l) (fun v => k j v - (w - d) (at' j v) • Δ j) (w ∘ at' j) +
      mask (fun s => κ j s - U s * Δ j) U).coeff (s.val + 1)
    let φ (x : (D → F) × (J → Fin 18 → Fin 5 → F)) : (D → F) × (J → Fin 18 → K) := (w - x.1, fun j => top (w - x.1) j fun s => pack e (x.2 j s))
    have inj : Injective φ := fun x y h => by
      have h1 : x.1 = y.1 := sub_right_injective (congrArg Prod.fst h)
      refine Prod.ext h1 (funext₂ fun j s => (pack_bij e).1 ?_)
      have h2 := congrFun (congrArg Prod.snd h) j
      simp only [φ, h1] at h2
      exact congrFun (triangle _ _ _ h2) s
    have card : Fintype.card ((D → F) × (J → Fin 18 → Fin 5 → F)) = Fintype.card ((D → F) × (J → Fin 18 → K)) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_of_bijective (pack_bij e)]
    rw [← map_bijective ((Fintype.bijective_iff_injective_and_card φ).2 ⟨inj, card⟩), PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun x => Prod.ext rfl (funext fun j => ?_))
    have p := sent_passes (χ := χ (w - x.1) j) (hf j) (h0 j) (Δ j) (fun v => k j v - x.1 (at' j v) • Δ j) (fun s => κ j s - pack e (x.2 j s) * Δ j) fun s => pack e (x.2 j s)
    rw [Passes, Fin.sum_univ_succ] at p
    have keys : (fun v => k j v - x.1 (at' j v) • Δ j + (w ∘ at' j) v • Δ j) = fun v => k j v + (w - x.1) (at' j v) • Δ j :=
      funext fun v => by simp only [comp_apply, Pi.sub_apply, sub_smul]; ring
    simp only [keys, sub_add_cancel, Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at p
    have tail (s : Fin 18) : sent (f j) (χ (w - x.1) j) (fun v => k j v - x.1 (at' j v) • Δ j) (w ∘ at' j) (fun s => κ j s - pack e (x.2 j s) * Δ j)
      (fun s => pack e (x.2 j s)) s.succ = (φ x).2 j s := by simp only [φ, top, sub_sub_cancel]; rfl
    funext i
    refine Fin.cases ?_ (fun s => tail s) i
    simp only [tail] at p
    exact (eq_sub_of_add_eq p.symm :)
  · refine ext_mean fun g => ?_
    rw [mean_map]
    let φ : (Fin 18 → K) × (Fin 18 → K) →+ (Fin 19 → K) := .mk' (fun x i => (mask x.1 x.2).coeff i) fun x y => funext fun i => by
      simp only [coeff_mask, Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring
    have onto : Surjective φ := fun y => ⟨(fun s => y s.castSucc, fun s => if s = 17 then y 18 else 0), funext fun i => by
      show (mask _ _).coeff i = _
      rw [coeff_mask]
      fin_cases i <;> simp⟩
    refine Eq.trans (mean_congr _ fun x _ => congrArg g (funext fun i => ?_)) (mean_hom_add φ onto (fun i => A.coeff i) g)
    exact (coeff_add ..).trans (add_comm ..)

end Glaze.Vole
