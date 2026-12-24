import Glaze.Samples.Proof.Linear
import Glaze.Samples.Proof.Column

/-! # Polynomial claims

On straight places the two sides of the check differ by a polynomial of degree `D` in the joined digit, whose top coefficient
is the weighted sum of the errors. Each value of the joined digit comes from 32 vectors of digits at most. -/

noncomputable section

namespace Glaze.Samples

open Finset Polynomial
open Glaze.Lasting (chance chance_mono)
open scoped Classical

section
variable {F R : Type} [CommRing F] [CommRing R] [Algebra F R]

/-- The polynomial has degree at most `e`, with the coefficient `c` there. -/
def Top (e : ℕ) (c : R) (q : R[X]) : Prop := q.natDegree ≤ e ∧ q.coeff e = c

theorem Top.const (c : R) : Top 0 c (C c) := ⟨(natDegree_C c).le, coeff_C_zero⟩

theorem Top.of_lt {e : ℕ} {q : R[X]} (h : q.natDegree < e) : Top e 0 q := ⟨h.le, coeff_eq_zero_of_natDegree_lt h⟩

theorem Top.add {e : ℕ} {c c' : R} {q q' : R[X]} (h : Top e c q) (h' : Top e c' q') : Top e (c + c') (q + q') :=
  ⟨natDegree_add_le_of_degree_le h.1 h'.1, by rw [coeff_add, h.2, h'.2]⟩

theorem Top.sub {e : ℕ} {c c' : R} {q q' : R[X]} (h : Top e c q) (h' : Top e c' q') : Top e (c - c') (q - q') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.1 h'.1), by rw [coeff_sub, h.2, h'.2]⟩

theorem Top.mul {e e' : ℕ} {c c' : R} {q q' : R[X]} (h : Top e c q) (h' : Top e' c' q') : Top (e + e') (c * c') (q * q') :=
  ⟨natDegree_mul_le_of_le h.1 h'.1, by rw [coeff_mul_add_eq_of_natDegree_le h.1 h'.1, h.2, h'.2]⟩

theorem Top.pow {e : ℕ} {c : R} {q : R[X]} (h : Top e c q) (n : ℕ) : Top (n * e) (c ^ n) (q ^ n) :=
  ⟨natDegree_pow_le_of_le n h.1, by rw [coeff_pow_of_natDegree_le h.1, h.2]⟩

theorem Top.sum {ι : Type} (s : Finset ι) {e : ℕ} {c : ι → R} {q : ι → R[X]} (h : ∀ i ∈ s, Top e (c i) (q i)) :
    Top e (∑ i ∈ s, c i) (∑ i ∈ s, q i) :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, by
    rw [finsetSum_coeff]; exact sum_congr rfl fun i hi => (h i hi).2⟩

theorem Top.prod {ι : Type} (s : Finset ι) {e : ι → ℕ} {c : ι → R} {q : ι → R[X]} (h : ∀ i, Top (e i) (c i) (q i)) :
    Top (∑ i ∈ s, e i) (∏ i ∈ s, c i) (∏ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Top.const (1 : R)
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, prod_insert hi]; exact (h i).mul ih

theorem Top.X_pow (n : ℕ) : Top n (1 : R) (X ^ n) := ⟨natDegree_X_pow_le n, by simp⟩

theorem Top.line (m w : R) : Top 1 w (C m + C w * X) := by
  have h1 : Top (0 + 1) (w * 1) (C w * X ^ 1) := (Top.const w).mul (Top.X_pow 1)
  have h2 : Top 1 0 (C m) := Top.of_lt (by rw [natDegree_C]; exact one_pos)
  simpa using h2.add (by simpa using h1)

theorem Top.homogeneous {V e : ℕ} {φ : MvPolynomial (Fin V) F} (h : φ.IsHomogeneous e) (m : Fin V → R) (w : Fin V → F) :
    Top e (algebraMap F R (MvPolynomial.eval w φ)) (MvPolynomial.aeval (fun v => C (m v) + C (algebraMap F R (w v)) * X) φ) := by
  rw [φ.as_sum, map_sum, map_sum, map_sum]
  refine Top.sum _ fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, h.degree_eq_sum_deg_support hd, map_mul, Finsupp.prod,
    Finsupp.prod, map_prod, Polynomial.algebraMap_apply]
  have := (Top.const (algebraMap F R (φ.coeff d))).mul
    (Top.prod d.support fun i => (Top.line (m i) (algebraMap F R (w i))).pow (d i))
  simpa using this

theorem eval_aeval {V : ℕ} (φ : MvPolynomial (Fin V) F) (g : Fin V → R[X]) (d : R) :
    (MvPolynomial.aeval g φ).eval d = MvPolynomial.aeval (fun v => (g v).eval d) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem sum_components {V D : ℕ} {φ : MvPolynomial (Fin V) F} (h : φ.totalDegree ≤ D) :
    ∑ e ∈ range (D + 1), MvPolynomial.homogeneousComponent e φ = φ := by
  rw [← sum_subset (range_mono (Nat.succ_le_succ h)) fun e _ he =>
    MvPolynomial.homogeneousComponent_eq_zero e φ (by rw [mem_range] at he; omega), MvPolynomial.sum_homogeneousComponent]

theorem count_roots {α : Type} [IsDomain R] (T : Finset α) (J : α → R) (n : ℕ)
    (hJ : ∀ (S : Finset α) z, (∀ x ∈ S, J x = z) → S.card ≤ n) {g : R[X]} (g0 : g ≠ 0) (h : ∀ x ∈ T, g.eval (J x) = 0) :
    T.card ≤ n * g.natDegree := by
  refine (card_le_mul_card_image (f := J) T n fun z _ => hJ _ z fun x hx => (mem_filter.1 hx).2).trans
    (Nat.mul_le_mul_left _ (card_le_degree_of_subset_roots fun z hz => ?_))
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  exact (mem_roots g0).2 (h x hx)

end

theorem prime_P : P.Prime := Moulin.prime_P

instance : Fact P.Prime := ⟨prime_P⟩

theorem two_no_power (b : ZMod P) : b ^ 5 ≠ 2 := fun h => by
  have two : (2 : ZMod P) ^ 3295314051072 ≠ 1 := by
    show ¬ (2 : ZMod 16476570255361) ^ 3295314051072 = 1
    reduce_mod_char
    decide
  have b0 : b ≠ 0 := fun e => two (by
    rw [e, zero_pow (by norm_num)] at h
    exact absurd h (by decide))
  rw [← h, ← pow_mul] at two
  exact two (ZMod.pow_card_sub_one_eq_one b0)

theorem irreducible : Irreducible (X ^ 5 - C 2 : (ZMod P)[X]) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_five two_no_power

theorem isField : IsField K := by
  have := Fact.mk irreducible
  exact Field.toIsField K

theorem pack_bijective : Function.Bijective pack := by
  have monic : (X ^ 5 - C 2 : (ZMod P)[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  let pb := AdjoinRoot.powerBasis' monic
  have dim : pb.dim = 5 := natDegree_X_pow_sub_C
  have : pack = (pb.basis.reindex (finCongr dim)).equivFun.symm := funext fun x => by
    rw [Module.Basis.equivFun_symm_apply, pack]
    refine sum_congr rfl fun i _ => ?_
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
    rfl
  rw [this]
  exact LinearEquiv.bijective _

theorem joinK_eq (x : Column → ZMod P) :
    joinK x = pack fun i => ∑ j : Fin 4, 2 ^ (11 * j.val) * x (finProdFinEquiv (i, j)) := by
  rw [joinK, ← (finProdFinEquiv (m := 5) (n := 4)).sum_comp, Fintype.sum_prod_type, pack]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_smul]
  refine sum_congr rfl fun j _ => ?_
  have := j.2
  rw [finProdFinEquiv_apply_val, show (j.val + 4 * i.val) % 4 = j.val by omega, show (j.val + 4 * i.val) / 4 = i.val by omega]

/-- One value of the joined digit comes from 32 vectors of digits at most. -/
theorem fibre_le (T : Finset (Column → Digit)) (z : K) (h : ∀ Δ ∈ T, joinK (fun c => dig (Δ c)) = z) : T.card ≤ 32 := by
  rw [show 32 = (Fintype.piFinset fun _ : Fin 5 => range 2).card by simp]
  refine card_le_card_of_injOn (fun Δ i => number (fun j : Fin 4 => Δ (finProdFinEquiv (i, j))) / P) (fun Δ _ => ?_)
    fun Δ hΔ Δ' hΔ' e => ?_
  · refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.div_lt_of_lt_mul ((number_lt _).trans ?_)))
    norm_num [P]
  · have e1 := (h Δ hΔ).trans (h Δ' hΔ').symm
    rw [joinK_eq, joinK_eq] at e1
    have e2 := pack_bijective.1 e1
    funext c
    obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := 5) (n := 4)).surjective c
    have e3 := congrFun e2 i
    rw [sum_dig fun j : Fin 4 => Δ (finProdFinEquiv (i, j)), sum_dig fun j : Fin 4 => Δ' (finProdFinEquiv (i, j)),
      sub_left_inj] at e3
    exact congrFun (number_injective (eq_of_div_of_cast e3 (congrFun e i))) j

theorem joinK_line (w : ZMod P) (x k : Column → ZMod P) :
    joinK (fun c => w * x c + k c) = joinK k + algebraMap (ZMod P) K w * joinK x := by
  simp only [joinK, mul_sum, ← sum_add_distrib, Algebra.smul_def, map_mul, map_add]
  exact sum_congr rfl fun c _ => by ring

/-- The gap of the check on lines, as a polynomial in the joined digit. -/
theorem gap {V L D : ℕ} {f : Fin L → MvPolynomial (Fin V) (ZMod P)} (hf : ∀ l, (f l).totalDegree ≤ D) (χ : Fin L → K)
    (m : Fin V → K) (w : Fin V → ZMod P) (m' μ : Fin (D - 1) → Fin 5 → K) (U : Fin D → K) :
    ∃ g : K[X], Top D (∑ l, χ l * algebraMap (ZMod P) K (MvPolynomial.eval w (f l))) g ∧ ∀ d, g.eval d =
      side D f χ d (fun v => m v + algebraMap (ZMod P) K (w v) * d) (fun s i => m' s i + μ s i * d) - ∑ e, U e * d ^ e.val := by
  refine ⟨∑ l, C (χ l) * ∑ e ∈ range (D + 1), MvPolynomial.aeval (fun v => C (m v) + C (algebraMap (ZMod P) K (w v)) * X)
      (MvPolynomial.homogeneousComponent e (f l)) * X ^ (D - e) +
    ∑ s, (∑ i, C (root ^ i.val) * (C (m' s i) + C (μ s i) * X)) * X ^ s.val - ∑ e, C (U e) * X ^ e.val, ?_, fun d => ?_⟩
  · have t1 : ∀ l, Top D (algebraMap (ZMod P) K (MvPolynomial.eval w (f l))) (∑ e ∈ range (D + 1), MvPolynomial.aeval
        (fun v => C (m v) + C (algebraMap (ZMod P) K (w v)) * X) (MvPolynomial.homogeneousComponent e (f l)) * X ^ (D - e)) :=
      fun l => by
        conv => enter [2]; rw [← sum_components (hf l), map_sum, map_sum]
        refine Top.sum _ fun e he => ?_
        have := (Top.homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous e (f l)) m w).mul (Top.X_pow (D - e))
        rwa [mul_one, show e + (D - e) = D by rw [mem_range] at he; omega] at this
    have t2 : Top D (∑ _s : Fin (D - 1), 0) (∑ s : Fin (D - 1), (∑ i : Fin 5, C (root ^ i.val) * (C (m' s i) + C (μ s i) * X)) *
        X ^ s.val) := Top.sum _ fun s _ => Top.of_lt
      ((((Top.sum _ fun i _ => (Top.const _).mul (Top.line _ _)).mul (Top.X_pow _)).1).trans_lt (by have := s.2; omega))
    have t3 : Top D (∑ _e : Fin D, 0) (∑ e : Fin D, C (U e) * X ^ e.val) := Top.sum _ fun e _ => Top.of_lt
      ((((Top.const _).mul (Top.X_pow _)).1).trans_lt (by have := e.2; omega))
    have := ((Top.sum univ fun l _ => by simpa only [zero_add] using (Top.const (χ l)).mul (t1 l)).add t2).sub t3
    simpa only [sum_const_zero, add_zero, sub_zero] using this
  · simp only [side, eval_sub, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_aeval]

theorem polynomialClaim : PolynomialClaim := by
  refine ⟨isField, pack_bijective, fun V L D a f hf => ?_⟩
  have := isField.isDomain
  have hP : 2 ^ 22 < P := by norm_num [P]
  by_cases h : ∃ w : Fin V → ZMod P, (∀ v, (a v).Value (w v)) ∧ ∃ l, MvPolynomial.eval w (f l) ≠ 0
  swap
  · rw [chance_never fun χ ⟨θ, a', θ', G, U, w, hw, _, hl, _⟩ => h ⟨w, fun v => (hw v).1, hl⟩]
    positivity
  obtain ⟨w, hw, l₀, hl⟩ := h
  have := meet_chance (n := 5) (fun l => MvPolynomial.eval w (f l)) (Function.ne_iff.2 ⟨l₀, hl⟩) 0
  rw [← chance_equiv (Equiv.piComm fun (_ : Fin L) (_ : Fin 5) => ZMod P)] at this
  refine (chance_mono fun χ hχ => ?_).trans this
  obtain ⟨θ, a', θ', G, U, w', hw', hμ, -, many⟩ := hχ
  obtain rfl : w = w' := funext fun v => value_unique prime_P hP _ (hw v) (hw' v).1
  choose μ hμ using hμ
  obtain ⟨k, hk⟩ := Place.Line.exists_const fun v => (hw' v).2
  obtain ⟨k', hk'⟩ := Place.Line.exists_const (ι := Fin (D - 1) × Fin 5) (a := fun x => a' x.1 x.2) (θ := fun x => θ' x.1 x.2)
    (w := fun x => μ x.1 x.2) fun x => (hμ x.1 x.2).2
  obtain ⟨g, top, hg⟩ := gap hf (fun l => pack (χ l)) (fun v => joinK (k v)) w (fun s i => joinK (k' (s, i)))
    (fun s i => algebraMap (ZMod P) K (μ s i)) U
  have zero : ∑ l, pack (χ l) * algebraMap (ZMod P) K (MvPolynomial.eval w (f l)) = 0 := by
    by_contra ne
    have g0 : g ≠ 0 := fun e => ne (by rw [← top.2, e, coeff_zero])
    refine absurd many (not_lt.2 ((count_roots _ (fun Δ : Column → Digit => joinK fun c => dig (Δ c)) 32
      (fun S z h => fibre_le S z h) g0 fun Δ hΔ => ?_).trans (Nat.mul_le_mul_left _ top.1)))
    rw [mem_filter] at hΔ
    obtain ⟨m, e⟩ := hΔ
    have e' : ∀ s i c, (a' s i).key (θ' s i c) (Δ c) = μ s i * dig (Δ c) + k' (s, i) c := fun s i => hk' Δ m (s, i)
    simp only [hk Δ m, e', joinK_line] at e
    rw [hg, e, sub_self]
  have : pack (fun i => ∑ l, χ l i * MvPolynomial.eval w (f l)) = pack 0 := by
    rw [show pack 0 = 0 by simp [pack], ← zero]
    simp only [pack, map_sum, sum_mul, Algebra.smul_def, map_mul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
  exact fun i => congrFun (pack_bijective.1 this) i

end Glaze.Samples

end
