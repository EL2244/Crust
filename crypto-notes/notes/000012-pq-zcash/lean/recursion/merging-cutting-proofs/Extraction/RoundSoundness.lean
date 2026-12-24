import Mathlib
/-! `AllBut e P`: P holds for all coins of a finite set but a share e.
Nested `AllBut e1 fun c1 => ∀ m2, AllBut e2 ...` is round-by-round soundness with errors e1, e2, ...:
the bad set of a coin depends only on what precedes it. -/
open Finset Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace AllButCoins
open Classical in
def AllBut {α : Type*} [Fintype α] (e : ℝ) (P : α → Prop) : Prop :=
  (#{a | ¬ P a} : ℝ) ≤ e * Fintype.card α
variable {α : Type*} [Fintype α] {e e' : ℝ} {P Q : α → Prop}
open Classical in
lemma AllBut.mono (h : AllBut e P) (hp : ∀ a, P a → Q a) : AllBut e Q :=
  le_trans (by exact_mod_cast card_le_card fun a => by simpa using fun n p => n (hp a p)) h
lemma AllBut.le (h : AllBut e P) (he : e ≤ e') : AllBut e' P :=
  le_trans h (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
lemma AllBut.all (he : 0 ≤ e) (h : ∀ a, P a) : AllBut e P := by
  unfold AllBut; simp [h]; positivity
open Classical in
/-- from a count: at most n bad coins. -/
lemma AllBut.of_card (S : Finset α) (h : ∀ a, a ∉ S → P a) {n : ℝ} (hn : (#S : ℝ) ≤ n) :
    AllBut (n / Fintype.card α) P := by
  unfold AllBut
  rcases isEmpty_or_nonempty α with hh | hh
  · simp
  · rw [div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
    refine le_trans ?_ hn
    exact_mod_cast card_le_card fun a ha => by
      by_contra n; exact (by simpa using ha : ¬ P a) (h a n)
/-- with error below 1 some coin is good (non-vacuity of the notion). -/
lemma AllBut.exists [Nonempty α] (h : AllBut e P) (he : e < 1) : ∃ a, P a := by
  by_contra n
  push Not at n
  unfold AllBut at h
  simp [n] at h
  have : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  nlinarith
lemma AllBut.prod {β : Type*} [Fintype β] {P : α → β → Prop} (he : 0 ≤ e') (h : AllBut e fun a => AllBut e' (P a)) :
    AllBut (e + e') fun x : α × β => P x.1 x.2 := by
  classical
  unfold AllBut
  rw [card_filter, Fintype.sum_prod_type, Nat.cast_sum]
  refine (sum_le_sum (g := fun a => (if ¬ AllBut e' (P a) then 1 else 0) * (Fintype.card β : ℝ) + e' * Fintype.card β)
    fun a _ => ?_).trans ?_
  · rw [← card_filter]
    split_ifs with c
    · rw [zero_mul, zero_add]; exact c
    · rw [one_mul]; exact le_add_of_le_of_nonneg (by exact_mod_cast card_le_univ _) (by positivity)
  · rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod]
    have := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card β))
    push_cast; linarith
lemma AllBut.fst {β : Type*} [Fintype β] (h : AllBut e P) : AllBut e fun x : α × β => P x.1 :=
  (AllBut.prod (P := fun a _ => P a) le_rfl (h.mono fun _ p => .all le_rfl fun _ => p)).le (add_zero _).le
lemma AllBut.snd {β : Type*} [Fintype β] (he : 0 ≤ e) (h : AllBut e P) : AllBut e fun x : β × α => P x.2 :=
  (AllBut.prod (P := fun _ a => P a) he (.all le_rfl fun _ => h)).le (zero_add _).le
/-- strata: all positions fall in a set of at most a points (inequality of means). -/
lemma small {ι Q : Type*} [Fintype Q] [DecidableEq Q] (St : Q → Finset ι) (hd : ∀ q q', q ≠ q' → Disjoint (St q) (St q'))
    (S : Finset ι) {a : ℕ} (hS : #S ≤ a) : AllBut (((a : ℝ) / Fintype.card Q) ^ Fintype.card Q / ∏ q, (#(St q) : ℝ))
      fun x : ∀ q, St q => ¬ ∀ q, (x q).1 ∈ S := by
  classical
  rw [show ∏ q, (#(St q) : ℝ) = Fintype.card (∀ q, St q) by simp [Fintype.card_pi]]
  refine AllBut.of_card (Fintype.piFinset fun q => ({x : St q | x.1 ∈ S} : Finset _)) (by simp) ?_
  rw [Fintype.card_piFinset, Nat.cast_prod]
  rcases isEmpty_or_nonempty Q with hq | hq
  · simp
  have : ∑ q, #({x : St q | x.1 ∈ S} : Finset _) ≤ a := by
    refine le_trans ?_ hS
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun z => z.2.1) (fun z hz => by simpa using hz) ?_
    rintro ⟨q, x, hx⟩ _ ⟨q', x', hx'⟩ _ e
    simp only at e; subst e
    obtain rfl : q = q' := by
      by_contra n; exact disjoint_left.1 (hd q q' n) hx hx'
    rfl
  have h1 := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (Fintype.card Q : ℝ)⁻¹)
    (fun q => (#({x : St q | x.1 ∈ S} : Finset _) : ℝ)) (fun _ _ => by positivity) (by simp) fun _ _ => by positivity
  have h2 := pow_le_pow_left₀ (prod_nonneg fun q _ => by positivity) h1 (Fintype.card Q)
  simp only [← prod_pow, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) Fintype.card_ne_zero, ← mul_sum] at h2
  refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [div_eq_inv_mul]; gcongr; exact_mod_cast this
section
variable {k B : Type*} [Field k] [Field B] [Algebra k B]
/-- a k-functional of B on each coefficient. -/
noncomputable def cf (l : B →ₗ[k] k) : B[X] →ₗ[k] k[X] := Polynomial.lsum fun n => (monomial n) ∘ₗ l
lemma cf_coeff (l : B →ₗ[k] k) (f : B[X]) (n) : (cf l f).coeff n = l (f.coeff n) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a => simp [cf, lsum_apply, sum_monomial_index, coeff_monomial, apply_ite l]
lemma cf_mul (l : B →ₗ[k] k) (g : k[X]) (f : B[X]) : cf l (g.map (algebraMap k B) * f) = g * cf l f := by
  ext n; simp [cf_coeff, coeff_mul, ← Algebra.smul_def]
lemma cf_deg (l : B →ₗ[k] k) (f : B[X]) : (cf l f).degree ≤ f.degree :=
  degree_mono fun n => by simpa [cf_coeff] using fun h e => h (by rw [e, map_zero])
/-- a monic multiple of D over k, of degree at most [B:k] deg D. -/
lemma norm {U : Type*} [Fintype U] (e : Module.Basis U k B) {D : B[X]} (hD : D ≠ 0) :
    ∃ ν : k[X], ν.Monic ∧ ν.natDegree ≤ Fintype.card U * D.natDegree ∧ D ∣ ν.map (algebraMap k B) := by
  haveI : Module.Finite k B := Module.Finite.of_basis e
  haveI : Module.Finite B (AdjoinRoot D) := (AdjoinRoot.powerBasis hD).finite
  haveI : Module.Finite k (AdjoinRoot D) := Module.Finite.trans B _
  refine ⟨minpoly k (AdjoinRoot.root D), minpoly.monic (Algebra.IsIntegral.isIntegral _), (minpoly.natDegree_le _).trans ?_, ?_⟩
  · rw [← Module.finrank_mul_finrank k B (AdjoinRoot D), (AdjoinRoot.powerBasis hD).finrank,
      AdjoinRoot.powerBasis_dim, Module.finrank_eq_card_basis e]
  · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_map_algebraMap, minpoly.aeval]
end
section
variable {K : Type*} [Field K] {A : Type*} [Fintype A] [DecidableEq A]
/-- L_a(r). -/
noncomputable def lag (p : A → K) (a : A) (r : K) : K := (Lagrange.basis univ p a).eval r
/-- value at r of the interpolant of t on the points p. -/
noncomputable def ex (p : A → K) (t : A → K) (r : K) : K := ∑ a, lag p a r * t a
end
variable {K : Type*} [Field K]
/-- f is a polynomial function of degree ≤ n. -/
def PF (n : ℕ) (f : K → K) : Prop := ∃ p : K[X], p.natDegree ≤ n ∧ ∀ r, p.eval r = f r
lemma PF.poly {n} {p : K[X]} (h : p.natDegree ≤ n) : PF n fun r => p.eval r := ⟨p, h, fun _ => rfl⟩
lemma PF.const (n) (c : K) : PF n fun _ => c := ⟨C c, by simp, by simp⟩
lemma PF.le {n m} {f : K → K} (h : PF n f) (hm : n ≤ m) : PF m f := let ⟨p, a, b⟩ := h; ⟨p, a.trans hm, b⟩
lemma PF.add {n} {f g : K → K} (h : PF n f) (h' : PF n g) : PF n fun r => f r + g r := by
  obtain ⟨p, a, b⟩ := h; obtain ⟨p', a', b'⟩ := h'
  exact ⟨p + p', natDegree_add_le_of_degree_le a a', by simp [b, b']⟩
lemma PF.mul {n m} {f g : K → K} (h : PF n f) (h' : PF m g) : PF (n + m) fun r => f r * g r := by
  obtain ⟨p, a, b⟩ := h; obtain ⟨p', a', b'⟩ := h'
  exact ⟨p * p', natDegree_mul_le.trans (add_le_add a a'), by simp [b, b']⟩
lemma PF.cmul {n} {f : K → K} (c : K) (h : PF n f) : PF n fun r => c * f r := by
  simpa using (PF.const 0 c).mul h
lemma PF.mulc {n} {f : K → K} (c : K) (h : PF n f) : PF n fun r => f r * c := by
  simpa using h.mul (PF.const 0 c)
lemma PF.sub {n} {f g : K → K} (h : PF n f) (h' : PF n g) : PF n fun r => f r - g r := by
  simpa [sub_eq_add_neg] using h.add (h'.cmul (-1))
lemma PF.sum {n} {J : Type*} (s : Finset J) {f : J → K → K} (h : ∀ j ∈ s, PF n (f j)) :
    PF n fun r => ∑ j ∈ s, f j r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PF.const n 0
  | insert j s hj ih =>
    simpa [sum_insert hj] using (h j (by simp)).add (ih fun i hi => h i (by simp [hi]))
lemma PF.mv {J : Type*} {m d} (F : MvPolynomial J K) (hF : F.totalDegree ≤ d) {x : K → J → K}
    (h : ∀ j, PF m fun r => x r j) : PF (d * m) fun r => MvPolynomial.eval (x r) F := by
  choose p hp hv using h
  refine ⟨MvPolynomial.aeval p F, MvPolynomial.aeval_natDegree_le F hF p hp, fun r => ?_⟩
  have := MvPolynomial.comp_aeval_apply (φ := Polynomial.aeval r (R := K)) (f := p) F
  simpa [hv, MvPolynomial.coe_aeval_eq_eval] using this

section
variable {A : Type*} [Fintype A] [DecidableEq A] {p : A → K} (hp : Function.Injective p)
include hp
lemma lag_at (a a' : A) : lag p a (p a') = if a = a' then 1 else 0 := by
  unfold lag; split_ifs with h
  · subst h; exact Lagrange.eval_basis_self hp.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)
lemma ex_at (t : A → K) (a : A) : ex p t (p a) = t a := by simp [ex, lag_at hp]
lemma PF.lag (a : A) : PF (Fintype.card A - 1) (lag p a) :=
  PF.poly (by rw [Lagrange.natDegree_basis hp.injOn (mem_univ _), card_univ])
lemma PF.ex (t : A → K) : PF (Fintype.card A - 1) (ex p t) :=
  PF.sum _ fun a _ => (PF.lag hp a).mulc _
lemma ex_const [Nonempty A] (c r : K) : ex p (fun _ => c) r = c := by
  have := congrArg (eval r) (Lagrange.sum_basis (s := univ) hp.injOn univ_nonempty)
  simp only [eval_finset_sum, eval_one] at this
  simp only [AllButCoins.ex, AllButCoins.lag, ← sum_mul, this, one_mul]
end

variable [Fintype K]
open Classical in
lemma PF.card {n} {f : K → K} (h : PF n f) (h0 : ∃ r, f r ≠ 0) : #{r | f r = 0} ≤ n := by
  obtain ⟨p, a, b⟩ := h
  have : p ≠ 0 := by rintro rfl; obtain ⟨r, hr⟩ := h0; exact hr (by simp [← b])
  exact (card_le_degree_of_subset_roots fun r hr => by simpa [this, b] using hr).trans a
lemma PF.but {n} {f : K → K} (h : PF n f) (h0 : ∃ r, f r ≠ 0) :
    AllBut ((n : ℝ) / Fintype.card K) fun r => f r ≠ 0 := by
  classical
  exact AllBut.of_card {r | f r = 0} (fun a => by simp) (by exact_mod_cast h.card h0)
/-- coin (r1, nu). -/
lemma PF.but2 {n m} {f g : K → K} (hf : PF n f) (hg : PF m g) (hm : m + 1 ≤ n)
    (h0 : (∃ r, f r ≠ 0) ∨ ∃ r, g r ≠ 0) :
    AllBut ((n : ℝ) / Fintype.card K) fun c : K × K => f c.1 + c.2 * g c.1 ≠ 0 := by
  classical
  have q : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (n : ℝ) / Fintype.card K = (n * Fintype.card K) / Fintype.card (K × K) := by
    rw [Fintype.card_prod]; push_cast; field_simp
  rw [e]
  by_cases h : ∃ r, g r ≠ 0
  · refine AllBut.of_card (({r | g r = 0} : Finset K) ×ˢ univ ∪ univ.image fun r => (r, - f r / g r)) ?_ ?_
    · rintro ⟨r, nu⟩ hn hz
      simp only [mem_union, mem_product, mem_filter, mem_univ, true_and, and_true, mem_image, not_or, not_exists] at hn
      apply hn.2 r
      have := hn.1
      congr 1; field_simp; linear_combination -hz
    · have a := hg.card h
      have : #(({r | g r = 0} : Finset K) ×ˢ univ ∪ univ.image fun r => (r, - f r / g r)) ≤ n * Fintype.card K := by
        refine (card_union_le _ _).trans ((add_le_add (le_of_eq (card_product _ _)) card_image_le).trans ?_)
        rw [card_univ]
        calc _ ≤ m * Fintype.card K + Fintype.card K := by gcongr
          _ = (m + 1) * Fintype.card K := by ring
          _ ≤ _ := by gcongr
      exact_mod_cast this
  · have a := hf.card (h0.resolve_right h)
    push Not at h
    refine AllBut.of_card (({r | f r = 0} : Finset K) ×ˢ univ) (by simp [h]) ?_
    rw [card_product, card_univ]; push_cast; gcongr

/-- coin 2: distinct monomials of degree ≤ dl. -/
lemma mono_but {E σ : Type*} [Fintype E] [Fintype σ] [DecidableEq σ] (mon : E → σ →₀ ℕ) (hi : Function.Injective mon) {dl : ℕ}
    (hd : ∀ e, (mon e).sum (fun _ n => n) ≤ dl) (err : E → K) (h : ∃ e, err e ≠ 0) :
    AllBut ((dl : ℝ) / Fintype.card K) fun c : σ → K => ∑ e, ((mon e).prod fun i n => c i ^ n) * err e ≠ 0 := by
  classical
  let F : MvPolynomial σ K := ∑ e, MvPolynomial.monomial (mon e) (err e)
  have F0 : F ≠ 0 := by
    obtain ⟨e, he⟩ := h
    intro z
    have := congrArg (fun p : MvPolynomial σ K => p.coeff (mon e)) z
    simp [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hi.eq_iff] at this
    exact he this
  have Fd : F.totalDegree ≤ dl := MvPolynomial.totalDegree_finsetSum_le fun e _ =>
    (MvPolynomial.totalDegree_monomial_le _ _).trans (hd e)
  let φ := Fintype.equivFin σ
  have := MvPolynomial.schwartz_zippel_totalDegree (p := MvPolynomial.rename φ F)
    (fun z => F0 (MvPolynomial.rename_injective φ φ.injective (by simpa using z))) univ
  have q : (0:ℚ≥0) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [card_univ, div_le_div_iff₀ (by positivity) q] at this
  have h2 : #{f ∈ Fintype.piFinset fun _ : Fin (Fintype.card σ) => (univ : Finset K) |
      MvPolynomial.eval f (MvPolynomial.rename φ F) = 0} * Fintype.card K ≤ dl * Fintype.card K ^ Fintype.card σ := by
    refine le_trans (by exact_mod_cast this) (Nat.mul_le_mul_right _ ((MvPolynomial.totalDegree_rename_le _ _).trans Fd))
  unfold AllBut
  have q' : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ q', Fintype.card_fun]
  norm_cast
  refine le_trans (Nat.mul_le_mul_right _ ?_) h2
  refine card_le_card_of_injOn (fun c => c ∘ φ.symm) (fun c hc => ?_) fun a _ b _ e => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, not_not] at hc
    simp only [coe_filter, Fintype.mem_piFinset, mem_univ, implies_true, true_and, Set.mem_setOf_eq,
      MvPolynomial.eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, F, map_sum,
      MvPolynomial.eval_monomial]
    simpa [mul_comm] using hc
  · funext i; simpa using congrFun e (φ i)
end AllButCoins
