import LowDegreePcd.SystematicFamilies
/-! Polynomial and linear codes are instances of the abstract oracle f : Φ →ₗ[F] Y, Φ = V*. -/
namespace LowDegreeOracle
open Module MvPolynomial
noncomputable section
variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- n words of V (vector output) are the same as a linear map V* → F^n -/
def orc (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ι : Type*) :
    (ι → V) ≃ₗ[F] (Dual F V →ₗ[F] (ι → F)) where
  toFun v := LinearMap.pi fun k => Dual.eval F V (v k)
  invFun f := fun k => (evalEquiv F V).symm ((LinearMap.proj k).comp f)
  map_add' := by intro a b; ext φ k; simp
  map_smul' := by intro a b; ext φ k; simp
  left_inv := by
    intro v; funext k
    rw [LinearEquiv.symm_apply_eq]; ext φ; simp
  right_inv := by
    intro f; ext φ k
    simp

@[simp] theorem orc_apply [FiniteDimensional F V] {ι : Type*} (v : ι → V) (φ : Dual F V) (k : ι) :
    orc F V ι v φ k = φ (v k) := rfl

section sys
variable {W W' Φ : Type*} [AddCommGroup Φ] [Module F Φ]

theorem Sys.mono {e : W → Φ} {K K' : ℕ} (h : Sys F e K) (hK : K' ≤ K) : Sys F e K' :=
  fun l hl => h l (hl.trans hK)

theorem Sys.comp {e : W → Φ} {K : ℕ} (h : Sys F e K) (i : W' → W) (hi : Function.Injective i) :
    Sys F (e ∘ i) K := by
  classical
  intro l hl h0
  apply Finsupp.mapDomain_injective hi
  rw [Finsupp.mapDomain_zero]
  apply h
  · exact (Finset.card_le_card Finsupp.mapDomain_support).trans (Finset.card_image_le.trans hl)
  · rw [Finsupp.linearCombination_mapDomain]; exact h0

theorem lc_apply (e : W → Dual F V) (l : W →₀ F) (v : V) :
    Finsupp.linearCombination F e l v = ∑ w ∈ l.support, l w * e w v := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]; rfl

theorem sys_of_delta (e : W → Dual F V)
    (h : ∀ w, ∃ v, e w v = 1 ∧ ∀ w', w' ≠ w → e w' v = 0) (K : ℕ) : Sys F e K := by
  intro l _ h0
  ext w
  obtain ⟨v, h1, h2⟩ := h w
  have := lc_apply e l v
  rw [h0, Finset.sum_eq_single w (fun w' _ hw => by simp [h2 w' hw])
    (fun hw => by simp [Finsupp.notMem_support_iff.1 hw]), h1] at this
  simpa using this.symm

end sys

section cube
variable {σ : Type*}
/-- a cube point in any algebra -/
def pt (A : Type*) [Zero A] [One A] (w : σ → Bool) : σ → A := fun i => if w i then 1 else 0

/-- evaluation at x of polynomials in a subspace P -/
def pev (P : Submodule F (MvPolynomial σ F)) (x : σ → F) : Dual F P :=
  (aeval x).toLinearMap.comp P.subtype
@[simp] theorem pev_apply (P : Submodule F (MvPolynomial σ F)) (x : σ → F) (p : P) :
    pev P x p = eval x p.1 := by simp [pev, aeval_eq_eval]

def lit (F : Type*) [Field F] (i : σ) (b : Bool) : MvPolynomial σ F := if b then X i else 1 - X i
theorem eval_lit (i : σ) (b : Bool) (w : σ → Bool) :
    eval (pt F w) (lit F i b) = if w i = b then 1 else 0 := by
  cases b <;> cases h : w i <;> simp [lit, pt, h]
theorem td_lit (i : σ) (b : Bool) : (lit F i b).totalDegree ≤ 1 := by
  cases b
  · simp only [lit, Bool.false_eq_true, ite_false]
    exact (totalDegree_sub _ _).trans (by simp)
  · simp [lit]
theorem dg_lit [DecidableEq σ] (i j : σ) (b : Bool) : degreeOf j (lit F i b) ≤ if j = i then 1 else 0 := by
  cases b
  · simp only [lit, Bool.false_eq_true, ite_false]
    exact (degreeOf_sub_le _ _ _).trans (by simp [degreeOf_X])
  · simp [lit, degreeOf_X]

def eqp (F : Type*) [Field F] [Fintype σ] (w : σ → Bool) : MvPolynomial σ F := ∏ i, lit F i (w i)
theorem eval_eqp [Fintype σ] [DecidableEq σ] (w w' : σ → Bool) :
    eval (pt F w') (eqp F w) = if w' = w then 1 else 0 := by
  simp only [eqp, map_prod, eval_lit]
  rw [Finset.prod_ite_zero]; simp [funext_iff]
theorem td_eqp [Fintype σ] (w : σ → Bool) : (eqp F w).totalDegree ≤ Fintype.card σ :=
  (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_sum fun i _ => td_lit i _).trans (by simp)
theorem eqp_mem [Fintype σ] (w : σ → Bool) {d : ℕ} (hd : 1 ≤ d) : eqp F w ∈ restrictDegree σ F d := by
  classical
  rw [mem_restrictDegree]
  intro s hs j
  refine degreeOf_le_iff.1 (?_ : degreeOf j _ ≤ d) s hs
  refine (degreeOf_prod_le _ _ _).trans <| (Finset.sum_le_sum fun i _ => dg_lit i j _).trans ?_
  simpa using hd

theorem sys_of_eqp [Fintype σ] (P : Submodule F (MvPolynomial σ F)) (h : ∀ w, eqp F w ∈ P) (K : ℕ) :
    Sys F (fun w : σ → Bool => pev P (pt F w)) K := by
  classical
  exact sys_of_delta _ (fun w => ⟨⟨_, h w⟩, by simp [eval_eqp], fun w' hw => by simp [eval_eqp, hw]⟩) K

/-- the LDROM, as polynomials: individual degree d ≥ 1 -/
theorem sys_indiv [Fintype σ] {d : ℕ} (hd : 1 ≤ d) (K : ℕ) :
    Sys F (fun w : σ → Bool => pev (restrictDegree σ F d) (pt F w)) K :=
  sys_of_eqp _ (fun w => eqp_mem w hd) K

/-- total degree D ≥ m -/
theorem sys_total_full [Fintype σ] {D : ℕ} (hD : Fintype.card σ ≤ D) (K : ℕ) :
    Sys F (fun w : σ → Bool => pev (restrictTotalDegree σ F D) (pt F w)) K :=
  sys_of_eqp _ (fun w => (mem_restrictTotalDegree _ _ _).2 ((td_eqp w).trans hD)) K

theorem rm_dual (l : (σ → Bool) → F) : ∀ (D : ℕ) (s : Finset (σ → Bool)), s.Nonempty →
    (∀ w ∈ s, l w ≠ 0) → s.card < 2 ^ (D + 1) →
    ∃ p : MvPolynomial σ F, p.totalDegree ≤ D ∧ ∑ w ∈ s, l w * eval (pt F w) p ≠ 0 := by
  classical
  have one : ∀ (D : ℕ) (s : Finset (σ → Bool)), s.Nonempty → (∀ w ∈ s, l w ≠ 0) → s.card ≤ 1 →
      ∃ p : MvPolynomial σ F, p.totalDegree ≤ D ∧ ∑ w ∈ s, l w * eval (pt F w) p ≠ 0 := by
    intro D s hs hl hc
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hc hs.card_pos)
    exact ⟨1, by simp, by simpa using hl⟩
  intro D
  induction D with
  | zero => intro s hs hl hc; exact one 0 s hs hl (by omega)
  | succ D ih =>
    intro s hs hl hc
    by_cases h1 : s.card ≤ 1
    · exact one _ s hs hl h1
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 h1)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    have hsum := Finset.card_filter_add_card_filter_not (s := s) (fun w => w i = a i)
    have : ∃ c : Bool, (s.filter fun w => w i = c).Nonempty ∧ (s.filter fun w => w i = c).card < 2 ^ (D + 1) := by
      by_cases h : (s.filter fun w => w i = a i).card < 2 ^ (D + 1)
      · exact ⟨a i, ⟨a, by simp [ha]⟩, h⟩
      · refine ⟨b i, ⟨b, by simp [hb]⟩, ?_⟩
        have e : (s.filter fun w => w i = b i) = s.filter fun w => ¬ w i = a i := by
          refine Finset.filter_congr fun w _ => ?_
          revert hi; cases a i <;> cases b i <;> cases w i <;> simp
        rw [e]; rw [pow_succ] at hc; omega
    obtain ⟨c, hn, hc'⟩ := this
    obtain ⟨p, hp, h0⟩ := ih _ hn (fun w hw => hl w (Finset.mem_filter.1 hw).1) hc'
    refine ⟨lit F i c * p, (totalDegree_mul _ _).trans (by have := td_lit (F := F) i c; omega), ?_⟩
    rw [Finset.sum_filter] at h0
    convert h0 using 2 with w
    rw [map_mul, eval_lit]; split_ifs <;> simp

/-- total degree D, any field, any number of variables: dual distance 2^(D+1) -/
theorem sys_total (D : ℕ) :
    Sys F (fun w : σ → Bool => pev (restrictTotalDegree σ F D) (pt F w)) (2 ^ (D + 1) - 1) := by
  intro l hl h0
  by_contra hne
  have hp : 0 < 2 ^ (D + 1) := by positivity
  obtain ⟨p, hp, h⟩ := rm_dual l D l.support (Finsupp.support_nonempty_iff.2 hne)
    (fun w hw => Finsupp.mem_support_iff.1 hw) (by omega)
  have := lc_apply (fun w : σ → Bool => pev (restrictTotalDegree σ F D) (pt F w)) l
    ⟨p, (mem_restrictTotalDegree _ _ _).2 hp⟩
  rw [h0] at this
  exact h (by simpa using this.symm)

theorem td_of_indiv [Fintype σ] {d : ℕ} (p : MvPolynomial σ F) (hp : p ∈ restrictDegree σ F d) :
    p.totalDegree ≤ Fintype.card σ * d := by
  rw [mem_restrictDegree] at hp
  refine Finset.sup_le fun s hs => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact (Finset.sum_le_sum fun i _ => hp s hs i).trans (by simp)
end cube

section probe
variable {M : Type*} [AddCommGroup M] [Module F M]
/-- the functionals that read L v -/
def probe (L : V →ₗ[F] M) : Submodule F (Dual F V) := LinearMap.range L.dualMap

theorem probe_finrank (L : V →ₗ[F] M) (N : Submodule F M) [FiniteDimensional F N]
    (h : ∀ v, L v ∈ N) : finrank F (probe L) ≤ finrank F N := by
  rw [probe, LinearMap.finrank_range_dualMap_eq_finrank_range]
  exact Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; exact h v)

theorem probe_agree_iff [FiniteDimensional F V] {ι : Type*} (L : V →ₗ[F] M) (v v' : ι → V) :
    (∀ φ ∈ probe L, orc F V ι v φ = orc F V ι v' φ) ↔ ∀ k, L (v k) = L (v' k) := by
  constructor
  · intro h k
    rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff F]
    intro lam
    have := congrFun (h _ ⟨lam, rfl⟩) k
    simpa [sub_eq_zero] using this
  · rintro h _ ⟨lam, rfl⟩
    funext k; simp [h k]

variable {σ : Type*} (P : Submodule F (MvPolynomial σ F))
/-- a query at a point of a commutative F-algebra A -/
def qry {A : Type*} [CommRing A] [Algebra F A] (z : σ → A) : Submodule F (Dual F P) :=
  probe ((aeval z).toLinearMap.comp P.subtype)

theorem qry_finrank {A : Type*} [CommRing A] [Algebra F A] [FiniteDimensional F A] (z : σ → A) :
    finrank F (qry P z) ≤ finrank F A :=
  (probe_finrank _ ⊤ fun _ => trivial).trans (finrank_top F A).le

theorem qry_agree_iff [FiniteDimensional F P] {A ι : Type*} [CommRing A] [Algebra F A] (z : σ → A)
    (v v' : ι → P) : (∀ φ ∈ qry P z, orc F P ι v φ = orc F P ι v' φ) ↔
      ∀ k, aeval z (v k).1 = aeval z (v' k).1 := probe_agree_iff _ v v'

variable {K : Type*} [Field K] [Algebra F K]
theorem curve_deg {D e : ℕ} (p : MvPolynomial σ F) (hp : p.totalDegree ≤ D) (γ : σ → Polynomial K)
    (hγ : ∀ i, (γ i).natDegree ≤ e) : (aeval γ p).natDegree ≤ D * e := by
  rw [← aeval_map_algebraMap K]
  refine aeval_natDegree_le _ (le_trans ?_ hp) γ hγ
  exact Finset.sup_mono (support_map_subset _ _)

theorem curve_eval (p : MvPolynomial σ F) (γ : σ → Polynomial K) (b : K) :
    (aeval γ p).eval b = aeval (fun i => (γ i).eval b) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem poly_probe_finrank [FiniteDimensional F K] (L : V →ₗ[F] Polynomial K) (n : ℕ)
    (h : ∀ v, (L v).natDegree ≤ n) : finrank F (probe L) ≤ finrank F K * (n + 1) := by
  let N := (Polynomial.degreeLT K (n + 1)).restrictScalars F
  let E : N ≃ₗ[F] (Fin (n + 1) → K) := (Polynomial.degreeLTEquiv K (n + 1)).restrictScalars F
  have : FiniteDimensional F N := E.symm.finiteDimensional
  refine (probe_finrank L N fun v => ?_).trans ?_
  · show L v ∈ Polynomial.degreeLT K (n + 1)
    rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE]
    exact Polynomial.degree_le_of_natDegree_le (h v)
  · rw [E.finrank_eq, finrank_pi_fintype]; simp [mul_comm]

/-- one curve: it is a query at a point of the algebra K[X] -/
theorem curve_finrank [FiniteDimensional F K] {D e : ℕ} (hP : ∀ p ∈ P, p.totalDegree ≤ D)
    (γ : σ → Polynomial K) (hγ : ∀ i, (γ i).natDegree ≤ e) :
    finrank F (qry P γ) ≤ finrank F K * (D * e + 1) :=
  poly_probe_finrank _ _ fun p => curve_deg _ (hP _ p.2) _ hγ
end probe
end
end LowDegreeOracle
#print axioms LowDegreeOracle.orc
#print axioms LowDegreeOracle.Sys.comp
#print axioms LowDegreeOracle.sys_indiv
#print axioms LowDegreeOracle.sys_total
#print axioms LowDegreeOracle.sys_total_full
#print axioms LowDegreeOracle.qry_finrank
#print axioms LowDegreeOracle.qry_agree_iff
#print axioms LowDegreeOracle.curve_finrank
