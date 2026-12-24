import EscrowLeaves.GateQuotientSoundness
open Polynomial Finset Classical
set_option linter.unusedSectionVars false
namespace BinaryTwoChallenge
variable {B K F E σ α ι Λ μ : Type} [Field B] [Field K] [Field F] [Field E] [Algebra B K]
  [Algebra B F] [Algebra K F] [IsScalarTower B K F] [Algebra K E]
  [Fintype σ] [Fintype ι] [Fintype μ]

theorem tri {A A' C C' : Type*} (f : A → A') (g : A → C → C') (hf : Function.Bijective f)
    (hg : ∀ a, Function.Bijective (g a)) : Function.Bijective fun z : A × C => (f z.1, g z.1 z.2) := by
  constructor
  · rintro ⟨a, c⟩ ⟨a', c'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : a = a' := hf.1 h1
    obtain rfl : c = c' := (hg a).1 h2
    rfl
  · rintro ⟨a', c'⟩
    obtain ⟨a, rfl⟩ := hf.2 a'
    obtain ⟨c, rfl⟩ := (hg a).2 c'
    exact ⟨(a, c), rfl⟩

/-- tails -> openings -/
theorem vand {R : Type*} [Field R] {t : ℕ} (x : Fin t → R) (hx : Function.Injective x)
    (h0 : ∀ j, x j ≠ 0) (k0 : ℕ) (a : Fin t → R) :
    Function.Bijective fun (τ : Fin t → R) (j : Fin t) => a j + ∑ q : Fin t, x j ^ (k0 + q) * τ q := by
  have hu : IsUnit (Matrix.diagonal (fun j => x j ^ k0) * Matrix.vandermonde x) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h0 j))
      (Matrix.det_vandermonde_ne_zero_iff.2 hx)
  have hb : Function.Bijective (Matrix.diagonal (fun j => x j ^ k0) * Matrix.vandermonde x).mulVec :=
    ⟨Matrix.mulVec_injective_iff_isUnit.2 hu, Matrix.mulVec_surjective_iff_isUnit.2 hu⟩
  have := (Equiv.addLeft a).bijective.comp hb
  convert this using 1
  funext τ j
  simp [Matrix.mulVec, dotProduct, pow_add, Matrix.diagonal_mul, Matrix.vandermonde_apply]

/-- masks -> w-hat -/
theorem maskbij (β : Module.Basis σ B K) (b : Module.Basis μ B F) (a : σ → F) :
    Function.Bijective fun (R : μ → K) (u : σ) => a u + ∑ j, β.repr (R j) u • b j := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun w j => ∑ u, b.repr (w u - a u) j • β u, fun R => ?_, fun w => ?_⟩
  · funext j
    simp [Finsupp.single_apply]
  · funext u
    simp only [Module.Basis.repr_sum_self, Module.Basis.sum_repr]
    ring

namespace IOP
variable (I : IOP B K F σ α ι Λ)

noncomputable def row (s : ι → ℕ → K) (i : ι) : K[X] := ∑ p ∈ range I.k, monomial p (s i p)
/-- honest second message -/
noncomputable def hmsg (s : ι → ℕ → K) (M : E[X]) (r : F) (θ : E) (c : ι → E) (cM : E) :
    Msg K F E σ ι :=
  ⟨fun p u => aeval r (I.W s p u), fun p => aeval r (I.Q s p),
   ∑ i, (I.mu θ i + C (c i) * X ^ I.P) * (I.row s i).map (algebraMap K E) + C cM * M, I.row s⟩

theorem row_eval (s : ι → ℕ → K) (i : ι) (x : K) :
    (I.row s i).eval x = ∑ p ∈ range I.k, x ^ p * s i p := by
  simp [row, eval_finsetSum, mul_comm]

theorem complete (hP : 0 < I.P) (hPk : I.P ≤ I.k) (s : ι → ℕ → K) (hg : ∀ p, I.gatePoly s p = 0)
    (hl : I.Glue s) (hd : ∀ i, I.disc i → (I.row s i).natDegree < I.P)
    (M : E[X]) (hM : M.natDegree < I.k + I.P) (hM0 : M.coeff (I.P - 1) = 0)
    (r : F) (hr : aeval r I.Z ≠ 0) (θ : E) (c : ι → E) (cM : E) :
    I.msgFormOK θ (I.hmsg s M r θ c cM) ∧ ∀ x, I.Checks r θ c cM (I.hmsg s M r θ c cM)
      (fun i x => (I.row s i).eval x) (fun x => M.eval (algebraMap K E x)) x := by
  have rd : ∀ i, (I.row s i).natDegree < I.k := fun i =>
    nd_sum _ _ _ (by omega) fun p hp => (natDegree_monomial_le _).trans_lt (mem_range.1 hp)
  refine ⟨⟨?_, hd, ?_⟩, fun x => ⟨?_, ?_, ?_, fun _ _ => rfl⟩⟩
  · refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ((natDegree_C_mul_le _ _).trans_lt hM))
    refine nd_sum _ _ _ (by omega) fun i _ => natDegree_mul_le.trans_lt ?_
    have h1 : ((I.row s i).map (algebraMap K E)).natDegree < I.k := natDegree_map_le.trans_lt (rd i)
    have h2 : (I.mu θ i + C (c i) * X ^ I.P).natDegree ≤ I.P :=
      (natDegree_add_le _ _).trans (max_le (I.mu_deg hP θ i).le (natDegree_C_mul_X_pow_le _ _))
    omega
  · have e := I.glue_sum θ s
    rw [sum_eq_zero (s := range I.Ng) (fun ρ h => by rw [hl ρ (mem_range.1 h)]; simp), sub_eq_zero] at e
    rw [← e]
    simp only [hmsg, coeff_add, finsetSum_coeff, coeff_C_mul, hM0, mul_zero, add_zero, add_mul, mul_assoc]
    refine sum_congr rfl fun i _ => ?_
    have := I.mu_coeff θ i ((I.row s i).map (algebraMap K E)) 0
    rw [add_zero] at this
    rw [this, coeff_X_pow_mul', ite_eq_right (by omega), mul_zero, add_zero]
    refine sum_congr rfl fun p hp => ?_
    have : p < I.k := by have := mem_range.1 hp; omega
    simp [row, finsetSum_coeff, coeff_monomial, this]
  · intro a
    have := fun p => (I.wireCheck_iff (fun i => s i p) (fun i => aeval r (I.Lam i)) _).2
      (fun u => I.aeval_W s r p u) a
    simp only [hmsg, this, row_eval]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring
  · have hq : ∀ p, I.qhat r (I.hmsg s M r θ c cM) p = aeval r (I.Q s p) := by
      intro p
      unfold qhat
      split_ifs with h
      · have := congrArg (aeval r) (hg ⟨p, h⟩)
        rw [gatePoly, map_sub, map_mul, MvPolynomial.comp_aeval_apply, map_zero, sub_eq_zero] at this
        rw [div_eq_iff hr, mul_comm]
        exact (congrArg (fun f => MvPolynomial.aeval f (I.Φ ⟨p, h⟩))
          (funext fun i => i.casesOn (fun _ => rfl) fun _ => rfl)).trans this
      · rfl
    simp only [quotientCheck, hq, row_eval, Q, map_sum, map_mul, map_pow, aeval_C, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring
  · simp only [hmsg, comb, u0, eval_add, eval_mul, eval_finsetSum, eval_C, eval_pow, eval_X,
      eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, map_mul, map_pow, add_mul,
      sum_add_distrib, mul_assoc]

/-- everything the verifier sees -/
def View {t : ℕ} (x : Fin t → K) (m : Msg K F E σ ι) (U : ι → K → K) (UM : K → E) :=
  (fun (p : Fin I.k) u => m.w p u, fun q : Fin t => m.q (I.k0 + q), m.g,
   fun i : {i // I.disc i} => m.v i, fun i j => U i (x j), fun j => UM (x j))

/-- The view holds all that the verifier reads: its checks depend on the view alone. -/
theorem view_checks {t : ℕ} (hk : I.k = I.k0 + t) (x : Fin t → K) (r : F) (θ : E) (c : ι → E) (cM : E)
    (m m' : Msg K F E σ ι) (U U' : ι → K → K) (UM UM' : K → E) (h : I.View x m U UM = I.View x m' U' UM')
    (f : I.msgFormOK θ m) (j) (hc : I.Checks r θ c cM m U UM (x j)) :
    I.msgFormOK θ m' ∧ I.Checks r θ c cM m' U' UM' (x j) := by
  simp only [View, Prod.mk.injEq] at h
  obtain ⟨hw, hq, hg, hv, hU, hM⟩ := h
  have ew : ∀ p < I.k, m.w p = m'.w p := fun p hp => congrFun hw ⟨p, hp⟩
  have ev : ∀ i, I.disc i → m.v i = m'.v i := fun i hi => congrFun hv ⟨i, hi⟩
  have eU : ∀ i, U i (x j) = U' i (x j) := fun i => congrFun (congrFun hU i) j
  have eq : ∀ p < I.k, I.qhat r m p = I.qhat r m' p := fun p hp => by
    unfold qhat; split_ifs with h0
    · rw [show (fun v : Fin I.k0 × σ => m.w v.1 v.2) = fun v => m'.w v.1 v.2 from
        funext fun v => by rw [ew _ (by have := v.1.2; omega)]]
    · simpa [show I.k0 + (p - I.k0) = p by omega] using congrFun hq ⟨p - I.k0, by omega⟩
  refine ⟨⟨hg ▸ f.1, fun i hi => ev i hi ▸ f.2.1 i hi, hg ▸ f.2.2⟩, fun a => ?_, ?_, ?_,
    fun i hi => ev i hi ▸ eU i ▸ hc.2.2.2 i hi⟩
  · simp only [← eU]
    exact (sum_congr rfl fun p hp => by rw [ew p (mem_range.1 hp)]).symm.trans (hc.1 a)
  · simp only [quotientCheck, ← eU]
    exact (sum_congr rfl fun p hp => by rw [eq p (mem_range.1 hp)]).symm.trans hc.2.1
  · rw [← hg, hc.2.2.1]; simp only [comb, u0, eU, congrFun hM j]

theorem tails_eq {R : Type*} [Field R] {t : ℕ} (x : Fin t → R) (hx : Function.Injective x)
    (h0 : ∀ j, x j ≠ 0) (k0 : ℕ) (a a' : ℕ → R) (hl : ∀ p < k0, a p = a' p)
    (h : ∀ j, ∑ p ∈ range (k0 + t), x j ^ p * a p = ∑ p ∈ range (k0 + t), x j ^ p * a' p) :
    ∀ p < k0 + t, a p = a' p := by
  have := (vand x hx h0 k0 fun j => ∑ p ∈ range k0, x j ^ p * a p).1
    (a₁ := fun q => a (k0 + q)) (a₂ := fun q => a' (k0 + q)) (by
      funext j
      have := h j
      rw [sum_range_add, sum_range_add, sum_range (fun q => x j ^ (k0 + q) * a (k0 + q)),
        sum_range (fun q => x j ^ (k0 + q) * a' (k0 + q))] at this
      simp only [this]
      congr 1
      exact sum_congr rfl fun p hp => by rw [hl p (mem_range.1 hp)])
  intro p hp
  by_cases hk : p < k0
  · exact hl p hk
  · have h2 := congrFun this ⟨p - k0, by omega⟩
    have e : k0 + (p - k0) = p := by omega
    simpa [e] using h2

/-- the rest of an accepted view is a function of its free part -/
theorem determined {t : ℕ} (hk : I.k = I.k0 + t) (x : Fin t → K) (hx : Function.Injective x)
    (h0 : ∀ j, x j ≠ 0) (r : F) (θ : E) (c : ι → E) (cM : E) (hcM : cM ≠ 0)
    (m m' : Msg K F E σ ι) (U U' : ι → K → K) (UM UM' : K → E)
    (h : ∀ j, I.Checks r θ c cM m U UM (x j)) (h' : ∀ j, I.Checks r θ c cM m' U' UM' (x j))
    (ew : ∀ p < I.k0, m.w p = m'.w p) (eU : ∀ i, ¬ I.disc i → ∀ j, U i (x j) = U' i (x j))
    (eg : m.g = m'.g) (ev : ∀ i, I.disc i → m.v i = m'.v i) :
    I.View x m U UM = I.View x m' U' UM' := by
  have eU' : ∀ i j, U i (x j) = U' i (x j) := by
    intro i j
    by_cases hd : I.disc i
    · rw [(h j).2.2.2 i hd, (h' j).2.2.2 i hd, ev i hd]
    · exact eU i hd j
  simp only [View, Prod.mk.injEq]
  refine ⟨?_, ?_, eg, funext fun i => ev i i.2, funext fun i => funext (eU' i), ?_⟩
  · funext p u
    refine I.ε.ext_elem fun a => ?_
    have := tails_eq x hx h0 I.k0 (fun p => ∑ u, I.β u * algebraMap B K (I.ε.repr (m.w p u) a))
      (fun p => ∑ u, I.β u * algebraMap B K (I.ε.repr (m'.w p u) a))
      (fun p hp => by rw [ew p hp])
      (fun j => by rw [← hk, (h j).1 a, (h' j).1 a]; simp only [eU']) p (by omega)
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    simp only [← mul_sub, ← map_sub] at this
    exact sub_eq_zero.1 ((batch I.β _).1 this u)
  · funext q
    have := tails_eq (fun j => algebraMap K F (x j)) ((algebraMap K F).injective.comp hx)
      (fun j => by simpa using h0 j) I.k0 (I.qhat r m) (I.qhat r m')
      (fun p hp => by
        have e : (fun v : Fin I.k0 × σ => m.w v.1 v.2) = fun v => m'.w v.1 v.2 :=
          funext fun v => by rw [ew _ v.1.2]
        simp only [qhat, hp, dite_true, e])
      (fun j => by rw [← hk]; exact (h j).2.1.trans ((by simp only [eU'] : _ = _).trans (h' j).2.1.symm))
      (I.k0 + q) (by omega)
    simpa [qhat] using this
  · funext j
    have := (h j).2.2.1.symm.trans (eg ▸ (h' j).2.2.1)
    simp only [comb, u0, eU', add_right_inj] at this
    exact mul_left_cancel₀ hcM this

/-- symbols from the low part and the tails (disclosed rows have none) -/
noncomputable def syms {t : ℕ} (lo : ι → Fin I.k0 → K) (τ : {i // ¬ I.disc i} → Fin t → K)
    (i : ι) (p : ℕ) : K :=
  if h : p < I.k0 then lo i ⟨p, h⟩ else
    if h' : ¬ I.disc i ∧ p - I.k0 < t then τ ⟨i, h'.1⟩ ⟨p - I.k0, h'.2⟩ else 0

/-- an honest prover for one witness: low parts of all rows as a function of the mask coins -/
structure Honest (mask : μ → ι) (t : ℕ) (v : ι → K[X]) where
  low : (Fin I.k0 → μ → K) → ι → Fin I.k0 → K
  hmask : ∀ R j p, low R (mask j) p = R p j
  hfix : ∀ i, i ∉ Set.range mask → I.Lam i = 0 ∨ ∀ R R', low R i = low R' i
  gate : ∀ R (τ : _ → Fin t → K) p, I.gatePoly (I.syms (low R) τ) p = 0
  glue : ∀ R (τ : _ → Fin t → K), I.Glue (I.syms (low R) τ)
  hv : ∀ R (τ : _ → Fin t → K) i, I.disc i → I.row (I.syms (low R) τ) i = v i

abbrev Aff (a : E) := {M : E[X] // M.natDegree < I.k + I.P ∧ M.coeff (I.P - 1) = a}
abbrev Coins (E μ : Type) [Field E] (t : ℕ) :=
  ((Fin I.k0 → μ → K) × ({i // ¬ I.disc i} → Fin t → K)) × I.Aff (0 : E)

variable {I} {mask : μ → ι} {t : ℕ} {v : ι → K[X]}
noncomputable def Honest.view (H : I.Honest mask t v) (x : Fin t → K) (r : F) (θ : E) (c : ι → E)
    (cM : E) (z : I.Coins E μ t) :=
  I.View x (I.hmsg (I.syms (H.low z.1.1) z.1.2) z.2.1 r θ c cM)
    (fun i x => (I.row (I.syms (H.low z.1.1) z.1.2) i).eval x) (fun x => z.2.1.eval (algebraMap K E x))

/-- Equal view laws, first half: coins -> (w-hat below k0, openings, g with msgFormOK) is a bijection -/
theorem Honest.free (H : I.Honest mask t v) (hm : Function.Injective mask) (hP : 0 < I.P)
    (hPk : I.P ≤ I.k) (hk : I.k = I.k0 + t) (hvd : ∀ i, I.disc i → (v i).natDegree < I.P)
    (x : Fin t → K) (hx : Function.Injective x) (h0 : ∀ j, x j ≠ 0) (r : F) (hr : aeval r I.Z ≠ 0)
    (b : Module.Basis μ B F) (hb : ∀ j, b j = aeval r (I.Lam (mask j)))
    (θ : E) (c : ι → E) (cM : E) (hcM : cM ≠ 0) :
    ∃ e : I.Coins E μ t ≃ ((Fin I.k0 → σ → F) × ({i // ¬ I.disc i} → Fin t → K)) × I.Aff (I.y θ),
      ∀ z, (∀ p u, (e z).1.1 p u = aeval r (I.W (I.syms (H.low z.1.1) z.1.2) p u)) ∧
        (∀ i j, (e z).1.2 i j = (I.row (I.syms (H.low z.1.1) z.1.2) i).eval (x j)) ∧
        (e z).2.1 = (I.hmsg (I.syms (H.low z.1.1) z.1.2) z.2.1 r θ c cM).g := by
  have cp := fun R (τ : {i // ¬ I.disc i} → Fin t → K) (M : I.Aff (0 : E)) =>
    (I.complete hP hPk _ (H.gate R τ) (H.glue R τ) (fun i hi => by rw [H.hv R τ i hi]; exact hvd i hi)
      M.1 M.2.1 M.2.2 r hr θ c cM).1
  let a1 : Fin I.k0 → σ → F := fun p u =>
    ∑ i ∈ (univ.image mask)ᶜ, I.β.repr (H.low 0 i p) u • aeval r (I.Lam i)
  have b1 := Function.Bijective.piMap fun p : Fin I.k0 => maskbij I.β b (a1 p)
  have b2 := fun R : Fin I.k0 → μ → K => Function.Bijective.piMap fun i : {i // ¬ I.disc i} =>
    vand x hx h0 I.k0 fun j => ∑ p : Fin I.k0, x j ^ (p : ℕ) * H.low R i p
  let f3 : (Fin I.k0 → μ → K) × ({i // ¬ I.disc i} → Fin t → K) → I.Aff (0 : E) → I.Aff (I.y θ) :=
    fun z M => ⟨_, (cp z.1 z.2 M).1, (cp z.1 z.2 M).2.2⟩
  have b3 : ∀ z, Function.Bijective (f3 z) := by
    intro z
    have hC : (C cM : E[X]) ≠ 0 := by simpa using hcM
    constructor
    · intro M M' h
      have := congrArg Subtype.val h
      simp only [f3, hmsg, add_right_inj] at this
      exact Subtype.ext (mul_left_cancel₀ hC this)
    · intro g
      let g0 := f3 z ⟨0, by simp; omega, by simp⟩
      refine ⟨⟨C cM⁻¹ * (g.1 - g0.1), ?_, ?_⟩, Subtype.ext ?_⟩
      · exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_sub_le _ _).trans_lt (max_lt g.2.1 g0.2.1))
      · rw [coeff_C_mul, coeff_sub, g.2.2, g0.2.2]; simp
      · simp only [f3, g0, hmsg]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hcM]; simp
  refine ⟨Equiv.ofBijective _ (tri _ f3 (tri _ _ b1 b2) b3), fun z => ⟨fun p u => ?_, fun i j => ?_, rfl⟩⟩
  · rw [aeval_W, ← sum_compl_add_sum (univ.image mask), sum_image hm.injOn]
    simp only [Equiv.ofBijective_apply, Pi.map_apply, syms, p.2, dite_true, Fin.eta, H.hmask, hb, a1]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rcases H.hfix i (by simpa using hi) with h | h
    · simp [h]
    · rw [h 0 z.1.1]
  · rw [row_eval, hk, sum_range_add, sum_range, sum_range]
    simp [syms, i.2]

/-- Equal view laws (with disclosed rows): for two witnesses of one public input the views have the same law -/
theorem equal_views (H H' : I.Honest mask t v) (hm : Function.Injective mask) (hP : 0 < I.P)
    (hPk : I.P ≤ I.k) (hk : I.k = I.k0 + t) (hvd : ∀ i, I.disc i → (v i).natDegree < I.P)
    (x : Fin t → K) (hx : Function.Injective x) (h0 : ∀ j, x j ≠ 0) (r : F) (hr : aeval r I.Z ≠ 0)
    (b : Module.Basis μ B F) (hb : ∀ j, b j = aeval r (I.Lam (mask j)))
    (θ : E) (c : ι → E) (cM : E) (hcM : cM ≠ 0) :
    ∃ e : I.Coins E μ t ≃ I.Coins E μ t, ∀ z, H.view x r θ c cM z = H'.view x r θ c cM (e z) := by
  obtain ⟨e, he⟩ := H.free hm hP hPk hk hvd x hx h0 r hr b hb θ c cM hcM
  obtain ⟨e', he'⟩ := H'.free hm hP hPk hk hvd x hx h0 r hr b hb θ c cM hcM
  refine ⟨e.trans e'.symm, fun z => ?_⟩
  have h1 := he z
  have h2 := he' (e'.symm (e z))
  rw [Equiv.apply_symm_apply] at h2
  have cp := fun (H : I.Honest mask t v) (z : I.Coins E μ t) =>
    (I.complete hP hPk _ (H.gate z.1.1 z.1.2) (H.glue z.1.1 z.1.2)
      (fun i hi => by rw [H.hv _ _ i hi]; exact hvd i hi) z.2.1 z.2.2.1 z.2.2.2 r hr θ c cM).2
  refine I.determined hk x hx h0 r θ c cM hcM _ _ _ _ _ _ (fun j => cp H z _) (fun j => cp H' _ _)
    (fun p hp => funext fun u => (h1.1 ⟨p, hp⟩ u).symm.trans (h2.1 ⟨p, hp⟩ u))
    (fun i hi j => (h1.2.1 ⟨i, hi⟩ j).symm.trans (h2.2.1 ⟨i, hi⟩ j))
    (h1.2.2.symm.trans h2.2.2) fun i hi => (H.hv _ _ i hi).trans (H'.hv _ _ i hi).symm

end IOP
end BinaryTwoChallenge
#print axioms BinaryTwoChallenge.IOP.complete
#print axioms BinaryTwoChallenge.IOP.view_checks
#print axioms BinaryTwoChallenge.IOP.determined
#print axioms BinaryTwoChallenge.IOP.Honest.free
#print axioms BinaryTwoChallenge.IOP.equal_views
