import LowDegreePcd.OneCurveGate
/-! The hypotheses of Gate and Rows are met by Lagrange curves and power weights; packing by a basis. -/
namespace LowDegreeOracle
open Finset Classical Module
open Polynomial (C natDegree)
open MvPolynomial (aeval)
noncomputable section
variable {K : Type*} [Field K]

theorem interp_deg {ι : Type*} [DecidableEq ι] (s : Finset ι) (v r : ι → K) (h : Set.InjOn v s) :
    (Lagrange.interpolate s v r).natDegree ≤ s.card - 1 :=
  Polynomial.natDegree_le_iff_degree_le.2 (Lagrange.degree_interpolate_le r h)

theorem pow_gen {ι : Type*} [Fintype ι] (idx : ι → ℕ) (hi : Function.Injective idx) (n : ℕ)
    (hn : ∀ i, idx i ≤ n) (R : Finset K) (E : ι → K) (hE : E ≠ 0) :
    (univ.filter fun c : R => ∑ i, c.1 ^ idx i * E i = 0).card ≤ n := by
  let p : Polynomial K := ∑ i, Polynomial.monomial (idx i) (E i)
  have hp : p ≠ 0 := fun e => hE (funext fun i => by
    have := congrArg (fun p : Polynomial K => p.coeff (idx i)) e
    simpa [p, Polynomial.coeff_monomial, hi.eq_iff] using this)
  refine le_trans (card_le_card_of_injOn Subtype.val (fun c hc => ?_) Subtype.val_injective.injOn)
    (roots_card p hp (d := n) ?_ R)
  · have := (mem_filter.1 (mem_coe.1 hc)).2
    simp only [coe_filter, Set.mem_ofPred_eq, p, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    exact ⟨c.2, by simpa only [mul_comm] using this⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_monomial_le _).trans (hn i)

variable {σ J G N A Mk : Type*} [Fintype J] [Fintype G] [Fintype A] [Fintype N] [Fintype Mk]

/-- weights c^idx on the used entries, Lagrange weight polynomials on S2; Mk = mask nodes -/
def Gate.std (b : N → K) (n : (G ⊕ A) ⊕ Mk → K) (hn : Function.Injective n) (S2 : Finset K)
    (hS : ∀ r, n (.inl r) ∈ S2) (used : G ⊕ A → J → Prop) (idx : (G ⊕ A) × J → ℕ)
    (hi : Function.Injective idx) (N0 : ℕ) (h0 : ∀ i, idx i ≤ N0) (R : Finset K) : Gate K J G N A R where
  e1 := Fintype.card N - 1
  e2 := Fintype.card G + Fintype.card A + Fintype.card Mk - 1
  eW := S2.card - 1
  N0 := N0
  b := b
  n2 r := n (.inl r)
  n2_inj := hn.comp Sum.inl_injective
  S2 := S2
  n2_mem := hS
  used := used
  w c r j := if used r j then c.1 ^ idx (r, j) else 0
  w_off c r j h := if_neg h
  gen E := by
    rintro ⟨r, j, u, hE⟩
    convert pow_gen idx hi N0 h0 R (fun i => if used i.1 i.2 then E i.1 i.2 else 0)
      (fun e => hE (by simpa [u] using congrFun e (r, j))) using 4 with c
    rw [Fintype.sum_prod_type]; simp
  W c j := Lagrange.interpolate S2 id fun s =>
    ∑ r, if n (.inl r) = s then (if used r j then c.1 ^ idx (r, j) else 0) else 0
  W_deg c j := interp_deg _ _ _ Function.injective_id.injOn
  W_on c j r := by
    have := Lagrange.eval_interpolate_at_node (v := id) (fun s =>
      ∑ r, if n (.inl r) = s then (if used r j then c.1 ^ idx (r, j) else 0) else 0)
      Function.injective_id.injOn (hS r)
    rw [id] at this; rw [this]; simp [hn.eq_iff]
  W_off c j s hs h := by
    have := Lagrange.eval_interpolate_at_node (v := id) (fun s =>
      ∑ r, if n (.inl r) = s then (if used r j then c.1 ^ idx (r, j) else 0) else 0)
      Function.injective_id.injOn hs
    rw [id] at this; rw [this]; simp [h]

/-- any rows, accumulators and mask points give a Rows -/
def Rows.std (b : N → K) (hb : Function.Injective b) (n : (G ⊕ A) ⊕ Mk → K) (hn S2 hS)
    (used : G ⊕ A → J → Prop) (idx hi N0 h0) (R : Finset K)
    (x : G → N → σ → K) (y : G → N → J → K) (Z : A → σ → K) (v : A → J → K) (z0 : Mk → σ → K) :
    Rows σ (Gate.std b n hn S2 hS used idx hi N0 h0 R) where
  x := x
  y := y
  Z := Z
  v := v
  γ k i := Lagrange.interpolate univ b fun a => x k a i
  γ_deg k i := interp_deg _ _ _ hb.injOn
  γ_on k a i := Lagrange.eval_interpolate_at_node _ hb.injOn (mem_univ a)
  Γ ρ i := Lagrange.interpolate univ n (Sum.elim (Sum.elim
    (fun k => (Lagrange.interpolate univ b fun a => x k a i).eval ρ) fun r => Z r i) fun m => z0 m i)
  Γ_deg ρ i := (interp_deg _ _ _ hn.injOn).trans (by simp [Gate.std])
  Γ_grp ρ k i := Lagrange.eval_interpolate_at_node _ hn.injOn (mem_univ (Sum.inl (Sum.inl k)))
  Γ_acc ρ r i := Lagrange.eval_interpolate_at_node _ hn.injOn (mem_univ (Sum.inl (Sum.inr r)))

/-- one curve: weights (1, α, α², …), N0 = a − 1; Mk = mask nodes -/
def Gate1.std (a : ℕ) (n : N ⊕ Mk → K) (R : Finset K) : Gate1 K (Fin a) N R where
  e := Fintype.card N + Fintype.card Mk - 1
  N0 := a - 1
  b i := n (.inl i)
  w c j := c.1 ^ j.1
  gen E hE := by
    convert pow_gen Fin.val Fin.val_injective (a - 1) (fun i => by have := i.2; omega) R E hE
def Rows1.std (a : ℕ) (n : N ⊕ Mk → K) (hn : Function.Injective n) (R : Finset K) (x : N → σ → K)
    (y : N → Fin a → K) (z0 : Mk → σ → K) : Rows1 σ (Gate1.std a n R) where
  x := x
  y := y
  γ i := Lagrange.interpolate univ n (Sum.elim (fun r => x r i) fun m => z0 m i)
  γ_deg i := (interp_deg _ _ _ hn.injOn).trans (by simp [Gate1.std])
  γ_on r i := Lagrange.eval_interpolate_at_node _ hn.injOn (mem_univ (Sum.inl r))

/-- z_1 = 0: off the row nodes, the mask point ↦ Z = γ(β) is a bijection -/
theorem mask_bij {ι : Type*} [Fintype ι] (n : ι ⊕ Unit → K) (hn : Function.Injective n) (x : ι → σ → K)
    (β : K) (hβ : ∀ r, n (.inl r) ≠ β) : Function.Bijective fun (z0 : σ → K) i =>
      (Lagrange.interpolate univ n (Sum.elim (fun r => x r i) fun _ => z0 i)).eval β := by
  have hl : (Lagrange.basis univ n (.inr ())).eval β ≠ 0 := by
    rw [Lagrange.basis, Polynomial.eval_prod, prod_ne_zero_iff]
    rintro (r | u) h
    · have : n (.inr ()) - n (.inl r) ≠ 0 := sub_ne_zero.2 fun e => by simpa using hn e
      simp [Lagrange.basisDivisor, this, sub_ne_zero.2 (hβ r).symm]
    · simp at h
  have e : ∀ (z0 : σ → K) i, (Lagrange.interpolate univ n (Sum.elim (fun r => x r i) fun _ => z0 i)).eval β
      = ∑ r, x r i * (Lagrange.basis univ n (.inl r)).eval β
        + z0 i * (Lagrange.basis univ n (.inr ())).eval β := by
    intro z0 i; simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  simp only [e]
  constructor
  · intro z z' h; funext i
    exact mul_right_cancel₀ hl (add_left_cancel (congrFun h i))
  · intro Z
    refine ⟨fun i => (Z i - ∑ r, x r i * (Lagrange.basis univ n (.inl r)).eval β)
      / (Lagrange.basis univ n (.inr ())).eval β, funext fun i => ?_⟩
    field_simp; ring

section pack
open MvPolynomial TensorProduct
variable {F B : Type*} [Field F] [Algebra F K] [Fintype B] (ε : Basis B F K)
/-- Σ ε_i f_i -/
def pack (v : B → MvPolynomial σ F) : MvPolynomial σ K := ∑ i, ε i • map (algebraMap F K) (v i)
theorem pack_coeff (v : B → MvPolynomial σ F) (m : σ →₀ ℕ) (i : B) :
    ε.repr ((pack ε v).coeff m) i = (v i).coeff m := by
  have : (pack ε v).coeff m = ∑ i, (v i).coeff m • ε i := by
    simp only [pack, coeff_sum, coeff_smul, coeff_map, smul_eq_mul]
    simp only [Algebra.smul_def, mul_comm]
  rw [this, ε.repr_sum_self]
theorem pack_mem_iff (s : Set (σ →₀ ℕ)) (v : B → MvPolynomial σ F) :
    (↑(pack ε v).support ⊆ s) ↔ ∀ i, ↑(v i).support ⊆ s := by
  constructor
  · intro h i m hm
    refine h (mem_coe.2 (mem_support_iff.2 fun e => mem_support_iff.1 (mem_coe.1 hm) ?_))
    rw [← pack_coeff ε, e]; simp
  · intro h m hm
    by_contra hn
    refine mem_support_iff.1 (mem_coe.1 hm) (ε.repr.injective (Finsupp.ext fun i => ?_))
    rw [pack_coeff]
    simpa using fun e => hn (h i (mem_coe.2 (mem_support_iff.2 e)))
/-- packing is a bijection; by pack_mem_iff it keeps every monomial support (total or individual degree) -/
theorem pack_bij : Function.Bijective (pack (σ := σ) ε) := by
  constructor
  · intro v v' h; funext i; ext m; rw [← pack_coeff ε, h, pack_coeff]
  · intro p
    refine ⟨fun i => ∑ m ∈ p.support, monomial m (ε.repr (p.coeff m) i), ?_⟩
    ext m
    refine ε.repr.injective (Finsupp.ext fun i => ?_)
    rw [pack_coeff]
    simp only [coeff_sum, coeff_monomial, sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
/-- at an F-point the packed value gives every output -/
theorem pack_base (v : B → MvPolynomial σ F) (x : σ → F) (i : B) :
    ε.repr (val (pack ε v) fun k => algebraMap F K (x k)) i = aeval x (v i) := by
  have : (val (pack ε v) fun k => algebraMap F K (x k)) = ∑ i, aeval x (v i) • ε i := by
    simp only [pack, val, map_sum, map_smul, aeval_map_algebraMap]
    refine sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def (aeval x (v i)), ← aeval_algebraMap_apply, smul_eq_mul, mul_comm]; rfl
  rw [this, ε.repr_sum_self]
/-- a query of the planes at a point of ANY F-algebra R is one query of the packed polynomial at a
point of the K-algebra K ⊗ R, of the same dimension -/
theorem pack_query {R : Type*} [CommRing R] [Algebra F R] (z : σ → R) (v v' : B → MvPolynomial σ F) :
    aeval (fun k => (1 : K) ⊗ₜ[F] z k) (pack ε v) = aeval (fun k => (1 : K) ⊗ₜ[F] z k) (pack ε v') ↔
      ∀ i, aeval z (v i) = aeval z (v' i) := by
  have e : ∀ v : B → MvPolynomial σ F, aeval (fun k => (1 : K) ⊗ₜ[F] z k) (pack ε v)
      = ∑ i, ε i ⊗ₜ[F] aeval z (v i) := fun v => by
    simp only [pack, map_sum, map_smul, aeval_map_algebraMap]
    refine sum_congr rfl fun i _ => ?_
    have := MvPolynomial.comp_aeval_apply (f := z) (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)) (v i)
    simp only [Algebra.TensorProduct.includeRight_apply] at this
    rw [← this, smul_tmul']; simp
  rw [e, e]
  refine ⟨fun h i => ?_, fun h => by simp only [h]⟩
  have := congrArg (fun x => TensorProduct.equivFinsuppOfBasisLeft ε x i) h
  simpa [Finsupp.single_apply] using this
theorem pack_weight (P : Submodule K (MvPolynomial σ K)) {R : Type*} [CommRing R] [Algebra F R]
    [FiniteDimensional F R] (z : σ → R) :
    finrank K (qry P fun k => (1 : K) ⊗ₜ[F] z k) ≤ finrank F R :=
  (qry_finrank P _).trans Module.finrank_baseChange.le
end pack
end
end LowDegreeOracle
#print axioms LowDegreeOracle.Gate.std
#print axioms LowDegreeOracle.Rows.std
#print axioms LowDegreeOracle.Rows1.std
#print axioms LowDegreeOracle.mask_bij
#print axioms LowDegreeOracle.pack_mem_iff
#print axioms LowDegreeOracle.pack_bij
#print axioms LowDegreeOracle.pack_base
#print axioms LowDegreeOracle.pack_query
#print axioms LowDegreeOracle.pack_weight
