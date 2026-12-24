import Mathlib
/-! Extra nodes. -/
open Finset Polynomial
set_option linter.unusedSectionVars false
namespace ExtraNodes
variable {K A : Type*} [Field K] [DecidableEq K] [CommRing A] [Algebra K A]

/-- interpolant on the node set N of a K-valued map -/
noncomputable def ip (N : Finset K) (h : K → K) : K[X] := Lagrange.interpolate N id h

/-- value at r of the interpolant on N of an A-valued map (weights) -/
noncomputable def ipA (N : Finset K) (h : K → A) (r : K) : A :=
  ∑ t ∈ N, (Lagrange.basis N id t).eval r • h t

/-- x(r) = <g(r), x>, g(X) the interpolant of g -/
noncomputable def xAt {m : Type*} [Fintype m] (N : Finset K) (g : K → m → K) (x : m → A) (r : K) : A :=
  ∑ i, (ip N (fun t => g t i)).eval r • x i

theorem ip_node (N : Finset K) (h : K → K) {t : K} (ht : t ∈ N) : (ip N h).eval t = h t :=
  Lagrange.eval_interpolate_at_node (v := id) h (Set.injOn_id _) ht

theorem ipA_node (N : Finset K) (h : K → A) {t : K} (ht : t ∈ N) : ipA N h t = h t := by
  unfold ipA
  rw [sum_eq_single t]
  · have := Lagrange.eval_basis_self (s := N) (v := id) (Set.injOn_id _) ht
    simp only [id] at this
    rw [this, one_smul]
  · intro u _ hu
    have := Lagrange.eval_basis_of_ne (s := N) (v := id) hu ht
    simp only [id] at this
    rw [this, zero_smul]
  · intro h'; exact absurd ht h'

theorem xAt_node {m : Type*} [Fintype m] (N : Finset K) (g : K → m → K) (x : m → A) {t : K}
    (ht : t ∈ N) : xAt N g x t = ∑ i, g t i • x i := by
  simp only [xAt, ip_node N _ ht]

/-- f : K → A is a polynomial function of degree ≤ d -/
def PolyFn (d : ℕ) (f : K → A) : Prop :=
  ∃ Q : A[X], Q.natDegree ≤ d ∧ ∀ r, Q.eval (algebraMap K A r) = f r

theorem PolyFn.comb {ι : Type*} (S : Finset ι) (d : ℕ) (p : ι → K[X]) (a : ι → A)
    (hp : ∀ i ∈ S, (p i).natDegree ≤ d) : PolyFn d (fun r => ∑ i ∈ S, (p i).eval r • a i) := by
  refine ⟨∑ i ∈ S, C (a i) * (p i).map (algebraMap K A), ?_, fun r => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hp i hi))
  · simp only [eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, aeval_algebraMap_apply,
      coe_aeval_eq_eval, Algebra.smul_def, mul_comm]

theorem polyFn_ipA (N : Finset K) (h : K → A) : PolyFn (N.card - 1) (ipA N h) :=
  PolyFn.comb N _ _ _ fun _ ht => (Lagrange.natDegree_basis (v := id) (Set.injOn_id _) ht).le

theorem ip_deg (N : Finset K) (h : K → K) : (ip N h).natDegree ≤ N.card - 1 := by
  unfold ip
  rw [Lagrange.interpolate_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
  exact (natDegree_C_mul_le _ _).trans (Lagrange.natDegree_basis (v := id) (Set.injOn_id _) ht).le

theorem polyFn_xAt {m : Type*} [Fintype m] (N : Finset K) (g : K → m → K) (x : m → A) :
    PolyFn (N.card - 1) (xAt N g x) :=
  PolyFn.comb univ _ _ _ fun _ _ => ip_deg N _

theorem PolyFn.mv {σ : Type*} (d e : ℕ) (v : σ → K → A) (hv : ∀ i, PolyFn d (v i))
    (F : MvPolynomial σ A) (hF : F.totalDegree ≤ e) :
    PolyFn (e * d) (fun r => MvPolynomial.eval (fun i => v i r) F) := by
  choose Q hQ hQ' using hv
  refine ⟨MvPolynomial.aeval Q F, MvPolynomial.aeval_natDegree_le F hF Q hQ, fun r => ?_⟩
  clear hF
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hQ']

theorem PolyFn.lin {d : ℕ} {f : K → A} (hf : PolyFn d f) (φ : A →ₗ[K] K) :
    ∃ P : K[X], P.natDegree ≤ d ∧ ∀ r, P.eval r = φ (f r) := by
  obtain ⟨Q, hQ, hQ'⟩ := hf
  refine ⟨∑ n ∈ range (d+1), monomial n (φ (Q.coeff n)), ?_, fun r => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    exact (natDegree_monomial_le _).trans (by have := mem_range.mp hn; omega)
  · rw [← hQ', eval_eq_sum_range' (p := Q) (n := d+1) (by omega), map_sum, eval_finsetSum]
    refine sum_congr rfl fun n _ => ?_
    rw [eval_monomial, ← map_pow, mul_comm (Q.coeff n), ← Algebra.smul_def, map_smul, smul_eq_mul,
      mul_comm]

theorem agree_card [Fintype K] {d : ℕ} {s P : K[X]} (hs : s.natDegree ≤ d) (hP : P.natDegree ≤ d)
    (hne : s ≠ P) : (univ.filter fun r => s.eval r = P.eval r).card ≤ d := by
  have h0 : s - P ≠ 0 := sub_ne_zero.mpr hne
  calc _ ≤ (s - P).roots.toFinset.card := card_le_card fun r hr => by
          simp only [mem_filter, mem_univ, true_and] at hr
          simp [h0, hr]
    _ ≤ (s - P).roots.card := Multiset.toFinset_card_le _
    _ ≤ (s - P).natDegree := card_roots' _
    _ ≤ d := (natDegree_sub_le _ _).trans (max_le hs hP)

section Main
variable {m ι ω : Type*} [Fintype m] (N : Finset K) (g : K → m → K)
  (x : ι → m → A) (wt : ω → K → A) (F : MvPolynomial (ι ⊕ ω) A) (φ : A →ₗ[K] K)

/-- what V's final check computes at r: φ F(x_j(r), weights(r)) -/
noncomputable def Fat (r : K) : K :=
  φ (MvPolynomial.eval (Sum.elim (fun j => xAt N g (x j) r) (fun u => ipA N (wt u) r)) F)

/-- the claimed value at a node: φ F(<g(t),x_j>, weights(t)) -/
noncomputable def Fnode (t : K) : K :=
  φ (MvPolynomial.eval (Sum.elim (fun j => ∑ i, g t i • x j i) (fun u => wt u t)) F)

theorem Fat_node {t : K} (ht : t ∈ N) : Fat N g x wt F φ t = Fnode g x wt F φ t := by
  simp only [Fat, Fnode, xAt_node N g _ ht, ipA_node N _ ht]

/-- completeness: F(X) is a polynomial of degree ≤ e(|N|-1). -/
theorem exists_true (e : ℕ) (hF : F.totalDegree ≤ e) :
    ∃ P : K[X], P.natDegree ≤ e * (N.card - 1) ∧ ∀ r, P.eval r = Fat N g x wt F φ r := by
  have := PolyFn.mv (N.card - 1) e
    (fun (v : ι ⊕ ω) r => Sum.elim (fun j => xAt N g (x j) r) (fun u => ipA N (wt u) r) v)
    (by rintro (j | u)
        · exact polyFn_xAt N g (x j)
        · exact polyFn_ipA N (wt u)) F hF
  exact this.lin φ

/-- Counting form: if s is wrong ANYWHERE (as a function, in particular at one node),
it passes at ≤ e(|N|-1) points r. -/
theorem node_read_count [Fintype K] (e : ℕ) (hF : F.totalDegree ≤ e) (s : K[X])
    (hs : s.natDegree ≤ e * (N.card - 1)) (hbad : ∃ r, s.eval r ≠ Fat N g x wt F φ r) :
    (univ.filter fun r => s.eval r = Fat N g x wt F φ r).card ≤ e * (N.card - 1) := by
  obtain ⟨P, hP, hP'⟩ := exists_true N g x wt F φ e hF
  obtain ⟨r0, h0⟩ := hbad
  simp only [← hP'] at h0 ⊢
  exact agree_card hs hP (fun h => h0 (by rw [h]))

/-- Probability form: any reading ρ of the node values (any map, one node or all of them)
that differs from the true reading passes with probability ≤ e(|N|-1)/|K|. -/
theorem node_read_pass [Fintype K] (e : ℕ) (hF : F.totalDegree ≤ e) (s : K[X])
    (hs : s.natDegree ≤ e * (N.card - 1)) {Y : Type*} (ρ : (N → K) → Y)
    (hbad : ρ (fun t => s.eval t) ≠ ρ (fun t => Fnode g x wt F φ t)) :
    ((univ.filter fun r => s.eval r = Fat N g x wt F φ r).card : ℝ) / Fintype.card K
      ≤ (e * (N.card - 1) : ℕ) / Fintype.card K := by
  have h := node_read_count N g x wt F φ e hF s hs (by
    by_contra hh
    push Not at hh
    apply hbad
    congr 1
    funext t
    rw [hh, Fat_node N g x wt F φ t.2])
  gcongr

end Main

/-- two chained rounds: G(.,t) of degree ≤ d1, G(r,.) of degree ≤ d2,
s2 chosen after r1. If s1 is wrong anywhere, the pair of checks passes on ≤ (d1+d2)|K| of |K|^2. -/
theorem two_rounds [Fintype K] (N2 : Finset K) (G : K → K → K) (d1 d2 : ℕ)
    (h1 : ∀ t ∈ N2, ∃ P : K[X], P.natDegree ≤ d1 ∧ ∀ r, P.eval r = G r t)
    (h2 : ∀ r, ∃ P : K[X], P.natDegree ≤ d2 ∧ ∀ u, P.eval u = G r u)
    (s1 : K[X]) (hs1 : s1.natDegree ≤ d1) (s2 : K → K[X]) (hs2 : ∀ r, (s2 r).natDegree ≤ d2)
    (hbad : ∃ a, s1.eval a ≠ ∑ t ∈ N2, G a t) :
    (univ.filter fun r : K × K => ∑ t ∈ N2, (s2 r.1).eval t = s1.eval r.1 ∧
      (s2 r.1).eval r.2 = G r.1 r.2).card ≤ (d1 + d2) * Fintype.card K := by
  choose! P1 hP1 hP1' using h1
  choose P2 hP2 hP2' using h2
  let P : K[X] := ∑ t ∈ N2, P1 t
  have hP : P.natDegree ≤ d1 := natDegree_sum_le_of_forall_le _ _ hP1
  have hP' : ∀ r, P.eval r = ∑ t ∈ N2, G r t := fun r => by
    simp only [P, eval_finsetSum]
    exact sum_congr rfl fun t ht => hP1' t ht r
  have hne : s1 ≠ P := by
    obtain ⟨a, ha⟩ := hbad
    intro h; apply ha; rw [h, hP']
  let B1 := univ.filter fun r => s1.eval r = P.eval r
  have hB1 : B1.card ≤ d1 := agree_card hs1 hP hne
  let B2 : K → Finset K := fun r => univ.filter fun u => s2 r ≠ P2 r ∧ (s2 r).eval u = (P2 r).eval u
  have hB2 : ∀ r, (B2 r).card ≤ d2 := fun r => by
    by_cases h : s2 r = P2 r
    · simp [B2, h]
    · simpa [B2, h] using agree_card (hs2 r) (hP2 r) h
  calc _ ≤ ((B1 ×ˢ univ) ∪ univ.biUnion fun r => (B2 r).image (Prod.mk r)).card := by
        refine card_le_card fun r hr => ?_
        simp only [mem_filter, mem_univ, true_and] at hr
        by_cases h : s2 r.1 = P2 r.1
        · refine mem_union_left _ (mem_product.mpr ⟨?_, mem_univ _⟩)
          simp only [B1, mem_filter, mem_univ, true_and]
          rw [← hr.1, hP', h]
          exact sum_congr rfl fun t _ => hP2' _ _
        · refine mem_union_right _ (mem_biUnion.mpr ⟨r.1, mem_univ _, mem_image.mpr ⟨r.2, ?_, rfl⟩⟩)
          simp only [B2, mem_filter, mem_univ, true_and]
          exact ⟨h, by rw [hr.2, hP2']⟩
    _ ≤ (B1 ×ˢ (univ : Finset K)).card
          + (univ.biUnion fun r => (B2 r).image (Prod.mk r)).card := card_union_le _ _
    _ ≤ d1 * Fintype.card K + Fintype.card K * d2 := by
        refine add_le_add ?_ ?_
        · rw [card_product, card_univ]; exact Nat.mul_le_mul_right _ hB1
        · rw [← card_univ]
          exact card_biUnion_le_card_mul _ _ _ fun r _ => card_image_le.trans (hB2 r)
    _ = _ := by ring

/-- a K-linear map (the involution *, a coordinate) commutes with the curve: x(r)* = <g(r), x*>,
so x* is one more column and tr(al x x*) is an instance of φ∘F with e=3. -/
theorem xAt_map {m B : Type*} [Fintype m] [CommRing B] [Algebra K B] (N : Finset K)
    (g : K → m → K) (x : m → A) (ψ : A →ₗ[K] B) (r : K) :
    ψ (xAt N g x r) = xAt N g (fun i => ψ (x i)) r := by
  simp [xAt, map_sum]

/-! ## Use 1: the gadget node -/
theorem gadget_node {m1 : Type*} [Fintype m1] {n2 : ℕ} (N1 N2 : Finset K) (g1 : K → m1 → K)
    (g2 : K → Fin n2 → K) (x0 : K) (hx0 : x0 ∈ N2) (B : K) (P : ℕ)
    (hg : ∀ p : Fin n2, g2 x0 p = if (p : ℕ) < P then B ^ (p : ℕ) else 0)
    (c : m1 → Fin n2 → A) (v : m1 → A)
    (hv : ∀ t, v t = ∑ p ∈ univ.filter (fun p : Fin n2 => (p : ℕ) < P), B ^ (p : ℕ) • c t p)
    (r1 : K) :
    xAt N2 g2 (fun p => xAt N1 g1 (fun t => c t p) r1) x0 = xAt N1 g1 v r1 := by
  rw [xAt_node N2 g2 _ hx0]
  simp only [xAt, hv, hg, smul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun p _ => ?_
  split_ifs
  · rw [smul_comm]
  · simp

/-! ## Use 2: ring switch by nodes -/
theorem unit_node {m : Type*} [Fintype m] [DecidableEq m] (N : Finset K) (g : K → m → K) (i0 : m)
    {a : K} (ha : a ∈ N) (hg : g a = Pi.single i0 1) (x : m → A) : xAt N g x a = x i0 := by
  rw [xAt_node N g x ha, hg]
  simp [Pi.single_apply]

/-- k-linear claims β(x0, w_c) = κ_c, c<C (β = ct[.,.], any k-linear form in the weight), batched
by powers of τ ∈ K; node a carries the weight Σ_c (τ^c)_a w_c and V reads Σ_c (τ^c)_a κ_c.
If one claim is false, all coordinates pass for at most C-1 values of τ. -/
theorem ring_switch [Fintype K] {k W α : Type*} [Field k] [DecidableEq k] [Algebra k K]
    [AddCommGroup W] [Module k W] [Fintype α] (bs : Module.Basis α k K) (C : ℕ)
    (β : W →ₗ[k] k) (w : ℕ → W) (κ : ℕ → k) (hbad : ∃ c < C, β (w c) ≠ κ c) :
    (univ.filter fun τ : K => ∀ a, β (∑ c ∈ range C, bs.repr (τ ^ c) a • w c)
        = ∑ c ∈ range C, bs.repr (τ ^ c) a * κ c).card ≤ C - 1 := by
  obtain ⟨c0, hc0, hne⟩ := hbad
  let Q : K[X] := ∑ c ∈ range C, monomial c (algebraMap k K (β (w c) - κ c))
  have hQd : Q.natDegree ≤ C - 1 := natDegree_sum_le_of_forall_le _ _ fun n hn =>
    (natDegree_monomial_le _).trans (by have := mem_range.mp hn; omega)
  have hQ0 : Q ≠ 0 := by
    intro h
    have := congrArg (fun p => coeff p c0) h
    simp [Q, coeff_monomial, hc0, sub_eq_zero] at this
    exact hne this
  refine le_trans (card_le_card fun τ hτ => ?_) (agree_card hQd (by simp) hQ0)
  simp only [mem_filter, mem_univ, true_and, eval_zero] at hτ ⊢
  apply bs.repr.injective
  ext a
  have := hτ a
  simp only [map_sum, map_smul, smul_eq_mul] at this
  simp only [Q, eval_finsetSum, eval_monomial, ← Algebra.smul_def, map_sum, map_smul, map_zero,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply,
    sub_mul, sum_sub_distrib]
  rw [sub_eq_zero]
  simpa only [mul_comm] using this

#print axioms node_read_count
#print axioms node_read_pass
#print axioms exists_true
#print axioms two_rounds
#print axioms gadget_node
#print axioms unit_node
#print axioms ring_switch
end ExtraNodes
