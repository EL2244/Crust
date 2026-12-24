import Mathlib
/-! Late fingerprints: the step of the soundness theorem that carries a false claim up one level. K is the coefficient ring, R_q = K[X]/(X^a - Y). -/
open Finset Polynomial Fintype
namespace InheritedNames.LateFingerprints
variable {K : Type*} [CommRing K]

/-- differences of distinct challenges are units -/
def UnitDiff (C : Finset K) : Prop := ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → IsUnit (c - c')

/-- Challenge r (also gam): a nonzero defect is mapped to a given target by at most 1/|C| of the challenges. -/
theorem coin_count {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module K M]
    [DecidableEq M] (C : Finset K) (hC : UnitDiff C) (de : ι → M) (hde : de ≠ 0) (b : M) :
    #{r ∈ piFinset (fun _ : ι => C) | ∑ i, r i • de i = b} * #C ≤ #C ^ card ι := by
  classical
  obtain ⟨i0, h0⟩ := Function.ne_iff.mp hde
  have h : #{r ∈ piFinset (fun _ : ι => C) | ∑ i, r i • de i = b}
      ≤ #(piFinset (fun _ : {i // i ≠ i0} => C)) := by
    apply card_le_card_of_injOn (fun r j => r j.1)
    · intro r hr
      simp only [coe_filter, mem_piFinset, Set.mem_ofPred_eq, mem_coe] at hr ⊢
      exact fun j => hr.1 j
    · intro r hr r' hr' he
      simp only [coe_filter, mem_piFinset, Set.mem_ofPred_eq] at hr hr'
      have hoff : ∀ j, j ≠ i0 → r j = r' j := fun j hj => congrFun he ⟨j, hj⟩
      have hs : (r i0 - r' i0) • de i0 = 0 := by
        have h1 : ∑ i, (r i - r' i) • de i = 0 := by
          simp only [sub_smul, sum_sub_distrib, hr.2, hr'.2, sub_self]
        rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [hoff j hj]; simp) (by simp)] at h1
        exact h1
      funext j
      by_cases hj : j = i0
      · subst hj
        by_contra hne
        exact h0 ((hC _ (hr.1 j) _ (hr'.1 j) hne).smul_eq_zero.mp hs)
      · exact hoff j hj
  have hc : card ι = card {i // i ≠ i0} + 1 := by
    have : 0 < card ι := card_pos_iff.mpr ⟨i0⟩
    simp only [ne_eq, card_subtype_compl, card_unique]; omega
  rw [hc, pow_succ]
  refine Nat.mul_le_mul_right _ (h.trans (le_of_eq ?_))
  simp

/-- K is a product of fields of size |F|: surjective components that separate points. -/
structure Slots (K : Type*) [CommRing K] (σ F : Type*) [Field F] where
  π : σ → K →+* F
  surj : ∀ s, Function.Surjective (π s)
  sep : ∀ x, (∀ s, π s x = 0) → x = 0

/-- the product ring has components (the structure is inhabited) -/
def Slots.pi (σ F : Type*) [Field F] : Slots (σ → F) σ F :=
  ⟨fun s => Pi.evalRingHom (fun _ => F) s, fun _ y => ⟨fun _ => y, rfl⟩, fun _ h => funext h⟩

theorem fibre_count {F : Type*} [Field F] [Fintype F] [Fintype K] [DecidableEq F]
    (π : K →+* F) (hs : Function.Surjective π) (T : Finset F) :
    #{x : K | π x ∈ T} * card F = #T * card K := by
  have hf : ∀ y : F, #{x : K | π x = y} = #{x : K | π x = 0} := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range π (hs y) (hs 0)
  have h : ∀ T : Finset F, #{x : K | π x ∈ T} = #T * #{x : K | π x = 0} := fun T => by
    rw [← Finset.sum_card_fiberwise_eq_card_filter, sum_congr rfl (fun y _ => hf y)]
    simp
  have h2 := h univ
  simp only [mem_univ, filter_true, card_univ] at h2
  rw [h T, h2]; ring

/-- An onto additive map to F has kernel (the fibre over 0) of size |G|/|F|. -/
theorem fibre_count_add {G F : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup F] [Fintype F]
    [DecidableEq F] (ψ : G →+ F) (hs : Function.Surjective ψ) :
    #{x : G | ψ x = 0} * card F = card G := by
  have hf : ∀ y : F, #{x : G | ψ x = y} = #{x : G | ψ x = 0} := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range ψ (hs y) (hs 0)
  have h : #{x : G | ψ x ∈ (univ : Finset F)} = #(univ : Finset F) * #{x : G | ψ x = 0} := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter, sum_congr rfl (fun y _ => hf y)]
    simp
  simp only [mem_univ, filter_true, card_univ] at h
  rw [h]; ring

/-- In a slot s where P is nonzero, the s-component of P(x) vanishes on at most n/|F| of K. -/
theorem slot_count {σ F : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    (sl : Slots K σ F) (s : σ) (P : K[X]) (hs : P.map (sl.π s) ≠ 0) (n : ℕ)
    (hn : P.natDegree ≤ n) :
    #{x : K | sl.π s (P.eval x) = 0} * card F ≤ n * card K := by
  have h1 : #{x : K | sl.π s (P.eval x) = 0}
      ≤ #{x : K | sl.π s x ∈ (P.map (sl.π s)).roots.toFinset} := by
    apply card_le_card
    intro x hx
    simp only [mem_filter, mem_univ, true_and, Multiset.mem_toFinset] at hx ⊢
    rw [mem_roots hs, IsRoot.def, eval_map, eval₂_hom, hx]
  refine (Nat.mul_le_mul_right _ h1).trans ?_
  rw [fibre_count _ (sl.surj s)]
  exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_map_le.trans hn)))

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- phi(u) = sum gam_p u_p(xi) -/
def phi (gam : κ → K) (xi : K) (u : κ → K[X]) : K := ∑ p, gam p * (u p).eval xi

/-- Challenge gam uniform on κ → K: if v has a component with nonzero slot value, the slot of sum gam_p v_p vanishes for exactly 1/|F| of the gam, cleared of denominators. -/
theorem gam_count [DecidableEq κ] {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    (π : K →+* F) (hs : Function.Surjective π) (v : κ → K) (p0 : κ) (hv : π (v p0) ≠ 0) :
    #{g : κ → K | π (∑ p, g p * v p) = 0} * card F = card K ^ card κ := by
  have hsurj : Function.Surjective (AddMonoidHom.mk' (fun g : κ → K => π (∑ p, g p * v p))
      (fun g g' => by simp only [Pi.add_apply, add_mul, sum_add_distrib, map_add])) := by
    intro y
    obtain ⟨k, hk⟩ := hs (y / π (v p0))
    refine ⟨Pi.single p0 k, ?_⟩
    rw [AddMonoidHom.mk'_apply, sum_eq_single p0 (fun p _ hp => by simp [Pi.single_apply, hp])
      (by simp), Pi.single_eq_same, map_mul, hk]
    exact div_mul_cancel₀ y hv
  exact (fibre_count_add _ hsurj).trans (by simp)

/-- Challenge (gam, xi), gam uniform on κ → K: bad fraction ≤ (n+1)/|F|, cleared of denominators. -/
theorem phi_count [DecidableEq κ] {σ F : Type*} [Field F] [Fintype F] [Fintype K] [DecidableEq K]
    (sl : Slots K σ F) (De : κ → K[X]) (hDe : De ≠ 0)
    (n : ℕ) (hn : ∀ p, (De p).natDegree ≤ n) :
    #{c : (κ → K) × K | phi c.1 c.2 De = 0} * card F ≤ (n + 1) * (card K ^ card κ * card K) := by
  classical
  obtain ⟨p0, h0⟩ := Function.ne_iff.mp hDe
  have h0' : De p0 ≠ 0 := h0
  obtain ⟨s, hs⟩ : ∃ s, (De p0).map (sl.π s) ≠ 0 := by
    by_contra h
    push Not at h
    apply h0'; ext m
    refine sl.sep _ fun s => ?_
    have := congrArg (fun p => p.coeff m) (h s)
    simpa using this
  set B : Finset K := {x : K | sl.π s ((De p0).eval x) = 0} with hB
  have hbad : #B * card F ≤ n * card K := slot_count sl s (De p0) hs n (hn p0)
  have hsplit : #{c : (κ → K) × K | phi c.1 c.2 De = 0}
      = ∑ x : K, #{g : κ → K | phi g x De = 0} := by
    simp only [card_filter, Fintype.sum_prod_type_right] <;> rfl
  have hx : ∀ x ∈ (univ : Finset K), #{g : κ → K | phi g x De = 0} * card F
      ≤ (if x ∈ B then 1 else 0) * (card K ^ card κ * card F) + card K ^ card κ := by
    intro x _
    split_ifs with hb
    · rw [one_mul]
      calc _ ≤ card (κ → K) * card F := Nat.mul_le_mul_right _ (card_le_univ _)
        _ = card K ^ card κ * card F := by simp
        _ ≤ _ := Nat.le_add_right _ _
    · have hb' : sl.π s ((De p0).eval x) ≠ 0 := fun h =>
        hb (by rw [hB, mem_filter]; exact ⟨mem_univ _, h⟩)
      rw [zero_mul, zero_add, ← gam_count (sl.π s) (sl.surj s) (fun p => (De p).eval x) p0 hb']
      refine Nat.mul_le_mul_right _ (card_le_card fun g hg => ?_)
      have hg2 : phi g x De = 0 := (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      show sl.π s (∑ p, g p * (De p).eval x) = 0
      rw [show (∑ p, g p * (De p).eval x) = phi g x De from rfl, hg2, map_zero]
  have hsum := sum_le_sum hx
  rw [← sum_mul, ← hsplit, sum_add_distrib, ← sum_mul, ← card_filter, sum_const, smul_eq_mul,
    Finset.card_univ] at hsum
  calc _ ≤ _ := hsum
    _ ≤ #B * (card K ^ card κ * card F) + card K * card K ^ card κ :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _
          (card_le_card fun x hx => (mem_filter.mp hx).2)) _
    _ = (#B * card F) * card K ^ card κ + card K * card K ^ card κ := by ring
    _ ≤ (n * card K) * card K ^ card κ + card K * card K ^ card κ :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hbad) _
    _ = _ := by ring

/-- left side of the quotient identity -/
noncomputable def lhs (a : ℕ) (r : ι → K) (c : ι → ℕ) (u : ι → κ → K[X]) (p : κ) : K[X] :=
  ∑ i, C (r i) * X ^ (a - c i) * u i p
/-- De = sum r X^(a-c) up(x*) - Y w - (X^a-Y) Q -/
noncomputable def De (a : ℕ) (Y : K) (r : ι → K) (c : ι → ℕ) (u : ι → κ → K[X])
    (w Q : κ → K[X]) (p : κ) : K[X] :=
  lhs a r c u p - C Y * w p - (X ^ a - C Y) * Q p

omit [Fintype κ] in
theorem De_natDegree (a : ℕ) (ha : 0 < a) (Y : K) (r : ι → K) (c : ι → ℕ) (u : ι → κ → K[X])
    (w Q : κ → K[X]) (hu : ∀ i p, (u i p).natDegree < a) (hw : ∀ p, (w p).natDegree < a)
    (hQ : ∀ p, (Q p).natDegree < a) (p : κ) : (De a Y r c u w Q p).natDegree ≤ 2 * a - 1 := by
  have h1 : (lhs a r c u p).natDegree ≤ 2 * a - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => by
      have := natDegree_mul_le (p := C (r i) * X ^ (a - c i)) (q := u i p)
      have := natDegree_C_mul_X_pow_le (r i) (a - c i)
      have := hu i p
      omega
  have h2 : (C Y * w p).natDegree ≤ 2 * a - 1 := by
    have := natDegree_C_mul_le Y (w p); have := hw p; omega
  have h3 : ((X ^ a - C Y) * Q p).natDegree ≤ 2 * a - 1 := by
    have := natDegree_mul_le (p := (X ^ a - C Y : K[X])) (q := Q p)
    have h4 : (X ^ a - C Y : K[X]).natDegree ≤ a :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) (by simp))
    have := hQ p; omega
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le h1 h2)) h3)

/-- R_q = K[X]/(X^a - Y) -/
abbrev Rq (a : ℕ) (Y : K) := AdjoinRoot (X ^ a - C Y : K[X])

theorem root_pow (a : ℕ) (Y : K) :
    (AdjoinRoot.root (X ^ a - C Y : K[X])) ^ a = AdjoinRoot.of _ Y := by
  have := AdjoinRoot.mk_self (f := (X ^ a - C Y : K[X]))
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at this
  exact sub_eq_zero.mp this

section Step
variable (a : ℕ) (Y : K) {μ : Type*} [Fintype μ]
/-- fold sum r_i X^(-c_i) s_i, with xinv the inverse of X in R_q -/
noncomputable def fold {ν : Type*} (xinv : Rq a Y) (r : ι → K) (c : ι → ℕ) (s : ι → ν → Rq a Y) :
    ν → Rq a Y := ∑ i, r i • xinv ^ c i • s i

omit [Fintype κ] in
/-- the image of De in R_q is Y((AS*-E*) - w), whatever Q is -/
theorem mk_De (xinv : Rq a Y) (hx : xinv * AdjoinRoot.root _ = 1)
    (A : Matrix κ μ (Rq a Y)) (r : ι → K) (c : ι → ℕ) (hc : ∀ i, c i ≤ a)
    (s : ι → μ → Rq a Y) (e : ι → κ → Rq a Y) (u : ι → κ → K[X])
    (htree : ∀ i p, AdjoinRoot.mk _ (u i p) = (A.mulVec (s i) - e i) p)
    (w Q : κ → K[X]) (p : κ) :
    AdjoinRoot.mk (X ^ a - C Y) (De a Y r c u w Q p) = AdjoinRoot.of _ Y *
      ((A.mulVec (fold a Y xinv r c s) - fold a Y xinv r c e) p - AdjoinRoot.mk _ (w p)) := by
  have hsh : ∀ i, (AdjoinRoot.root (X ^ a - C Y : K[X])) ^ (a - c i)
      = AdjoinRoot.of _ Y * xinv ^ c i := fun i => by
    have h1 : (AdjoinRoot.root (X ^ a - C Y : K[X])) ^ a
      = AdjoinRoot.root _ ^ (a - c i) * AdjoinRoot.root _ ^ c i := by
      rw [← pow_add, Nat.sub_add_cancel (hc i)]
    rw [← root_pow, h1, mul_assoc, ← mul_pow, mul_comm _ xinv, hx, one_pow, mul_one]
  have hf : (A.mulVec (fold a Y xinv r c s) - fold a Y xinv r c e) p
      = ∑ i, AdjoinRoot.of _ (r i) * xinv ^ c i * (A.mulVec (s i) - e i) p := by
    simp only [fold, Matrix.mulVec_sum, Matrix.mulVec_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  unfold De lhs
  rw [map_sub, map_sub, map_mul _ (X ^ a - C Y), AdjoinRoot.mk_self, zero_mul, sub_zero, map_sum,
    hf, mul_sub, mul_sum, map_mul, AdjoinRoot.mk_C]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, hsh, htree]; ring

/-- the fingerprint check on written values y -/
def FingerprintCheck (gam : κ → K) (xi : K) (r : ι → K) (c : ι → ℕ) (y : ι → K) (w Q : κ → K[X]) : Prop :=
  ∑ i, r i * xi ^ (a - c i) * y i = Y * phi gam xi w + (xi ^ a - Y) * phi gam xi Q

/-- the fingerprint check on the TRUE fingerprints says exactly phi(De)=0 -/
theorem fingerprint_check_true_iff (gam : κ → K) (xi : K) (r : ι → K) (c : ι → ℕ) (u : ι → κ → K[X])
    (w Q : κ → K[X]) :
    FingerprintCheck a Y gam xi r c (fun i => phi gam xi (u i)) w Q ↔ phi gam xi (De a Y r c u w Q) = 0 := by
  have : phi gam xi (De a Y r c u w Q) = ∑ i, r i * xi ^ (a - c i) * phi gam xi (u i)
      - (Y * phi gam xi w + (xi ^ a - Y) * phi gam xi Q) := by
    simp only [phi, De, lhs, eval_sub, eval_mul, eval_finsetSum, eval_C, eval_pow, eval_X,
      mul_sum, mul_sub (gam _), sum_sub_distrib]
    rw [sum_comm, sub_sub]
    congr 1
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  rw [this, sub_eq_zero]; rfl

omit [Fintype κ] in
/-- After challenge r. L = P0 at the leaf, phi o up o P0 above. If r does not kill the
defect and the fold check L S = sum r_i y_i passes, then (S-S*,E-E*) is a nonzero kernel vector of [A|-I], or De is
nonzero for EVERY Q. -/
theorem kernel_or_defect (hY : IsUnit Y) (xinv : Rq a Y) (hx : xinv * AdjoinRoot.root _ = 1)
    (A : Matrix κ μ (Rq a Y)) (r : ι → K) (c : ι → ℕ) (hc : ∀ i, c i ≤ a)
    (s : ι → μ → Rq a Y) (e : ι → κ → Rq a Y) (u : ι → κ → K[X])
    (htree : ∀ i p, AdjoinRoot.mk _ (u i p) = (A.mulVec (s i) - e i) p)
    {V : Type*} [AddCommGroup V] [Module K V] (L : (μ → Rq a Y) →ₗ[K] V) (y : ι → V)
    (hr : ∑ i, r i • (y i - L (xinv ^ c i • s i)) ≠ 0)
    (S : μ → Rq a Y) (E : κ → Rq a Y) (w : κ → K[X])
    (hw : ∀ p, AdjoinRoot.mk _ (w p) = (A.mulVec S - E) p)
    (hfold : L S = ∑ i, r i • y i) :
    (S - fold a Y xinv r c s ≠ 0 ∧
      A.mulVec (S - fold a Y xinv r c s) - (E - fold a Y xinv r c e) = 0) ∨
    ∀ Q, De a Y r c u w Q ≠ 0 := by
  by_cases h : ∀ Q, De a Y r c u w Q ≠ 0
  · exact Or.inr h
  push Not at h
  obtain ⟨Q, hQ⟩ := h
  refine Or.inl ⟨fun h0 => hr ?_, ?_⟩
  · rw [sub_eq_zero] at h0
    simp only [smul_sub, sum_sub_distrib]
    rw [← hfold, h0, fold, map_sum]; simp
  · funext p
    have := mk_De a Y xinv hx A r c hc s e u htree w Q p
    rw [hQ, Pi.zero_apply, map_zero, eq_comm, (hY.map (AdjoinRoot.of _)).mul_right_eq_zero, hw] at this
    simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply] at this ⊢
    linear_combination -this

/-- After challenges gam, xi: if phi(De) ≠ 0 and the fingerprint check passes, a written y is false. -/
theorem written_value_false (gam : κ → K) (xi : K) (r : ι → K) (c : ι → ℕ) (u : ι → κ → K[X])
    (w Q : κ → K[X]) (y : ι → K) (hphi : phi gam xi (De a Y r c u w Q) ≠ 0)
    (h2 : FingerprintCheck a Y gam xi r c y w Q) : (fun i => y i - phi gam xi (u i)) ≠ 0 := by
  intro h
  have : y = fun i => phi gam xi (u i) := funext fun i => sub_eq_zero.mp (congrFun h i)
  exact hphi ((fingerprint_check_true_iff a Y gam xi r c u w Q).mp (this ▸ h2))

/-- challenges (gam uniform on κ → K, xi uniform on K) on which the TRUE fingerprints pass the
fingerprint check although De ≠ 0: fraction ≤ 2a/|F|. -/
theorem fingerprint_pass_count [DecidableEq κ] {σ F : Type*} [Field F] [Fintype F] [Fintype K] [DecidableEq K]
    (sl : Slots K σ F) (ha : 0 < a)
    (r : ι → K) (c : ι → ℕ) (u : ι → κ → K[X]) (w Q : κ → K[X])
    (hu : ∀ i p, (u i p).natDegree < a) (hw : ∀ p, (w p).natDegree < a)
    (hQ : ∀ p, (Q p).natDegree < a) (hDe : De a Y r c u w Q ≠ 0) :
    #{z : (κ → K) × K | phi z.1 z.2 (De a Y r c u w Q) = 0} * card F
      ≤ (2 * a) * (card K ^ card κ * card K) := by
  have h := phi_count sl _ hDe _ (De_natDegree a ha Y r c u w Q hu hw hQ)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2 * a)] at h

omit [Fintype κ] in
/-- completeness: for the true fold there is Q of degree < a with De = 0 -/
theorem honest_Q [Nontrivial K] (ha : 0 < a) (xinv : Rq a Y) (hx : xinv * AdjoinRoot.root _ = 1)
    (A : Matrix κ μ (Rq a Y)) (r : ι → K) (c : ι → ℕ) (hc : ∀ i, c i ≤ a)
    (s : ι → μ → Rq a Y) (e : ι → κ → Rq a Y) (u : ι → κ → K[X])
    (htree : ∀ i p, AdjoinRoot.mk _ (u i p) = (A.mulVec (s i) - e i) p) (w : κ → K[X])
    (hu : ∀ i p, (u i p).natDegree < a) (hwd : ∀ p, (w p).natDegree < a)
    (hw : ∀ p, AdjoinRoot.mk _ (w p)
      = (A.mulVec (fold a Y xinv r c s) - fold a Y xinv r c e) p) :
    ∃ Q : κ → K[X], (∀ p, (Q p).natDegree < a) ∧ De a Y r c u w Q = 0 := by
  have h : ∀ p, ∃ q : K[X], q.natDegree < a ∧ De a Y r c u w 0 p = (X ^ a - C Y) * q := fun p => by
    have h1 := mk_De a Y xinv hx A r c hc s e u htree w 0 p
    rw [hw, sub_self, mul_zero, AdjoinRoot.mk_eq_zero] at h1
    obtain ⟨q, hq⟩ := h1
    refine ⟨q, ?_, hq⟩
    by_cases h0 : q = 0
    · simpa [h0] using ha
    have h2 := De_natDegree a ha Y r c u w 0 hu hwd (by simpa using fun _ => ha) p
    rw [hq, (monic_X_pow_sub_C Y ha.ne').natDegree_mul' h0, natDegree_X_pow_sub_C] at h2
    omega
  choose Q hQ using h
  refine ⟨Q, fun p => (hQ p).1, funext fun p => ?_⟩
  have := (hQ p).2
  simp only [De, Pi.zero_apply, mul_zero, sub_zero] at this ⊢
  rw [this, sub_self]
end Step

/-- Once phi is known, v + (gam_1,-gam_0) has the same fingerprint. -/
theorem phi_known_forges (g : Fin 2 → K) (xi : K) (u : Fin 2 → K[X]) :
    phi g xi (u + ![C (g 1), -C (g 0)]) = phi g xi u := by
  simp [phi]; ring

/-! ## The soundness theorem glued: D levels, any adaptive deterministic prover -/
section Glue
noncomputable def avg {α : Type*} (T : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ T, f x) / #T

theorem avg_le {α : Type*} (T : Finset α) (hT : T.Nonempty) (f : α → ℝ) (bad : α → Prop)
    [DecidablePred bad] (b e : ℝ) (hb : 0 ≤ b) (h1 : ∀ x ∈ T, f x ≤ 1)
    (h2 : ∀ x ∈ T, ¬ bad x → f x ≤ b) (h3 : (#{x ∈ T | bad x} : ℝ) ≤ e * #T) : avg T f ≤ b + e := by
  have hp : (0:ℝ) < #T := by exact_mod_cast hT.card_pos
  have h : ∀ x ∈ T, f x ≤ b + if bad x then 1 else 0 := fun x hx => by
    split_ifs with hd
    · linarith [h1 x hx]
    · linarith [h2 x hx hd]
  have h4 := sum_le_sum h
  rw [sum_add_distrib, sum_const, sum_boole, nsmul_eq_mul] at h4
  rw [avg, div_le_iff₀ hp]; nlinarith

theorem avg_le_one {α : Type*} (T : Finset α) (f : α → ℝ) (h1 : ∀ x ∈ T, f x ≤ 1) :
    avg T f ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (by positivity)
  simpa using sum_le_sum h1

theorem avg_nonneg {α : Type*} (T : Finset α) (f : α → ℝ) (h : ∀ x ∈ T, 0 ≤ f x) : 0 ≤ avg T f :=
  div_nonneg (sum_nonneg h) (by positivity)

/-- f is at least 1 - b off a bad set of share e, and at least 0 on it -/
theorem le_avg {α : Type*} (T : Finset α) (hT : T.Nonempty) (f : α → ℝ) (bad : α → Prop)
    [DecidablePred bad] (b e : ℝ) (hb : 0 ≤ b) (h1 : ∀ x ∈ T, 0 ≤ f x)
    (h2 : ∀ x ∈ T, ¬ bad x → 1 - b ≤ f x) (h3 : (#{x ∈ T | bad x} : ℝ) ≤ e * #T) :
    1 - (b + e) ≤ avg T f := by
  have hp : (0:ℝ) < #T := by exact_mod_cast hT.card_pos
  have h := avg_le T hT (fun x => 1 - f x) bad b e hb (fun x hx => by linarith [h1 x hx])
    (fun x hx hd => by linarith [h2 x hx hd]) h3
  rw [avg, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hp.ne'] at h
  rw [avg]; linarith

/-- True data of one level: u = up(name of the parent side x_(i,l-1)), short = the event that the true fold is short,
inRange = the verifier's range test on a sent fold (S,E). -/
structure Level (a : ℕ) (Y : K) (ι κ μ : Type*) [Fintype μ] where
  A : Matrix κ μ (Rq a Y)
  c : ι → ℕ
  s : ι → μ → Rq a Y
  e : ι → κ → Rq a Y
  u : ι → κ → K[X]
  short : (ι → K) → Prop
  inRange : (μ → Rq a Y) → (κ → Rq a Y) → Prop
  hc : ∀ i, c i ≤ a
  hu : ∀ i p, (u i p).natDegree < a
  tree : ∀ i p, AdjoinRoot.mk _ (u i p) = (A.mulVec (s i) - e i) p

/-- prover of one level: (S,E,Q) after r only; y and the next state after (gam,xi).
w is the reduced representative of AS-E (checked). -/
structure Prover (a : ℕ) (Y : K) (ι κ μ H : Type*) where
  S : H → (ι → K) → μ → Rq a Y
  E : H → (ι → K) → κ → Rq a Y
  w : H → (ι → K) → κ → K[X]
  Q : H → (ι → K) → κ → K[X]
  y : H → (ι → K) → (κ → K) × K → ι → K
  next : H → (ι → K) → (κ → K) × K → H

variable {a : ℕ} {Y : K} {μ μ0 H : Type*} [Fintype μ] [Fintype μ0] [DecidableEq ι] [DecidableEq κ]
  [Fintype K] (Cr : Finset K) (xinv : Rq a Y)

/-- The reduction wins at this level: an in-range sent fold minus a short true fold is a nonzero kernel vector. -/
def Ker (lv : Level a Y ι κ μ) (r : ι → K) (S : μ → Rq a Y) (E : κ → Rq a Y) : Prop :=
  lv.inRange S E ∧ lv.short r ∧ S - fold a Y xinv r lv.c lv.s ≠ 0 ∧
    lv.A.mulVec (S - fold a Y xinv r lv.c lv.s) - (E - fold a Y xinv r lv.c lv.e) = 0

open Classical in
/-- probability that this level's checks pass, no kernel vector appears, and cont succeeds -/
noncomputable def round (lv : Level a Y ι κ μ) (P : Prover a Y ι κ μ H) {V : Type*}
    [AddCommGroup V] [Module K V] (L : (μ → Rq a Y) →ₗ[K] V) (y : ι → V) (h : H)
    (cont : (κ → K) × K → (ι → K) → H → ℝ) : ℝ :=
  avg (piFinset fun _ : ι => Cr) fun r =>
    avg (univ : Finset ((κ → K) × K)) fun z =>
      if lv.inRange (P.S h r) (P.E h r) ∧ L (P.S h r) = ∑ i, r i • y i ∧
        (∀ p, AdjoinRoot.mk _ (P.w h r p) = (lv.A.mulVec (P.S h r) - P.E h r) p) ∧
        (∀ p, (P.w h r p).natDegree < a) ∧ (∀ p, (P.Q h r p).natDegree < a) ∧
        FingerprintCheck a Y z.1 z.2 r lv.c (P.y h r z) (P.w h r) (P.Q h r) ∧
        ¬ Ker xinv lv r (P.S h r) (P.E h r)
      then cont z (P.y h r z) (P.next h r z) else 0

theorem round_le_one (lv : Level a Y ι κ μ) (P : Prover a Y ι κ μ H) {V : Type*}
    [AddCommGroup V] [Module K V] (L : (μ → Rq a Y) →ₗ[K] V) (y : ι → V) (h : H)
    (cont : (κ → K) × K → (ι → K) → H → ℝ) (h1 : ∀ z y h, cont z y h ≤ 1) :
    round Cr xinv lv P L y h cont ≤ 1 :=
  avg_le_one _ _ fun _ _ => avg_le_one _ _ fun _ _ => by
    split_ifs
    · exact h1 _ _ _
    · norm_num

theorem round_nonneg (lv : Level a Y ι κ μ) (P : Prover a Y ι κ μ H) {V : Type*}
    [AddCommGroup V] [Module K V] (L : (μ → Rq a Y) →ₗ[K] V) (y : ι → V) (h : H)
    (cont : (κ → K) × K → (ι → K) → H → ℝ) (h0 : ∀ z y h, 0 ≤ cont z y h) :
    0 ≤ round Cr xinv lv P L y h cont :=
  avg_nonneg _ _ fun _ _ => avg_nonneg _ _ fun _ _ => by
    split_ifs
    · exact h0 _ _ _
    · exact le_rfl

/-- every element of R_q has a reduced representative of degree < a -/
theorem reduced_rep [Nontrivial K] (ha : 0 < a) (x : Rq a Y) :
    ∃ q : K[X], q.natDegree < a ∧ AdjoinRoot.mk (X ^ a - C Y) q = x := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  have hm := monic_X_pow_sub_C Y ha.ne'
  have h1 : (X ^ a - C Y : K[X]) ≠ 1 := fun h1 => by
    have := congrArg natDegree h1
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    omega
  refine ⟨f %ₘ (X ^ a - C Y), ?_, ?_⟩
  · have := natDegree_modByMonic_lt f hm h1
    rwa [natDegree_X_pow_sub_C] at this
  · rw [AdjoinRoot.mk_eq_mk]
    exact ⟨-(f /ₘ (X ^ a - C Y)), by linear_combination modByMonic_add_div f (X ^ a - C Y)⟩

open Classical in
theorem round_le {σ F : Type*} [Field F] [Fintype F] (sl : Slots K σ F) (hr : UnitDiff Cr)
    (nr : Cr.Nonempty) (ha : 0 < a) (hY : IsUnit Y)
    (hx : xinv * AdjoinRoot.root _ = 1) (lv : Level a Y ι κ μ) (η : ℝ)
    (hη : (#{r ∈ piFinset fun _ : ι => Cr | ¬ lv.short r} : ℝ) ≤ η * #(piFinset fun _ : ι => Cr))
    (P : Prover a Y ι κ μ H) {V : Type*}
    [AddCommGroup V] [Module K V] (L : (μ → Rq a Y) →ₗ[K] V) (y : ι → V) (h : H)
    (hy : (fun i => y i - L (xinv ^ lv.c i • lv.s i)) ≠ 0)
    (cont : (κ → K) × K → (ι → K) → H → ℝ) (h1 : ∀ z y h, cont z y h ≤ 1) (b : ℝ) (hb : 0 ≤ b)
    (h2 : ∀ z y h, (fun i => y i - phi z.1 z.2 (lv.u i)) ≠ 0 → cont z y h ≤ b) :
    round Cr xinv lv P L y h cont
      ≤ b + (2 * a : ℝ) / card F + (1 / #Cr + η) := by
  have pr : (0:ℝ) < #Cr := by exact_mod_cast nr.card_pos
  have pF : (0:ℝ) < card F := by exact_mod_cast Fintype.card_pos
  have nG : (univ : Finset ((κ → K) × K)).Nonempty := ⟨(0, 0), mem_univ _⟩
  refine avg_le _ (piFinset_nonempty.mpr fun _ => nr) _
    (fun r => ∑ i, r i • (y i - L (xinv ^ lv.c i • lv.s i)) = 0 ∨ ¬ lv.short r) _ _
    (by positivity) (fun _ _ => avg_le_one _ _ fun _ _ => ?_) (fun r _ hbad => ?_) ?_
  · split_ifs
    · exact h1 _ _ _
    · norm_num
  · push Not at hbad
    refine avg_le _ nG _ (fun z => De a Y r lv.c lv.u (P.w h r) (P.Q h r) ≠ 0 ∧
      (∀ p, (P.w h r p).natDegree < a) ∧ (∀ p, (P.Q h r p).natDegree < a) ∧
      phi z.1 z.2 (De a Y r lv.c lv.u (P.w h r) (P.Q h r)) = 0) _ _ hb (fun _ _ => ?_)
      (fun z _ hz => ?_) ?_
    · split_ifs
      · exact h1 _ _ _
      · norm_num
    · split_ifs with hc
      · obtain ⟨ir, c1, cw, dw, dQ, c2, nk⟩ := hc
        rcases kernel_or_defect a Y hY xinv hx lv.A r lv.c lv.hc lv.s lv.e lv.u lv.tree L y hbad.1 _ _ _ cw c1
          with hk | hD
        · exact absurd ⟨ir, hbad.2, hk⟩ nk
        · exact h2 _ _ _ (written_value_false a Y z.1 z.2 r lv.c lv.u _ _ _ (fun h0 => hz ⟨hD _, dw, dQ, h0⟩) c2)
      · exact hb
    · by_cases hc : De a Y r lv.c lv.u (P.w h r) (P.Q h r) ≠ 0 ∧
        (∀ p, (P.w h r p).natDegree < a) ∧ (∀ p, (P.Q h r p).natDegree < a)
      · have h3 := fingerprint_pass_count a Y sl ha r lv.c lv.u _ _ lv.hu hc.2.1 hc.2.2 hc.1
        have h4 := (Nat.cast_le (α := ℝ)).mpr h3
        have h5 : #(univ : Finset ((κ → K) × K)) = card K ^ card κ * card K := by simp
        rw [← h5] at h4
        simp only [Nat.cast_mul, Nat.cast_ofNat] at h4
        rw [div_mul_eq_mul_div, le_div_iff₀ pF]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ pF.le) h4
        refine Nat.cast_le.mpr (card_le_card fun z hz => ?_)
        rw [mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.2.2.2⟩
      · rw [filter_false_of_mem fun z _ hz => hc ⟨hz.1, hz.2.1, hz.2.2.1⟩]
        simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · have h3 := (Nat.cast_le (α := ℝ)).mpr (coin_count Cr hr _ hy 0)
    have h5 : #(piFinset fun _ : ι => Cr) = #Cr ^ card ι := by simp
    rw [← h5, Nat.cast_mul, ← le_div_iff₀ pr] at h3
    rw [filter_or, add_mul]
    refine le_trans (by exact_mod_cast card_union_le _ _) (add_le_add (h3.trans (le_of_eq ?_)) hη)
    ring

/-- phi as a K-linear map -/
noncomputable def phiL (z : (κ → K) × K) : (κ → K[X]) →ₗ[K] K where
  toFun := phi z.1 z.2
  map_add' u v := by simp [phi, mul_add, sum_add_distrib]
  map_smul' c u := by simp [phi, mul_sum, mul_left_comm]

open Classical in
/-- inner levels n..1; lv n is level n+1, U n = up(x_(i,n)), U 0 = up(d_i), UP = up o P0.
At the root the verifier computes y. -/
noncomputable def inner (lv : ℕ → Level a Y ι κ μ) (P : ℕ → Prover a Y ι κ μ H)
    (UP : (μ → Rq a Y) →ₗ[K] (κ → K[X])) (d : ι → κ → K[X]) :
    ℕ → (κ → K) × K → (ι → K) → H → ℝ
  | 0 => fun z y _ => if y = fun i => phi z.1 z.2 (d i) then 1 else 0
  | n + 1 => fun z y h =>
      round Cr xinv (lv n) (P n) (phiL z ∘ₗ UP) y h (inner lv P UP d n)

open Classical in
/-- Soundness, information-theoretic part: D = n+1 levels (leaf lv0 with its own matrix, n inner
levels). If some claimed bucket is false, Pr[accept and no level gives a kernel vector from an in-range
sent fold and a short true fold] ≤ D((1/|Cr| + η) + 2a/|F|), with gam uniform on κ → K. -/
theorem fold_level_soundness {σ F : Type*} [Field F] [Fintype F] (sl : Slots K σ F) (hr : UnitDiff Cr)
    (nr : Cr.Nonempty) (ha : 0 < a) (hY : IsUnit Y)
    (hx : xinv * AdjoinRoot.root _ = 1) (η : ℝ) (η0 : 0 ≤ η) (n : ℕ)
    (lv : ℕ → Level a Y ι κ μ) (lv0 : Level a Y ι κ μ0)
    (hη : ∀ l < n, (#{r ∈ piFinset fun _ : ι => Cr | ¬ (lv l).short r} : ℝ)
      ≤ η * #(piFinset fun _ : ι => Cr))
    (hη0 : (#{r ∈ piFinset fun _ : ι => Cr | ¬ lv0.short r} : ℝ)
      ≤ η * #(piFinset fun _ : ι => Cr))
    (UP : (μ → Rq a Y) →ₗ[K] (κ → K[X])) (U : ℕ → ι → κ → K[X])
    (hU : ∀ l < n, (lv l).u = U l) (hU0 : lv0.u = U n)
    (link : ∀ l < n, ∀ i, UP (xinv ^ (lv l).c i • (lv l).s i) = U (l + 1) i)
    {V : Type*} [AddCommGroup V] [Module K V] (P0 : (μ0 → Rq a Y) →ₗ[K] V) (v : ι → V)
    (hv : ∃ i, v i ≠ P0 (xinv ^ lv0.c i • lv0.s i))
    (P : ℕ → Prover a Y ι κ μ H) (Pl : Prover a Y ι κ μ0 H) (h : H) :
    round Cr xinv lv0 Pl P0 v h (inner Cr xinv lv P UP (U 0) n)
      ≤ (n + 1) * ((1 / #Cr + η) + (2 * a : ℝ) / card F) := by
  set e : ℝ := (1 / #Cr + η) + (2 * a : ℝ) / card F with he
  have e0 : 0 ≤ e := by positivity
  have one : ∀ m z y h, inner Cr xinv lv P UP (U 0) m z y h ≤ 1 := by
    intro m
    induction m with
    | zero => intro z y h; simp only [inner]; split_ifs <;> norm_num
    | succ m ih => intro z y h; exact round_le_one _ _ _ _ _ _ _ _ ih
  have key : ∀ m ≤ n, ∀ z y h, (fun i => y i - phi z.1 z.2 (U m i)) ≠ 0 →
      inner Cr xinv lv P UP (U 0) m z y h ≤ m * e := by
    intro m
    induction m with
    | zero =>
      intro _ z y h hy
      simp only [inner]
      rw [ite_eq_right (fun h0 => hy (by rw [h0]; funext i; simp))]; simp
    | succ m ih =>
      intro hm z y h hy
      refine (round_le Cr xinv sl hr nr ha hY hx (lv m) η (hη m hm) (P m) _ y h ?_ _
        (one m) (m * e) (by positivity) ?_).trans (le_of_eq ?_)
      · simp only [LinearMap.comp_apply, link m hm]; exact hy
      · rw [hU m hm]; exact ih (by omega)
      · rw [he, Nat.cast_succ]; ring
  refine (round_le Cr xinv sl hr nr ha hY hx lv0 η hη0 Pl P0 v h ?_ _
    (one n) (n * e) (by positivity) ?_).trans (le_of_eq ?_)
  · obtain ⟨i, hi⟩ := hv
    exact fun h0 => hi (sub_eq_zero.mp (congrFun h0 i))
  · rw [hU0]; exact key n le_rfl
  · rw [he]; ring
theorem honest_data [Nontrivial K] (ha : 0 < a) (hx : xinv * AdjoinRoot.root _ = 1)
    (lv : Level a Y ι κ μ) :
    ∃ (W Q : (ι → K) → κ → K[X]), ∀ r,
      (∀ p, AdjoinRoot.mk (X ^ a - C Y) (W r p)
        = (lv.A.mulVec (fold a Y xinv r lv.c lv.s) - fold a Y xinv r lv.c lv.e) p) ∧
      (∀ p, (W r p).natDegree < a) ∧ (∀ p, (Q r p).natDegree < a) ∧
      De a Y r lv.c lv.u (W r) (Q r) = 0 := by
  choose W hWd hW using fun (r : ι → K) (p : κ) =>
    reduced_rep ha ((lv.A.mulVec (fold a Y xinv r lv.c lv.s) - fold a Y xinv r lv.c lv.e) p)
  choose Q hQd hQ0 using fun r => honest_Q a Y ha xinv hx lv.A r lv.c lv.hc lv.s lv.e lv.u
    lv.tree (W r) lv.hu (hWd r) (hW r)
  exact ⟨W, Q, fun r => ⟨hW r, hWd r, hQd r, hQ0 r⟩⟩

open Classical in
theorem round_honest (lv : Level a Y ι κ μ) (δ : ℝ)
    (hin : (#{r ∈ piFinset fun _ : ι => Cr |
      ¬ lv.inRange (fold a Y xinv r lv.c lv.s) (fold a Y xinv r lv.c lv.e)} : ℝ) ≤ δ * #(piFinset fun _ : ι => Cr))
    (nr : Cr.Nonempty) (P : Prover a Y ι κ μ H)
    (hS : ∀ h r, P.S h r = fold a Y xinv r lv.c lv.s)
    (hE : ∀ h r, P.E h r = fold a Y xinv r lv.c lv.e)
    (hw : ∀ h r p, AdjoinRoot.mk (X ^ a - C Y) (P.w h r p)
      = (lv.A.mulVec (fold a Y xinv r lv.c lv.s) - fold a Y xinv r lv.c lv.e) p)
    (hwd : ∀ h r p, (P.w h r p).natDegree < a) (hQd : ∀ h r p, (P.Q h r p).natDegree < a)
    (hDe : ∀ h r, De a Y r lv.c lv.u (P.w h r) (P.Q h r) = 0)
    (hy : ∀ h r z, P.y h r z = fun i => phi z.1 z.2 (lv.u i))
    {V : Type*} [AddCommGroup V] [Module K V] (L : (μ → Rq a Y) →ₗ[K] V) (h : H)
    (cont : (κ → K) × K → (ι → K) → H → ℝ)
    (h0 : ∀ z y h, 0 ≤ cont z y h) (b : ℝ) (hb : 0 ≤ b)
    (hcont : ∀ z h', 1 - b ≤ cont z (fun i => phi z.1 z.2 (lv.u i)) h') :
    1 - (b + δ) ≤ round Cr xinv lv P L (fun i => L (xinv ^ lv.c i • lv.s i)) h cont := by
  have nG : (univ : Finset ((κ → K) × K)).Nonempty := ⟨(0, 0), mem_univ _⟩
  unfold round
  refine le_avg _ (piFinset_nonempty.mpr fun _ => nr) _ _ b δ hb
    (fun _ _ => avg_nonneg _ _ fun _ _ => ?_) (fun r _ hr => ?_) hin
  · split_ifs
    · exact h0 _ _ _
    · exact le_rfl
  refine (le_of_eq (by ring)).trans (le_avg _ nG _ (fun _ => False) b 0 hb (fun _ _ => ?_) (fun z _ _ => ?_) (by simp))
  · split_ifs
    · exact h0 _ _ _
    · exact le_rfl
  split_ifs with hc
  · rw [hy h r z]; exact hcont _ _
  · have hfc : FingerprintCheck a Y z.1 z.2 r lv.c (P.y h r z) (P.w h r) (P.Q h r) := by
      rw [hy h r z]
      apply (fingerprint_check_true_iff a Y z.1 z.2 r lv.c lv.u (P.w h r) (P.Q h r)).mpr
      rw [hDe h r]
      simp [phi]
    have hL : L (P.S h r) = ∑ i, r i • L (xinv ^ lv.c i • lv.s i) := by
      rw [hS h r, fold, map_sum]
      exact sum_congr rfl fun i _ => map_smul L _ _
    have hK : ¬ Ker xinv lv r (P.S h r) (P.E h r) := by
      intro hk
      unfold Ker at hk
      rw [hS h r] at hk
      exact hk.2.2.1 (sub_self _)
    have hr1 : lv.inRange (P.S h r) (P.E h r) := by
      rw [hS h r, hE h r]; exact not_not.1 hr
    have hw1 : ∀ p, AdjoinRoot.mk (X ^ a - C Y) (P.w h r p) = (lv.A.mulVec (P.S h r) - P.E h r) p := by
      intro p
      rw [hS h r, hE h r]; exact hw h r p
    exact (hc ⟨hr1, hL, hw1, hwd h r, hQd h r, hfc, hK⟩).elim

open Classical in
/-- If true folds fail the range test on at most a share δ of the challenges, an honest prover of true claims
passes all D = n+1 levels and the last check with probability at least 1 - Dδ. -/
theorem fold_level_honest [Nontrivial K] (nr : Cr.Nonempty) (ha : 0 < a)
    (hx : xinv * AdjoinRoot.root _ = 1) (δ : ℝ) (δ0 : 0 ≤ δ) (n : ℕ)
    (lv : ℕ → Level a Y ι κ μ) (lv0 : Level a Y ι κ μ0)
    (hin : ∀ l < n, (#{r ∈ piFinset fun _ : ι => Cr | ¬ (lv l).inRange
      (fold a Y xinv r (lv l).c (lv l).s) (fold a Y xinv r (lv l).c (lv l).e)} : ℝ) ≤ δ * #(piFinset fun _ : ι => Cr))
    (hin0 : (#{r ∈ piFinset fun _ : ι => Cr | ¬ lv0.inRange
      (fold a Y xinv r lv0.c lv0.s) (fold a Y xinv r lv0.c lv0.e)} : ℝ) ≤ δ * #(piFinset fun _ : ι => Cr))
    (UP : (μ → Rq a Y) →ₗ[K] (κ → K[X])) (U : ℕ → ι → κ → K[X])
    (hU : ∀ l < n, (lv l).u = U l) (hU0 : lv0.u = U n)
    (link : ∀ l < n, ∀ i, UP (xinv ^ (lv l).c i • (lv l).s i) = U (l + 1) i)
    {V : Type*} [AddCommGroup V] [Module K V] (P0 : (μ0 → Rq a Y) →ₗ[K] V) (h : H) :
    ∃ (P : ℕ → Prover a Y ι κ μ H) (Pl : Prover a Y ι κ μ0 H),
      1 - (n + 1) * δ ≤ round Cr xinv lv0 Pl P0 (fun i => P0 (xinv ^ lv0.c i • lv0.s i)) h
        (inner Cr xinv lv P UP (U 0) n) := by
  choose W Q hWQ using fun l => honest_data xinv ha hx (lv l)
  obtain ⟨W0, Q0, hWQ0⟩ := honest_data xinv ha hx lv0
  let P : ℕ → Prover a Y ι κ μ H := fun l =>
    ⟨fun _ r => fold a Y xinv r (lv l).c (lv l).s, fun _ r => fold a Y xinv r (lv l).c (lv l).e,
      fun _ => W l, fun _ => Q l, fun _ r z i => phi z.1 z.2 ((lv l).u i), fun h' _ _ => h'⟩
  let Pl : Prover a Y ι κ μ0 H :=
    ⟨fun _ r => fold a Y xinv r lv0.c lv0.s, fun _ r => fold a Y xinv r lv0.c lv0.e,
      fun _ => W0, fun _ => Q0, fun _ r z i => phi z.1 z.2 (lv0.u i), fun h' _ _ => h'⟩
  refine ⟨P, Pl, ?_⟩
  have pos : ∀ m z y h', 0 ≤ inner Cr xinv lv P UP (U 0) m z y h' := by
    intro m
    induction m with
    | zero => intro z y h'; simp only [inner]; split_ifs <;> norm_num
    | succ m ih => intro z y h'; exact round_nonneg _ _ _ _ _ _ _ _ ih
  have key : ∀ m ≤ n, ∀ z h', 1 - m * δ ≤ inner Cr xinv lv P UP (U 0) m z
      (fun i => phi z.1 z.2 (U m i)) h' := by
    intro m
    induction m with
    | zero => intro _ z h'; simp [inner]
    | succ m ih =>
      intro hm z h'
      have hy : (fun i => phi z.1 z.2 (U (m+1) i))
          = fun i => (phiL z ∘ₗ UP) (xinv ^ (lv m).c i • (lv m).s i) := by
        funext i; rw [LinearMap.comp_apply, link m (by omega) i]; rfl
      show _ ≤ round Cr xinv (lv m) (P m) (phiL z ∘ₗ UP) _ h' (inner Cr xinv lv P UP (U 0) m)
      rw [hy, Nat.cast_succ, add_one_mul]
      refine round_honest Cr xinv (lv m) δ (hin m (by omega)) nr (P m) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ r => (hWQ m r).1) (fun _ r => (hWQ m r).2.1)
        (fun _ r => (hWQ m r).2.2.1) (fun _ r => (hWQ m r).2.2.2) (fun _ _ _ => rfl) _ h' _
        (pos m) _ (by positivity) ?_
      intro z' h''
      rw [hU m (by omega)]
      exact ih (by omega) z' h''
  rw [add_one_mul]
  refine round_honest Cr xinv lv0 δ hin0 nr Pl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ r => (hWQ0 r).1) (fun _ r => (hWQ0 r).2.1)
    (fun _ r => (hWQ0 r).2.2.1) (fun _ r => (hWQ0 r).2.2.2) (fun _ _ _ => rfl) P0 h _
    (pos n) _ (by positivity) ?_
  intro z h'
  rw [hU0]
  exact key n le_rfl z h'

end Glue

/-- X is invertible in R_q when Y is a unit -/
theorem exists_xinv (a : ℕ) (ha : 0 < a) (Y : K) (hY : IsUnit Y) :
    ∃ xinv : Rq a Y, xinv * AdjoinRoot.root _ = 1 := by
  have : IsUnit ((AdjoinRoot.root (X ^ a - C Y : K[X])) ^ a) := by
    rw [root_pow]; exact hY.map _
  exact ((isUnit_pow_iff ha.ne').mp this).exists_left_inv

section Instance

/-- the constant functions σ → F, as a challenge set -/
noncomputable def constCh (σ F : Type*) [Fintype F] : Finset (σ → F) :=
  haveI := Classical.decEq (σ → F); univ.image fun x : F => fun _ : σ => x

theorem mem_constCh {σ F : Type*} [Fintype F] (c : σ → F) :
    c ∈ constCh σ F ↔ ∃ x : F, (fun _ => x) = c := by
  simp only [constCh, mem_image, mem_univ, true_and]

/-- UP s p = C (coefficient 0 of the reduced representative of s (j p)) -/
noncomputable def upC {μ : Type*} (a : ℕ) (Y : K) (hm : (X ^ a - C Y : K[X]).Monic) (j : κ → μ) :
    (μ → Rq a Y) →ₗ[K] (κ → K[X]) where
  toFun t p := C ((AdjoinRoot.modByMonicHom hm (t (j p))).coeff 0)
  map_add' t t' := by funext p; simp
  map_smul' c t := by funext p; simp [Polynomial.smul_eq_C_mul]

theorem upC_apply {μ : Type*} (a : ℕ) (Y : K) (hm : (X ^ a - C Y : K[X]).Monic) (j : κ → μ)
    (t : μ → Rq a Y) (p : κ) :
    upC a Y hm j t p = C ((AdjoinRoot.modByMonicHom hm (t (j p))).coeff 0) := rfl

/-- U 0 = 0, U (m+1) = UP (s m) -/
noncomputable def instU {μ : Type*} {a : ℕ} {Y : K} (UP : (μ → Rq a Y) →ₗ[K] (κ → K[X]))
    (s : ℕ → ι → μ → Rq a Y) : ℕ → ι → κ → K[X]
  | 0 => 0
  | m + 1 => fun i => UP (s m i)

/-- a level with c = 0, short = inRange = True, and e := A s - mk u -/
noncomputable def mkLevel {a : ℕ} {Y : K} {μ : Type*} [Fintype μ] (A : Matrix κ μ (Rq a Y))
    (s : ι → μ → Rq a Y) (u : ι → κ → K[X]) (hu : ∀ i p, (u i p).natDegree < a) :
    Level a Y ι κ μ where
  A := A
  c := fun _ => 0
  s := s
  e := fun i => A.mulVec (s i) - fun p => AdjoinRoot.mk (X ^ a - C Y) (u i p)
  u := u
  short := fun _ => True
  inRange := fun _ _ => True
  hc := fun _ => Nat.zero_le _
  hu := hu
  tree := fun i p => by simp

open Classical in
/-- The hypotheses of fold_level_soundness hold together non-trivially over K = σ → F with constant
challenges, Y = 1, η = 0, arbitrary matrices and leaf data, UP ≠ 0 and a false claim. -/
theorem fold_level_instance {σ F μ μ0 : Type*} [Field F] [Fintype F] [Fintype σ] [Nonempty σ]
    [Fintype μ] [Fintype μ0] [DecidableEq ι] [Nonempty ι] [Nonempty κ] [Nonempty μ]
    (a : ℕ) (ha : 0 < a) (n : ℕ)
    (A : ℕ → Matrix κ μ (Rq a (1 : σ → F))) (A0 : Matrix κ μ0 (Rq a (1 : σ → F)))
    (s : ℕ → ι → μ → Rq a (1 : σ → F)) (s0 : ι → μ0 → Rq a (1 : σ → F))
    (P0 : (μ0 → Rq a (1 : σ → F)) →ₗ[σ → F] (σ → F)) :
    UnitDiff (constCh σ F) ∧ (constCh σ F).Nonempty ∧ IsUnit (1 : σ → F) ∧
    ∃ (xinv : Rq a (1 : σ → F)) (lv : ℕ → Level a (1 : σ → F) ι κ μ)
      (lv0 : Level a (1 : σ → F) ι κ μ0)
      (UP : (μ → Rq a (1 : σ → F)) →ₗ[σ → F] (κ → (σ → F)[X])) (U : ℕ → ι → κ → (σ → F)[X])
      (v : ι → σ → F),
      xinv * AdjoinRoot.root _ = 1 ∧
      (∀ l, (lv l).A = A l ∧ (lv l).s = s l) ∧ lv0.A = A0 ∧ lv0.s = s0 ∧
      (∀ l < n, (#{r ∈ piFinset fun _ : ι => constCh σ F | ¬ (lv l).short r} : ℝ)
        ≤ 0 * #(piFinset fun _ : ι => constCh σ F)) ∧
      (#{r ∈ piFinset fun _ : ι => constCh σ F | ¬ lv0.short r} : ℝ)
        ≤ 0 * #(piFinset fun _ : ι => constCh σ F) ∧
      UP ≠ 0 ∧ (∀ l < n, (lv l).u = U l) ∧ lv0.u = U n ∧
      (∀ l < n, ∀ i, UP (xinv ^ (lv l).c i • (lv l).s i) = U (l + 1) i) ∧
      ∃ i, v i ≠ P0 (xinv ^ lv0.c i • lv0.s i) := by
  have hm : (X ^ a - C (1 : σ → F)).Monic := monic_X_pow_sub_C _ ha.ne'
  obtain ⟨xinv, hx⟩ := exists_xinv a ha (1 : σ → F) isUnit_one
  obtain ⟨j⟩ : Nonempty (κ → μ) := inferInstance
  have h2 : AdjoinRoot.modByMonicHom hm (1 : Rq a (1 : σ → F)) = 1 := by
    have e1 : (1 : Rq a (1 : σ → F)) = AdjoinRoot.mk (X ^ a - C (1 : σ → F)) 1 := (map_one _).symm
    rw [e1, AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff hm, degree_one,
      degree_X_pow_sub_C ha]
    exact_mod_cast ha
  have hUP : upC a (1 : σ → F) hm j ≠ 0 := by
    intro h
    have h1 := congrFun (LinearMap.congr_fun h (fun _ : μ => (1 : Rq a (1 : σ → F))))
      (Classical.arbitrary κ)
    simp only [upC_apply, LinearMap.zero_apply, Pi.zero_apply, C_eq_zero] at h1
    rw [h2, coeff_one_zero] at h1
    exact one_ne_zero h1
  have hdeg : ∀ m i p, (instU (upC a (1 : σ → F) hm j) s m i p).natDegree < a := by
    intro m i p
    cases m <;> simpa [instU, upC_apply] using ha
  refine ⟨?_, ⟨fun _ => 0, (mem_constCh _).mpr ⟨0, rfl⟩⟩, isUnit_one, xinv,
    fun l => mkLevel (A l) (s l) (instU (upC a (1 : σ → F) hm j) s l) (hdeg l),
    mkLevel A0 s0 (instU (upC a (1 : σ → F) hm j) s n) (hdeg n), upC a (1 : σ → F) hm j,
    instU (upC a (1 : σ → F) hm j) s, fun i => P0 (s0 i) + 1,
    hx, fun _ => ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_, hUP, fun _ _ => rfl, rfl, ?_, ?_⟩
  · intro c hc c' hc' hne
    obtain ⟨x, rfl⟩ := (mem_constCh c).mp hc
    obtain ⟨y, rfl⟩ := (mem_constCh c').mp hc'
    have hxy : x - y ≠ 0 := fun h => hne (by rw [sub_eq_zero.mp h])
    refine isUnit_iff_exists_inv.mpr ⟨fun _ => (x - y)⁻¹, funext fun t => ?_⟩
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    exact mul_inv_cancel₀ hxy
  · intro l _
    rw [filter_false_of_mem fun r _ h => h trivial]
    simp
  · rw [filter_false_of_mem fun r _ h => h trivial]
    simp
  · intro l _ i
    simp [mkLevel, instU]
  · exact ⟨Classical.arbitrary ι, by simp [mkLevel]⟩

end Instance

end InheritedNames.LateFingerprints
#print axioms InheritedNames.LateFingerprints.coin_count
#print axioms InheritedNames.LateFingerprints.phi_count
#print axioms InheritedNames.LateFingerprints.mk_De
#print axioms InheritedNames.LateFingerprints.fingerprint_check_true_iff
#print axioms InheritedNames.LateFingerprints.kernel_or_defect
#print axioms InheritedNames.LateFingerprints.written_value_false
#print axioms InheritedNames.LateFingerprints.fingerprint_pass_count
#print axioms InheritedNames.LateFingerprints.honest_Q
#print axioms InheritedNames.LateFingerprints.phi_known_forges
#print axioms InheritedNames.LateFingerprints.round_le
#print axioms InheritedNames.LateFingerprints.fold_level_soundness
#print axioms InheritedNames.LateFingerprints.exists_xinv
#print axioms InheritedNames.LateFingerprints.le_avg
#print axioms InheritedNames.LateFingerprints.reduced_rep
#print axioms InheritedNames.LateFingerprints.fold_level_instance
#print axioms InheritedNames.LateFingerprints.fibre_count_add
#print axioms InheritedNames.LateFingerprints.slot_count
#print axioms InheritedNames.LateFingerprints.gam_count
#print axioms InheritedNames.LateFingerprints.fold_level_honest
