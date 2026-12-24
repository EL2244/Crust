import Mathlib
/-! The state proof: the challenges tau and z, in both directions, the transposition of bits and the last message. Any field. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Finset Polynomial Lagrange
namespace StateLeaf
variable {K : Type*} [Field K] [DecidableEq K]

lemma roots_le (G : K[X]) (hG : G ≠ 0) (S : Finset K) (h : ∀ z ∈ S, G.eval z = 0) :
    #S ≤ G.natDegree :=
  card_le_degree_of_subset_roots fun z hz => (mem_roots hG).2 (h z hz)

lemma nodal_ne {A : Finset K} {z : K} (h : z ∉ A) : (nodal A id).eval z ≠ 0 :=
  eval_nodal_not_at_node fun i hi e => h (by rw [e]; exact hi)

/-- **Residue step.** Disjoint simple pole sets; one nonzero residue: for EVERY sent Q the identity
Q = pad + NA/ZA + NB/ZB holds at ≤ d points outside A ∪ B. -/
theorem residue (A B : Finset K) (hAB : Disjoint A B) (Q pad NA NB : K[X]) (d : ℕ)
    (h1 : #A + #B + max Q.natDegree pad.natDegree ≤ d) (h2 : #B + NA.natDegree ≤ d)
    (h3 : #A + NB.natDegree ≤ d)
    (hv : (∃ a ∈ A, NA.eval a ≠ 0) ∨ ∃ b ∈ B, NB.eval b ≠ 0) (S : Finset K)
    (hS : ∀ z ∈ S, z ∉ A ∧ z ∉ B ∧ Q.eval z =
      pad.eval z + NA.eval z / (nodal A id).eval z + NB.eval z / (nodal B id).eval z) : #S ≤ d := by
  set G := nodal A id * nodal B id * (Q - pad) - nodal B id * NA - nodal A id * NB with hG
  have hne : G ≠ 0 := by
    intro h0
    rcases hv with ⟨a, ha, hn⟩ | ⟨b, hb, hn⟩
    · have := congrArg (eval a) h0
      have e : (nodal A id).eval a = 0 := eval_nodal_at_node (v := id) ha
      simp [hG, e, hn, nodal_ne (disjoint_left.1 hAB ha)] at this
    · have := congrArg (eval b) h0
      have e : (nodal B id).eval b = 0 := eval_nodal_at_node (v := id) hb
      simp [hG, e, hn, nodal_ne (disjoint_right.1 hAB hb)] at this
  refine (roots_le G hne S ?_).trans ?_
  · intro z hz
    obtain ⟨a, b, c⟩ := hS z hz
    have := nodal_ne a; have := nodal_ne b
    simp only [hG, eval_sub, eval_mul, c]; field_simp; ring
  · have a := natDegree_nodal (s := A) (v := (id : K → K))
    have b := natDegree_nodal (s := B) (v := (id : K → K))
    have c1 := natDegree_mul_le (p := nodal A id * nodal B id) (q := Q - pad)
    have c2 := natDegree_mul_le (p := nodal A id) (q := nodal B id)
    have c3 := natDegree_sub_le Q pad
    have c4 := natDegree_mul_le (p := nodal B id) (q := NA)
    have c5 := natDegree_mul_le (p := nodal A id) (q := NB)
    have c6 := natDegree_sub_le (nodal A id * nodal B id * (Q - pad)) (nodal B id * NA)
    have c7 := natDegree_sub_le (nodal A id * nodal B id * (Q - pad) - nodal B id * NA) (nodal A id * NB)
    rw [hG]; omega

/-- power batching: a nonzero error vector of length n+1 dies at ≤ n coins. -/
theorem power_batch {n : ℕ} (e : Fin (n+1) → K) (he : e ≠ 0) :
    ∃ Bad : Finset K, #Bad ≤ n ∧ ∀ τ ∉ Bad, ∑ i : Fin (n+1), τ ^ (i:ℕ) * e i ≠ 0 := by
  set p : K[X] := ∑ i : Fin (n+1), monomial i (e i) with hp
  have hne : p ≠ 0 := by
    intro h0; apply he; funext i
    have := congrArg (coeff · i) h0
    simpa [hp, coeff_monomial, Fin.val_inj] using this
  refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' p).trans ?_), ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
    omega
  · intro τ h h0; apply h
    rw [Multiset.mem_toFinset, mem_roots hne]
    simp only [IsRoot.def, hp, eval_finset_sum, eval_monomial]
    simpa [mul_comm] using h0

/-- masked interpolant: sum L_j val_j + Z m -/
noncomputable def masked (A : Finset K) (val : K → K) (m : K) : K[X] :=
  interpolate A id val + C m * nodal A id

lemma masked_eval {A : Finset K} (val : K → K) (m : K) {a} (h : a ∈ A) :
    (masked A val m).eval a = val a := by
  have e : (nodal A id).eval a = 0 := eval_nodal_at_node (v := id) h
  have e2 := eval_interpolate_at_node (v := id) val (Set.injOn_id _) h
  simp only [id] at e2
  simp only [masked, eval_add, eval_mul, e, e2]; simp

lemma masked_deg (A : Finset K) (val : K → K) (m : K) : (masked A val m).natDegree ≤ #A := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_le_of_degree_le (degree_interpolate_lt val (Set.injOn_id _)).le
  · exact (natDegree_C_mul_le _ _).trans natDegree_nodal.le

lemma eval_aeval {ι : Type*} (f : ι → K[X]) (R : MvPolynomial ι K) (a : K) :
    (MvPolynomial.aeval f R).eval a = MvPolynomial.eval (fun i => (f i).eval a) R := by
  induction R using MvPolynomial.induction_on <;> simp [*]

/-- **Coins tau and z.** A side: 128 quadratic cell relations RA i in masked
interpolants on |A| = K1 ≥ 255; B side: quadratic rows on ports, |B| = 128,
each with a coin and a step set. If a cell relation fails at a word or a (step, coin) sum is nonzero,
then off 127 values of tau every Q of degree ≤ K1 passes at ≤ 2 K1 + 128 points z. -/
theorem sound_tau_z {ι κ ρ : Type*} [Fintype ρ] (A B : Finset K) (hAB : Disjoint A B) (K1 : ℕ)
    (hA : #A = K1) (hB : #B = 128) (hK : 255 ≤ K1)
    (vA : ι → K → K) (mA : ι → K) (vB : κ → K → K) (mB : κ → K) (pad : K[X]) (hp : pad.natDegree ≤ K1)
    (RA : Fin 128 → MvPolynomial ι K) (hRA : ∀ i, (RA i).totalDegree ≤ 2)
    (RB : ρ → MvPolynomial κ K) (hRB : ∀ r, (RB r).totalDegree ≤ 2)
    (coin : ρ → Fin 128) (steps : ρ → Finset K) (hst : ∀ r, steps r ⊆ B)
    (hv : (∃ a ∈ A, ∃ i, MvPolynomial.eval (fun v => vA v a) (RA i) ≠ 0) ∨
      ∃ s ∈ B, ∃ c, ∑ r with coin r = c ∧ s ∈ steps r, MvPolynomial.eval (fun v => vB v s) (RB r) ≠ 0) :
    ∃ Bad : Finset K, #Bad ≤ 127 ∧ ∀ τ ∉ Bad, ∀ Q : K[X], Q.natDegree ≤ K1 → ∀ S : Finset K,
      (∀ z ∈ S, z ∉ A ∧ z ∉ B ∧ Q.eval z = pad.eval z
        + (∑ i : Fin 128, τ ^ (i:ℕ) * MvPolynomial.eval (fun v => (masked A (vA v) (mA v)).eval z) (RA i))
            / (nodal A id).eval z
        + (∑ r, τ ^ (coin r : ℕ) * ((∑ s ∈ steps r, (Lagrange.basis B id s).eval z) *
            MvPolynomial.eval (fun v => (masked B (vB v) (mB v)).eval z) (RB r))) / (nodal B id).eval z) →
      #S ≤ 2 * K1 + 128 := by
  let NA : K → K[X] := fun τ => ∑ i : Fin 128, C (τ ^ (i:ℕ)) *
    MvPolynomial.aeval (fun v => masked A (vA v) (mA v)) (RA i)
  let NB : K → K[X] := fun τ => ∑ r, C (τ ^ (coin r : ℕ)) * ((∑ s ∈ steps r, Lagrange.basis B id s) *
    MvPolynomial.aeval (fun v => masked B (vB v) (mB v)) (RB r))
  have dA : ∀ τ, (NA τ).natDegree ≤ 2 * K1 := fun τ =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans
      (MvPolynomial.aeval_natDegree_le _ (hRA i) _ fun v => hA ▸ masked_deg _ _ _)
  have dB : ∀ τ, (NB τ).natDegree ≤ 127 + 2 * 128 := fun τ =>
    natDegree_sum_le_of_forall_le _ _ fun r _ => (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (add_le_add
        (natDegree_sum_le_of_forall_le _ _ fun s hs => by
          rw [natDegree_basis (Set.injOn_id _) (hst r hs), hB])
        (MvPolynomial.aeval_natDegree_le _ (hRB r) _ fun v => hB ▸ masked_deg _ _ _)))
  have key : ∃ Bad : Finset K, #Bad ≤ 127 ∧ ∀ τ ∉ Bad,
      (∃ a ∈ A, (NA τ).eval a ≠ 0) ∨ ∃ b ∈ B, (NB τ).eval b ≠ 0 := by
    rcases hv with ⟨a, ha, i, hi⟩ | ⟨s, hs, c, hc⟩
    · obtain ⟨Bad, h1, h2⟩ := power_batch (n := 127)
        (fun i => MvPolynomial.eval (fun v => vA v a) (RA i)) (fun h => hi (congrFun h i))
      refine ⟨Bad, h1, fun τ h => Or.inl ⟨a, ha, ?_⟩⟩
      simpa only [NA, eval_finset_sum, eval_mul, eval_C, eval_aeval, masked_eval _ _ ha] using h2 τ h
    · obtain ⟨Bad, h1, h2⟩ := power_batch (n := 127)
        (fun c => ∑ r with coin r = c ∧ s ∈ steps r, MvPolynomial.eval (fun v => vB v s) (RB r))
        (fun h => hc (congrFun h c))
      refine ⟨Bad, h1, fun τ h => Or.inr ⟨s, hs, ?_⟩⟩
      have hb : ∀ r, ∑ x ∈ steps r, (Lagrange.basis B id x).eval s = if s ∈ steps r then 1 else 0 := by
        intro r
        rw [← sum_ite_eq (steps r) s (fun _ => (1:K))]
        apply sum_congr rfl; intro x hx
        split_ifs with e
        · subst e; exact eval_basis_self (v := id) (Set.injOn_id _) hs
        · exact eval_basis_of_ne (v := id) (Ne.symm e) hs
      convert h2 τ h using 1
      simp only [NB, eval_finset_sum, eval_mul, eval_C, eval_aeval, masked_eval _ _ hs, hb,
        sum_filter, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro r _
      by_cases e : s ∈ steps r <;> simp [e]
  obtain ⟨Bad, h1, h2⟩ := key
  refine ⟨Bad, h1, fun τ h Q hQ S hS => residue A B hAB Q pad (NA τ) (NB τ) _ (by omega)
    (by have := dA τ; omega) (by have := dB τ; omega) (h2 τ h) S ?_⟩
  intro z hz
  simpa only [NA, NB, eval_finset_sum, eval_mul, eval_C, eval_aeval] using hS z hz

lemma quot {A : Finset K} {N : K[X]} (h : ∀ a ∈ A, N.eval a = 0) {d : ℕ} (hd : N.natDegree ≤ #A + d) :
    ∃ q : K[X], q.natDegree ≤ d ∧ ∀ z ∉ A, q.eval z = N.eval z / (nodal A id).eval z := by
  obtain ⟨q, rfl⟩ : nodal A id ∣ N := by
    rw [nodal]
    exact prod_dvd_of_coprime (fun a _ b _ hab => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit)
      fun a ha => dvd_iff_isRoot.2 (h a ha)
  refine ⟨q, ?_, fun z hz => by rw [eval_mul, mul_div_cancel_left₀ _ (nodal_ne hz)]⟩
  by_cases hq : q = 0
  · simp [hq]
  · rw [natDegree_mul nodal_ne_zero hq, natDegree_nodal] at hd; omega

/-- **The honest prover passes.** If every cell relation holds and every (step, coin) sum is zero, then for every tau
some Q of degree ≤ K1 passes the check of sound_tau_z at every z outside A and B. -/
theorem complete_tau_z {ι κ ρ : Type*} [Fintype ρ] (A B : Finset K) (K1 : ℕ)
    (hA : #A = K1) (hB : #B = 128) (hK : 255 ≤ K1)
    (vA : ι → K → K) (mA : ι → K) (vB : κ → K → K) (mB : κ → K) (pad : K[X]) (hp : pad.natDegree ≤ K1)
    (RA : Fin 128 → MvPolynomial ι K) (hRA : ∀ i, (RA i).totalDegree ≤ 2)
    (RB : ρ → MvPolynomial κ K) (hRB : ∀ r, (RB r).totalDegree ≤ 2)
    (coin : ρ → Fin 128) (steps : ρ → Finset K) (hst : ∀ r, steps r ⊆ B)
    (h1 : ∀ a ∈ A, ∀ i, MvPolynomial.eval (fun v => vA v a) (RA i) = 0)
    (h2 : ∀ s ∈ B, ∀ c, ∑ r with coin r = c ∧ s ∈ steps r, MvPolynomial.eval (fun v => vB v s) (RB r) = 0) (τ : K) :
    ∃ Q : K[X], Q.natDegree ≤ K1 ∧ ∀ z ∉ A, z ∉ B → Q.eval z = pad.eval z
        + (∑ i : Fin 128, τ ^ (i:ℕ) * MvPolynomial.eval (fun v => (masked A (vA v) (mA v)).eval z) (RA i))
            / (nodal A id).eval z
        + (∑ r, τ ^ (coin r : ℕ) * ((∑ s ∈ steps r, (Lagrange.basis B id s).eval z) *
            MvPolynomial.eval (fun v => (masked B (vB v) (mB v)).eval z) (RB r))) / (nodal B id).eval z := by
  obtain ⟨qa, da, ea⟩ := quot (A := A) (d := K1) (N := ∑ i : Fin 128, C (τ ^ (i:ℕ)) *
      MvPolynomial.aeval (fun v => masked A (vA v) (mA v)) (RA i))
    (fun a ha => by simp only [eval_finset_sum, eval_mul, eval_C, eval_aeval, masked_eval _ _ ha, h1 a ha,
      mul_zero, sum_const_zero])
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans
      ((MvPolynomial.aeval_natDegree_le _ (hRA i) _ fun v => masked_deg _ _ _).trans (by omega)))
  obtain ⟨qb, db, eb⟩ := quot (A := B) (d := 255) (N := ∑ r, C (τ ^ (coin r : ℕ)) *
      ((∑ s ∈ steps r, Lagrange.basis B id s) * MvPolynomial.aeval (fun v => masked B (vB v) (mB v)) (RB r)))
    (fun s hs => by
      have hb : ∀ r, ∑ x ∈ steps r, (Lagrange.basis B id x).eval s = if s ∈ steps r then 1 else 0 := by
        intro r
        rw [← sum_ite_eq (steps r) s (fun _ => (1:K))]
        apply sum_congr rfl; intro x hx
        split_ifs with e
        · subst e; exact eval_basis_self (v := id) (Set.injOn_id _) hs
        · exact eval_basis_of_ne (v := id) (Ne.symm e) hs
      have : ∑ c : Fin 128, τ ^ (c:ℕ) *
          ∑ r with coin r = c ∧ s ∈ steps r, MvPolynomial.eval (fun v => vB v s) (RB r) = 0 := by simp [h2 s hs]
      convert this using 1
      simp only [eval_finset_sum, eval_mul, eval_C, eval_aeval, masked_eval _ _ hs, hb, sum_filter, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro r _
      by_cases e : s ∈ steps r <;> simp [e])
    (natDegree_sum_le_of_forall_le _ _ fun r _ => (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans ((add_le_add (b := 127) (d := 2 * 128)
        (natDegree_sum_le_of_forall_le _ _ fun s hs => by
          rw [natDegree_basis (Set.injOn_id _) (hst r hs), hB])
        (MvPolynomial.aeval_natDegree_le _ (hRB r) _ fun v => hB ▸ masked_deg _ _ _)).trans (by omega))))
  refine ⟨pad + qa + qb, (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hp da))
    (by omega)), fun z ha hb => ?_⟩
  simp only [eval_add, ea z ha, eb z hb, eval_finset_sum, eval_mul, eval_C, eval_aeval]

section bits
variable {k E F U Cc J : Type*} [CommRing k] [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
  [Fintype U] [Fintype Cc] [Fintype J]
open Module
/-- y_c = sum_u CB[u] bit_c(b_u) -/
noncomputable def flip (X : Basis Cc k E) (CB : Basis U k F) (b : U → E) (c : Cc) : F :=
  ∑ u, X.repr (b u) c • CB u

lemma flip_repr (X : Basis Cc k E) (CB : Basis U k F) (b : U → E) (c u) :
    CB.repr (flip X CB b c) u = X.repr (b u) c := by
  rw [flip, Basis.repr_sum_self]

theorem flip_flip (X : Basis Cc k E) (CB : Basis U k F) (b : U → E) : flip CB X (flip X CB b) = b := by
  funext u; simp only [flip.eq_1 CB, flip_repr, Basis.sum_repr]

/-- b ↔ (y_c) is a bijection from U → E to Cc → F. -/
theorem flip_bij (X : Basis Cc k E) (CB : Basis U k F) : Function.Bijective (flip X CB) :=
  Function.bijective_iff_has_inverse.2 ⟨flip CB X, flip_flip X CB, flip_flip CB X⟩

/-- b is the true fold sum_j wt_j bit_u(w_j) iff every y_c is sum_j bit_c(wt_j) w_j. -/
theorem flip_fold (X : Basis Cc k E) (CB : Basis U k F) (wt : J → E) (w : J → F) (b : U → E) :
    (∀ c, flip X CB b c = ∑ j, X.repr (wt j) c • w j) ↔ ∀ u, b u = ∑ j, CB.repr (w j) u • wt j := by
  have : flip X CB (fun u => ∑ j, CB.repr (w j) u • wt j) = fun c => ∑ j, X.repr (wt j) c • w j := by
    funext c; apply CB.ext_elem; intro u
    simp [flip_repr, mul_comm]
  rw [← funext_iff, ← funext_iff, ← this]
  exact (flip_bij X CB).1.eq_iff

/-- err_i = sum CB[u] (bit error) vanishes iff all bit errors do. -/
theorem pack_zero (CB : U → E) (h : LinearIndependent k CB) (e : U → k) :
    ∑ u, e u • CB u = 0 ↔ e = 0 :=
  ⟨fun h0 => funext (Fintype.linearIndependent_iff.1 h e h0), fun h0 => by simp [h0]⟩
end bits

/-- last coin: in a basis X_I (I<D) of polynomials of degree < D, two different coefficient
vectors agree on < D points. -/
theorem last_coin {D : ℕ} (XI : Fin D → K[X]) (hl : LinearIndependent K XI)
    (hd : ∀ I, (XI I).natDegree < D) (y y' : Fin D → K) (h : y ≠ y') (S : Finset K)
    (hS : ∀ x ∈ S, ∑ I, (XI I).eval x * y I = ∑ I, (XI I).eval x * y' I) : #S < D := by
  have hne : ∑ I, (y - y') I • XI I ≠ 0 := fun h0 => h (sub_eq_zero.1 ((pack_zero XI hl _).1 h0))
  obtain ⟨I0, -⟩ := Function.ne_iff.1 h
  have := I0.2
  have hdeg : (∑ I, (y - y') I • XI I).natDegree ≤ D - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun I _ => (natDegree_smul_le _ _).trans (by have := hd I; omega)
  have := roots_le _ hne S fun x hx => by
    have := hS x hx
    simp only [eval_finset_sum, eval_smul, Pi.sub_apply, smul_eq_mul, sub_mul, sum_sub_distrib]
    simp only [mul_comm (eval x _)] at this
    rw [this, sub_self]
  omega

/-- without disjointness the residue step fails: A = B = {0}, NA = 1, NB = -1. -/
example (z : ℚ) : (0:ℚ[X]).eval z = (0:ℚ[X]).eval z + (1:ℚ[X]).eval z / (nodal {0} id).eval z
    + (-1:ℚ[X]).eval z / (nodal {0} id).eval z := by simp [neg_div]

#print axioms residue
#print axioms sound_tau_z
#print axioms complete_tau_z
#print axioms flip_bij
#print axioms flip_fold
#print axioms last_coin
end StateLeaf
