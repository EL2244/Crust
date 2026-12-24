import Mathlib
/-! Monomial test, rank recurrence and routing; the running-product clause; shift claim. -/
open Polynomial Finset
namespace InheritedNames.MonomialRouting

/-- The monomial test of Boneh and Chen (LatticeFold+, ePrint 2025/247, Lemma 2.1): if 2 ≠ 0, then
e(X)^2 = e(X^2) forces 0 or a monomial. -/
theorem monomial_test {R : Type*} [CommRing R] [IsDomain R] (h2 : (2:R) ≠ 0) (e : R[X])
    (h : e ^ 2 = expand R 2 e) : e = 0 ∨ e = X ^ e.natDegree := by
  by_cases h0 : e = 0
  · exact Or.inl h0
  right
  have hl : e.leadingCoeff = 1 := by
    have h1 := congrArg leadingCoeff h
    rw [leadingCoeff_pow, leadingCoeff_expand (by norm_num)] at h1
    have hne : e.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h0
    apply mul_left_cancel₀ hne
    rw [mul_one, ← sq]; exact h1
  set n := e.natDegree with hn
  have he : e = X ^ n + e.eraseLead := by
    have := eraseLead_add_C_mul_X_pow e
    rw [hl, C_1, one_mul] at this
    rw [add_comm]; exact this.symm
  set r := e.eraseLead with hr
  by_cases hr0 : r = 0
  · rw [he, hr0, add_zero]
  exfalso
  have hlt : r.natDegree < n := by
    rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero e with h | h
    · exact h
    · exact absurd h hr0
  have key : C 2 * (r * X ^ n) + r ^ 2 = expand R 2 r := by
    have h' : (X ^ n + r) ^ 2 = expand R 2 (X ^ n + r) := by rw [← he]; exact h
    rw [map_add, map_pow, expand_X] at h'
    have c2 : (C 2 : R[X]) = 2 := rfl
    rw [c2]
    linear_combination h'
  have hc := congrArg (fun p => coeff p (r.natDegree + n)) key
  simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow] at hc
  rw [coeff_eq_zero_of_natDegree_lt (p := r ^ 2) (by rw [natDegree_pow]; omega),
    coeff_eq_zero_of_natDegree_lt (p := expand R 2 r) (by rw [natDegree_expand]; omega), add_zero] at hc
  exact (mul_ne_zero h2 (leadingCoeff_ne_zero.mpr hr0)) hc

/-- the test says nothing in characteristic 2 over F_2. -/
theorem monomial_test_char2 : ((1 + X : (ZMod 2)[X])) ^ 2 = expand (ZMod 2) 2 (1 + X) := by
  rw [map_add, map_one, expand_X]
  have : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination X * this

section rec
variable {K : Type*} [CommRing K]
/-- the rank-recurrence polynomial in y (also the running-product clause in g). -/
noncomputable def rank_poly (N : ℕ) (W P : ℕ → K) (u : K) : K[X] :=
  (∑ j ∈ range N, X ^ j * C (W j) * (X * C (P j) - 1)) - (X ^ N * C u - 1)

lemma rank_poly_deg (N : ℕ) (W P : ℕ → K) (u : K) : (rank_poly N W P u).natDegree ≤ N := by
  unfold rank_poly
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have := mem_range.mp hj
    have h : (X ^ j * C (W j) * (X * C (P j) - 1) : K[X]).natDegree ≤ j + 1 := by compute_degree
    omega
  · compute_degree

lemma rank_poly_succ (N : ℕ) (W P : ℕ → K) (u : K) :
    rank_poly (N+1) W P u = rank_poly N W P (W N) + C (W N * P N - u) * X ^ (N+1) := by
  unfold rank_poly; rw [sum_range_succ, C_sub, C_mul]; ring

theorem rank_rec (N : ℕ) (W P : ℕ → K) (u : K) (h : rank_poly N W P u = 0) :
    u = ∏ i ∈ range N, P i ∧ ∀ j < N, W j = ∏ i ∈ range j, P i := by
  induction N generalizing u with
  | zero =>
    have := congrArg (fun p => coeff p 0) h
    simp [rank_poly] at this
    exact ⟨by simp; linear_combination -this, by simp⟩
  | succ N ih =>
    rw [rank_poly_succ] at h
    have hc := congrArg (fun p => coeff p (N+1)) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, if_true, mul_one, coeff_zero] at hc
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (rank_poly_deg ..) (Nat.lt_succ_self N)), zero_add] at hc
    rw [hc, C_0, zero_mul, add_zero] at h
    obtain ⟨h1, h2⟩ := ih _ h
    refine ⟨by rw [prod_range_succ, ← h1]; linear_combination -hc, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact h2 j h
    · exact h1

/-- completeness of the rank recurrence. -/
theorem rank_rec_complete (N : ℕ) (P : ℕ → K) :
    rank_poly N (fun j => ∏ i ∈ range j, P i) P (∏ i ∈ range N, P i) = 0 := by
  induction N with
  | zero => simp [rank_poly]
  | succ N ih => rw [rank_poly_succ, ih, prod_range_succ]; simp

/-- shift claim: sum g^j m'_j = g sum g^j m_j forces m'_0=0, m'_(j+1)=m_j, and the LAST m = 0. -/
theorem shift_claim (N : ℕ) (m' m : ℕ → K)
    (h : ∑ j ∈ range (N+1), (C (m' j) * X ^ j - C (m j) * X ^ (j+1)) = (0 : K[X])) :
    m' 0 = 0 ∧ (∀ j < N, m' (j+1) = m j) ∧ m N = 0 := by
  have hc := fun k => congrArg (fun p => coeff p k) h
  simp only [finset_sum_coeff, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_zero, sum_sub_distrib,
    mul_ite, mul_one, mul_zero] at hc
  refine ⟨by simpa using hc 0, fun j hj => ?_, by simpa using hc (N+1)⟩
  have := hc (j+1)
  simp [hj, hj.le] at this
  exact sub_eq_zero.mp this
end rec

section count
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem roots_le (p : K[X]) (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d) :
    (univ.filter fun y => p.eval y = 0).card ≤ d := by
  refine le_trans ?_ ((card_roots' p).trans hd)
  refine le_trans (card_le_card ?_) (Multiset.toFinset_card_le p.roots)
  intro y hy
  simp at hy ⊢
  exact ⟨hp, hy⟩

/-- challenge y: at most N bad values. -/
theorem bad_y (N : ℕ) (W P : ℕ → K) (u : K) (h : rank_poly N W P u ≠ 0) :
    (univ.filter fun y => (rank_poly N W P u).eval y = 0).card ≤ N := roots_le _ h (rank_poly_deg ..)

/-- challenge mu: at most one bad value; each half holds alone. -/
theorem bad_mu (s s' v v' : K) (h : ¬ (s = v ∧ s' = v')) :
    (univ.filter fun mu => s + mu * s' = v + mu * v').card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  simp at hx hy
  by_contra hne
  have h1 : (x - y) * (s' - v') = 0 := by linear_combination hx - hy
  have h2 : s' = v' := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne))
  exact h ⟨by rw [h2] at hx; linear_combination hx, h2⟩

/-- challenges (a, eta): position i has weight a^(c*i), cells are the coefficients of p i. -/
theorem bad_a_eta (n c d : ℕ) (hc : 0 < c) (p : ℕ → K[X]) (hd : ∀ i < n, (p i).natDegree ≤ d)
    (h : ∃ i < n, p i ≠ 0) (φ : K ≃ K) :
    (univ.filter fun z : K × K => ∑ i ∈ range n, φ z.1 ^ (c * i) * (p i).eval z.2 = 0).card
      ≤ (c * (n-1) + d) * Fintype.card K := by
  obtain ⟨i0, hi0, hp⟩ := h
  set B := univ.filter fun y => (p i0).eval y = 0
  have hB : B.card ≤ d := roots_le _ hp (hd _ hi0)
  set S := univ.filter fun z : K × K => ∑ i ∈ range n, φ z.1 ^ (c * i) * (p i).eval z.2 = 0
  have h1 : (S.filter fun z => z.2 ∈ B).card ≤ d * Fintype.card K := by
    calc _ ≤ (univ ×ˢ B : Finset (K × K)).card := card_le_card (by intro z hz; simp only [mem_filter] at hz; exact mem_product.mpr ⟨mem_univ _, hz.2⟩)
      _ = Fintype.card K * B.card := by simp
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hB
  have h2 : (S.filter fun z => ¬ z.2 ∈ B).card ≤ c * (n-1) * Fintype.card K := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _) _ ?_
    intro η _
    by_cases hη : η ∈ B
    · have : ((S.filter fun z => ¬ z.2 ∈ B).filter fun z => z.2 = η) = ∅ := by
        ext z; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨⟨_, h⟩, rfl⟩; exact h hη
      simp [this]
    · let Q : K[X] := ∑ i ∈ range n, C ((p i).eval η) * X ^ (c * i)
      have hQ : Q ≠ 0 := by
        intro h0
        have := congrArg (fun p => coeff p (c * i0)) h0
        simp [Q, finset_sum_coeff, coeff_C_mul, coeff_X_pow, hc.ne', hi0] at this
        exact hη (by simp [B, this])
      have hQd : Q.natDegree ≤ c * (n-1) :=
        natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans
          (Nat.mul_le_mul_left _ (by have := mem_range.mp hi; omega))
      refine le_trans ?_ (roots_le Q hQ hQd)
      refine card_le_card_of_injOn (fun z => φ z.1) ?_ ?_
      · intro z hz
        simp only [coe_filter, mem_filter, S, mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
        obtain ⟨⟨h, _⟩, rfl⟩ := hz
        simp only [Q, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
        rw [← h]; exact sum_congr rfl fun _ _ => mul_comm _ _
      · intro z hz w hw h
        simp only [coe_filter, Set.mem_setOf_eq] at hz hw
        exact Prod.ext (φ.injective h) (hz.2.trans hw.2.symm)
  have := card_filter_add_card_filter_not (s := S) (fun z => z.2 ∈ B)
  rw [add_mul]; omega
end count

section route
/-- O|σ : the selected positions in order, zero padded. -/
def sel {V : Type*} [Zero V] (σ : ℕ → Bool) (O : ℕ → V) (n i : ℕ) : V :=
  (((List.range n).filter σ).map O).getD i 0
def rank (σ : ℕ → Bool) (t : ℕ) : ℕ := ((List.range t).filter σ).length

lemma rank_succ (σ : ℕ → Bool) (t : ℕ) : rank σ (t+1) = rank σ t + if σ t then 1 else 0 := by
  unfold rank; rw [List.range_succ, List.filter_append]; by_cases h : σ t <;> simp [h]
lemma rank_compl (σ : ℕ → Bool) (t : ℕ) : rank σ t + rank (fun s => !σ s) t = t := by
  induction t with
  | zero => simp [rank]
  | succ t ih => rw [rank_succ, rank_succ]; by_cases h : σ t <;> simp [h] <;> omega

lemma sel_succ {V : Type*} [AddMonoid V] (σ : ℕ → Bool) (O : ℕ → V) (n i : ℕ) :
    sel σ O (n+1) i = sel σ O n i + if σ n ∧ i = rank σ n then O n else 0 := by
  unfold sel rank
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : σ n
  · generalize (List.range n).filter σ = l
    simp only [h, List.filter_cons_of_pos, List.filter_nil, List.map_cons, List.map_nil, true_and,
      List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map]
    rcases lt_trichotomy i l.length with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · have : i - l.length ≠ 0 := by omega
      simp [h.ne', h.le, not_lt.mpr h.le, List.getElem?_cons, this]
  · simp [h]

variable {K : Type*} [Field K]

lemma route_sum (σ : ℕ → Bool) (O : ℕ → K[X]) (a η : K) (n N : ℕ) (hN : n ≤ N) :
    ∑ t ∈ range n, (if σ t then a ^ rank σ t else 0) * (O t).eval η
      = ∑ i ∈ range N, a ^ i * (sel σ O n i).eval η := by
  induction n with
  | zero => simp [sel]
  | succ n ih =>
    rw [sum_range_succ, ih (by omega)]
    simp only [sel_succ, eval_add, mul_add, sum_add_distrib]
    congr 1
    have : rank σ n < N := by have := rank_compl σ n; omega
    by_cases h : σ n
    · simp [h, apply_ite (eval η), this]
    · simp [h]

/-- sum_p [pi]_p G(p) over the 16 pattern cells. -/
def lin (π : K[X]) (G : ℕ → K) : K := ∑ p ∈ range 16, π.coeff p * G p
/-- c_k of pattern p. -/
def ck (p k : ℕ) : ℕ := rank (fun i => p.testBit i) k
def Pi (a : K) (π : K[X]) : K := lin π fun p => a ^ ck p 4
def Pk (a : K) (π : K[X]) (k : ℕ) : K := lin π fun p => if p.testBit k then a ^ ck p k else 0
def Pk' (a : K) (π : K[X]) (k : ℕ) : K :=
  lin π fun p => if p.testBit k then 0 else a ^ ck p k * a⁻¹ ^ k
/-- the selector fixed at step 0 by the pattern cells. -/
def sig (π : ℕ → K[X]) (t : ℕ) : Bool := (π (t / 4)).natDegree.testBit (t % 4)

lemma lin_X (p : ℕ) (hp : p < 16) (G : ℕ → K) : lin (X ^ p) G = G p := by
  simp [lin, coeff_X_pow, hp]

lemma sig_row (π : ℕ → K[X]) (j k : ℕ) (hk : k < 4) : sig π (4*j+k) = (π j).natDegree.testBit k := by
  unfold sig; rw [show (4*j+k)/4 = j by omega, show (4*j+k)%4 = k by omega]

lemma rank_row (π : ℕ → K[X]) (j k : ℕ) (hk : k ≤ 4) :
    rank (sig π) (4*j+k) = rank (sig π) (4*j) + ck (π j).natDegree k := by
  induction k with
  | zero => simp [ck, rank]
  | succ k ih => rw [← add_assoc, rank_succ, ih (by omega), sig_row _ _ _ (by omega), ck, ck, rank_succ, add_assoc]

lemma sum_rows (f : ℕ → K) (N : ℕ) :
    ∑ j ∈ range N, ∑ k ∈ range 4, f (4*j+k) = ∑ t ∈ range (4*N), f t := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, mul_add, mul_one, sum_range_add]

/-- deterministic half of the routing lemma: with true monomial tests, rank_poly as an identity in y and u ≠ 0,
u = a^(number of selected POSITIONS), and the two halves of the fingerprint clause are the
fingerprints of O|σ at a and O|¬σ at 1/a. W is arbitrary (unranged). -/
theorem routing_deterministic (N : ℕ) (π : ℕ → K[X]) (O : ℕ → K[X]) (a η : K) (ha : a ≠ 0) (W : ℕ → K) (u : K)
    (hdeg : ∀ j < N, (π j).natDegree < 16)
    (hm : ∀ j < N, π j = 0 ∨ π j = X ^ (π j).natDegree)
    (hu : u ≠ 0) (h2 : rank_poly N W (fun j => Pi a (π j)) u = 0) :
    u = a ^ rank (sig π) (4*N) ∧
    (∑ j ∈ range N, W j * ∑ k ∈ range 4, Pk a (π j) k * (O (4*j+k)).eval η
      = ∑ i ∈ range (4*N), a ^ i * (sel (sig π) O (4*N) i).eval η) ∧
    (∑ j ∈ range N, W j * ∑ k ∈ range 4, a⁻¹ ^ (4*j) * Pk' a (π j) k * (O (4*j+k)).eval η
      = ∑ i ∈ range (4*N), a⁻¹ ^ i * (sel (fun t => !sig π t) O (4*N) i).eval η) := by
  obtain ⟨h1, hW⟩ := rank_rec _ _ _ _ h2
  have hX : ∀ j < N, ∀ G, lin (π j) G = G (π j).natDegree := by
    intro j hj G
    rcases hm j hj with h | h
    · exfalso; apply hu; rw [h1]
      exact prod_eq_zero (mem_range.mpr hj) (by simp [h, Pi, lin])
    · conv_lhs => rw [h]
      exact lin_X _ (hdeg j hj) _
  have hp : ∀ j ≤ N, ∏ i ∈ range j, Pi a (π i) = a ^ rank (sig π) (4*j) := by
    intro j hj
    induction j with
    | zero => simp [rank]
    | succ j ih => rw [prod_range_succ, ih (by omega), Pi, hX j (by omega), mul_add, mul_one,
        rank_row _ _ _ le_rfl, pow_add]
  refine ⟨h1.trans (hp N le_rfl), ?_, ?_⟩
  · rw [← route_sum _ _ _ _ _ _ le_rfl, ← sum_rows]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    rw [hW j hj, hp j hj.le, Pk, hX j hj, sig_row _ _ _ hk, rank_row _ _ _ hk.le, pow_add]
    split_ifs <;> ring
  · rw [← route_sum _ _ _ _ _ _ le_rfl, ← sum_rows]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    have hc := rank_compl (sig π) (4*j+k)
    have e : a ^ rank (sig π) (4*j+k) * a⁻¹ ^ (4*j+k) = a⁻¹ ^ rank (fun t => !sig π t) (4*j+k) := by
      conv_lhs => rw [← congrArg (a⁻¹ ^ ·) hc]
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow, one_mul]
    rw [hW j hj, hp j hj.le, Pk', hX j hj, ← e, rank_row _ _ _ hk.le, pow_add, pow_add]
    simp only [sig_row _ _ _ hk]
    by_cases h : (π j).natDegree.testBit k <;> simp only [h, Bool.not_true, Bool.not_false] <;> simp <;> ring

lemma sel_deg (σ : ℕ → Bool) (O : ℕ → K[X]) (n d : ℕ) (h : ∀ t < n, (O t).natDegree ≤ d) (i : ℕ) :
    (sel σ O n i).natDegree ≤ d := by
  induction n with
  | zero => simp [sel]
  | succ n ih =>
    rw [sel_succ]
    refine (natDegree_add_le _ _).trans (max_le (ih fun t ht => h t (by omega)) ?_)
    split_ifs
    · exact h n (by omega)
    · simp

open Classical in
/-- Routing. Positions = 81 cells = polynomials in eta of degree ≤ 80; pi, O, L, R fixed before (a,eta).
bL, bR say which halves are claimed (each half holds alone). If some pi_j is neither 0 nor a monomial, or a claimed
half is not the routed list, at most (4N+80)|K| of the |K|^2 challenges (a,eta) admit ANY W, u ≠ 0 passing the monomial tests, rank_poly identically
in y and the claimed halves of the fingerprint clause; a = 0 is counted as bad. bad_y, bad_mu count the other challenges.
N is the number of rows, so 4N = n, and the bound is within the (2n+80)/|K| of Theorem 1. -/
theorem routing [Fintype K] (h2 : (2:K) ≠ 0) (N : ℕ) (π O L R : ℕ → K[X]) (bL bR : Prop)
    (hπ : ∀ j < N, (π j).natDegree < 16)
    (hO : ∀ t < 4*N, (O t).natDegree ≤ 80) (hL : ∀ t < 4*N, (L t).natDegree ≤ 80)
    (hR : ∀ t < 4*N, (R t).natDegree ≤ 80)
    (hbad : ¬ ((∀ j < N, π j = 0 ∨ π j = X ^ (π j).natDegree) ∧ (bL → ∀ i < 4*N, L i = sel (sig π) O (4*N) i) ∧
               (bR → ∀ i < 4*N, R i = sel (fun t => !sig π t) O (4*N) i))) :
    (univ.filter fun z : K × K => z.1 = 0 ∨
      ((∑ j ∈ range N, z.1⁻¹ ^ (4*j) * (((π j).eval z.2) ^ 2 - (π j).eval (z.2 ^ 2)) = 0) ∧
      ∃ (W : ℕ → K) (u : K), u ≠ 0 ∧ rank_poly N W (fun j => Pi z.1 (π j)) u = 0 ∧
       (bL → ∑ j ∈ range N, W j * ∑ k ∈ range 4, Pk z.1 (π j) k * (O (4*j+k)).eval z.2
          = ∑ i ∈ range (4*N), z.1 ^ i * (L i).eval z.2) ∧
       (bR → ∑ j ∈ range N, W j * ∑ k ∈ range 4, z.1⁻¹ ^ (4*j) * Pk' z.1 (π j) k * (O (4*j+k)).eval z.2
          = ∑ i ∈ range (4*N), z.1⁻¹ ^ i * (R i).eval z.2))).card
      ≤ (4*N + 80) * Fintype.card K := by
  have hz : (univ.filter fun z : K × K => z.1 = 0).card ≤ Fintype.card K :=
    card_le_card_of_injOn (t := univ) Prod.snd (fun _ _ => by simp) (by
      intro z hz w hw h
      simp at hz hw
      exact Prod.ext (hz.trans hw.symm) h)
  have glue : ∀ (P : K × K → Prop) (S : Finset (K × K)) (b : ℕ), (∀ z, z.1 ≠ 0 → P z → z ∈ S) →
      S.card ≤ b * Fintype.card K → b + 1 ≤ 4*N+80 →
      (univ.filter fun z : K × K => z.1 = 0 ∨ P z).card ≤ (4*N + 80) * Fintype.card K := by
    intro P S b h hS hb
    calc _ ≤ ((univ.filter fun z : K × K => z.1 = 0) ∪ S).card := card_le_card (by
            intro z hz
            simp only [mem_filter, mem_univ, true_and, mem_union] at hz ⊢
            by_cases h0 : z.1 = 0
            · exact Or.inl h0
            · exact Or.inr (h z h0 (hz.resolve_left h0)))
      _ ≤ _ := card_union_le _ _
      _ ≤ (b+1) * Fintype.card K := by rw [add_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  by_cases hm : ∀ j < N, π j = 0 ∨ π j = X ^ (π j).natDegree
  · rcases not_and_or.1 (fun h => hbad ⟨hm, h⟩) with hb | hb
    · push Not at hb
      obtain ⟨b, i, hi, hne⟩ := hb
      have := bad_a_eta (4*N) 1 80 one_pos (fun i => L i - sel (sig π) O (4*N) i)
        (fun t ht => (natDegree_sub_le _ _).trans (max_le (hL t ht) (sel_deg _ _ _ _ hO t)))
        ⟨i, hi, sub_ne_zero.mpr hne⟩ (Equiv.refl K)
      convert glue _ _ _ ?_ this (by omega)
      rintro z h0 ⟨_, W, u, hu, hr, h, _⟩
      have := (routing_deterministic N π O z.1 z.2 h0 W u hπ hm hu hr).2.1
      simp only [mem_filter, mem_univ, true_and, one_mul, Equiv.refl_apply, eval_sub, mul_sub, sum_sub_distrib]
      rw [← h b, this, sub_self]
    · push Not at hb
      obtain ⟨b, i, hi, hne⟩ := hb
      have := bad_a_eta (4*N) 1 80 one_pos (fun i => R i - sel (fun t => !sig π t) O (4*N) i)
        (fun t ht => (natDegree_sub_le _ _).trans (max_le (hR t ht) (sel_deg _ _ _ _ hO t)))
        ⟨i, hi, sub_ne_zero.mpr hne⟩ (Equiv.inv K)
      convert glue _ _ _ ?_ this (by omega)
      rintro z h0 ⟨_, W, u, hu, hr, _, h⟩
      have := (routing_deterministic N π O z.1 z.2 h0 W u hπ hm hu hr).2.2
      simp only [mem_filter, mem_univ, true_and, one_mul, Equiv.inv_apply, eval_sub, mul_sub, sum_sub_distrib]
      rw [← h b, this, sub_self]
  · push Not at hm
    obtain ⟨j, hj, hne⟩ := hm
    have := bad_a_eta N 4 30 (by norm_num) (fun j => (π j) ^ 2 - expand K 2 (π j))
      (fun t ht => (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_pow]; have := hπ t ht; omega)
        (by rw [natDegree_expand]; have := hπ t ht; omega)))
      ⟨j, hj, fun h => by
        rcases monomial_test h2 _ (sub_eq_zero.mp h) with h | h
        · exact hne.1 h
        · exact hne.2 h⟩ (Equiv.inv K)
    convert glue _ _ _ ?_ this (by omega)
    rintro z h0 ⟨h, _⟩
    simp only [mem_filter, mem_univ, true_and, Equiv.inv_apply, eval_sub, eval_pow, expand_eval]
    exact h

lemma sum4_testBit (f : ℕ → Bool) (m : ℕ) (hm : m < 4) :
    (∑ k ∈ range 4, if f k then 2 ^ k else 0 : ℕ).testBit m = f m := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  interval_cases m <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide

lemma sum4_lt (f : ℕ → Bool) : (∑ k ∈ range 4, if f k then 2 ^ k else 0 : ℕ) < 16 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide

/-- The honest helper: the monomial whose exponent has the bits of σ on row j. -/
noncomputable def rowMono (σ : ℕ → Bool) (j : ℕ) : K[X] :=
  X ^ (∑ k ∈ range 4, if σ (4*j+k) then 2 ^ k else 0)

lemma sig_rowMono (σ : ℕ → Bool) : sig (K := K) (rowMono (K := K) σ) = σ := by
  funext t
  simp only [sig, rowMono, natDegree_X_pow]
  exact (sum4_testBit (fun k => σ (4*(t/4)+k)) (t%4) (Nat.mod_lt _ (by norm_num))).trans
    (congrArg σ (by omega))

/-- The converse in Lemma 5: with the honest helper and W_j = a^rk(4j), the true values pass. -/
theorem routing_complete (N : ℕ) (σ : ℕ → Bool) (O : ℕ → K[X]) (a η : K) (ha : a ≠ 0) :
    let π : ℕ → K[X] := rowMono σ
    let W : ℕ → K := fun j => a ^ rank σ (4*j)
    (∀ j, (π j).natDegree < 16 ∧ ((π j).eval η) ^ 2 = (π j).eval (η ^ 2)) ∧
    rank_poly N W (fun j => Pi a (π j)) (a ^ rank σ (4*N)) = 0 ∧
    (∑ j ∈ range N, W j * ∑ k ∈ range 4, Pk a (π j) k * (O (4*j+k)).eval η
      = ∑ i ∈ range (4*N), a ^ i * (sel σ O (4*N) i).eval η) ∧
    (∑ j ∈ range N, W j * ∑ k ∈ range 4, a⁻¹ ^ (4*j) * Pk' a (π j) k * (O (4*j+k)).eval η
      = ∑ i ∈ range (4*N), a⁻¹ ^ i * (sel (fun t => !σ t) O (4*N) i).eval η) := by
  dsimp only
  have hsig := sig_rowMono (K := K) σ
  have hE : ∀ j, (∑ k ∈ range 4, if σ (4*j+k) then 2 ^ k else 0 : ℕ) < 16 :=
    fun j => sum4_lt (fun k => σ (4*j+k))
  have hlt : ∀ j, (rowMono σ j : K[X]).natDegree < 16 := by
    intro j
    simp only [rowMono, natDegree_X_pow]
    exact hE j
  have hstep : ∀ n, a ^ rank σ (4*(n+1)) = a ^ rank σ (4*n) * Pi a (rowMono σ n) := by
    intro n
    have h := rank_row (K := K) (rowMono σ) n 4 le_rfl
    rw [hsig] at h
    rw [show 4*(n+1) = 4*n+4 by ring, h, pow_add]
    congr 1
    simp only [Pi, rowMono, natDegree_X_pow]
    exact (lin_X (K := K) _ (hE n) (fun p => a ^ ck p 4)).symm
  have key : ∀ n, a ^ rank σ (4*n) = ∏ i ∈ range n, Pi a (rowMono σ i) := by
    intro n
    induction n with
    | zero => simp [rank]
    | succ n ih => rw [prod_range_succ, ← ih, hstep n]
  have hrank : rank_poly N (fun j => a ^ rank σ (4*j)) (fun j => Pi a (rowMono σ j))
      (a ^ rank σ (4*N)) = 0 := by
    have e : (fun j => a ^ rank σ (4*j)) = fun j => ∏ i ∈ range j, Pi a (rowMono σ i) := funext key
    rw [e, key N]
    exact rank_rec_complete N _
  have hd := routing_deterministic N (rowMono σ) O a η ha (fun j => a ^ rank σ (4*j))
    (a ^ rank σ (4*N)) (fun j _ => hlt j)
    (fun j _ => Or.inr (by simp only [rowMono, natDegree_X_pow])) (pow_ne_zero _ ha) hrank
  rw [hsig] at hd
  have hsq : ∀ n : ℕ, (η ^ n) ^ 2 = (η ^ 2) ^ n := fun n => by
    rw [← pow_mul, ← pow_mul, mul_comm]
  refine ⟨fun j => ⟨hlt j, ?_⟩, hrank, hd.2.1, hd.2.2⟩
  simp only [rowMono, eval_pow, eval_X]
  exact hsq _

end route

/-- Running product: v = prod Y_j, so one zero factor gives v = 0. -/
theorem running_product_nonzero {K : Type*} [CommRing K] (N : ℕ) (h Y : ℕ → K) (v : K) (hc : rank_poly N h Y v = 0)
    (hv : v ≠ 0) : ∀ j < N, Y j ≠ 0 := fun j hj h0 =>
  hv ((rank_rec _ _ _ _ hc).1.trans (prod_eq_zero (mem_range.mpr hj) h0))

#print axioms monomial_test
#print axioms monomial_test_char2
#print axioms rank_rec
#print axioms rank_rec_complete
#print axioms shift_claim
#print axioms bad_y
#print axioms bad_mu
#print axioms bad_a_eta
#print axioms routing_deterministic
#print axioms routing
#print axioms running_product_nonzero
end InheritedNames.MonomialRouting
#print axioms InheritedNames.MonomialRouting.routing_complete
