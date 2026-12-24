import Aggregate.Outer.Statement.RootSearch

open Polynomial Finset
open scoped Classical

namespace Aggregate.Iop.RootSearch

variable {K : Type} [Field K]

theorem not_isUnit_CX : ¬ IsUnit (C X : K[X][X]) := by
  rw [Polynomial.isUnit_C]; exact Polynomial.not_isUnit_X

theorem finite_mult {Q : K[X][X]} (hQ : Q ≠ 0) : FiniteMultiplicity (C X : K[X][X]) Q :=
  FiniteMultiplicity.of_not_isUnit not_isUnit_CX hQ

theorem coeff_strip (Q : K[X][X]) (j : ℕ) :
    (strip Q).coeff j = Q.coeff j /ₘ X ^ multiplicity (C X : K[X][X]) Q := by
  unfold strip
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro hj; rw [if_pos rfl, notMem_support_iff.mp hj]; simp

theorem C_X_pow {n : ℕ} : (C X : K[X][X]) ^ n = C (X ^ n) := by simp

theorem dvd_coeff_of_dvd {Q : K[X][X]} {k : ℕ} (h : (C X : K[X][X]) ^ k ∣ Q) (j : ℕ) :
    X ^ k ∣ Q.coeff j := by
  rw [C_X_pow, C_dvd_iff_dvd_coeff] at h; exact h j

theorem eq_strip {Q : K[X][X]} :
    Q = C (X ^ multiplicity (C X : K[X][X]) Q) * strip Q := by
  ext1 j
  rw [coeff_C_mul, coeff_strip]
  have h := dvd_coeff_of_dvd (pow_multiplicity_dvd (C X : K[X][X]) Q) j
  have := modByMonic_add_div (Q.coeff j) (X ^ multiplicity (C X : K[X][X]) Q)
  rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 h, zero_add] at this
  exact this.symm

theorem coeff_atZero (Q : K[X][X]) (j : ℕ) : (atZero Q).coeff j = (Q.coeff j).coeff 0 := by
  simp [atZero, coeff_map, coeff_zero_eq_eval_zero]

theorem atZero_eq_zero_iff {Q : K[X][X]} : atZero Q = 0 ↔ C X ∣ Q := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h j; rw [X_dvd_iff, ← coeff_atZero, h, coeff_zero]
  · intro h; ext1 j; rw [coeff_atZero, coeff_zero, ← X_dvd_iff]; exact h j

theorem atZero_strip_ne_zero {Q : K[X][X]} (hQ : Q ≠ 0) : atZero (strip Q) ≠ 0 := by
  intro h
  rw [atZero_eq_zero_iff] at h
  have hf := finite_mult hQ
  apply hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  rw [pow_succ]
  conv_rhs => rw [eq_strip (Q := Q)]
  rw [C_X_pow]
  exact mul_dvd_mul_left _ h

theorem strip_eq {Q S : K[X][X]} {k : ℕ} (hQ : Q = C (X ^ k) * S) (hS : atZero S ≠ 0) :
    multiplicity (C X : K[X][X]) Q = k ∧ strip Q = S := by
  have hm : multiplicity (C X : K[X][X]) Q = k := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · rw [C_X_pow, hQ]; exact dvd_mul_right _ _
    · intro h
      rw [pow_succ, C_X_pow, hQ] at h
      have hX : (C (X ^ k) : K[X][X]) ≠ 0 := C_ne_zero.2 (pow_ne_zero _ X_ne_zero)
      exact hS (atZero_eq_zero_iff.2 ((mul_dvd_mul_iff_left hX).1 h))
  refine ⟨hm, ?_⟩
  ext1 j
  rw [coeff_strip, hm, hQ, coeff_C_mul, mul_divByMonic_cancel_left _ (monic_X_pow k)]

theorem strip_ne_zero {Q : K[X][X]} (hQ : Q ≠ 0) : strip Q ≠ 0 := by
  intro h; exact atZero_strip_ne_zero hQ (by rw [h]; simp [atZero])

theorem eval_strip {Q : K[X][X]} (t : K[X]) :
    Q.eval t = X ^ multiplicity (C X : K[X][X]) Q * (strip Q).eval t := by
  conv_lhs => rw [eq_strip (Q := Q)]
  rw [eval_mul, eval_C]

theorem natDegree_strip_le (Q : K[X][X]) : (strip Q).natDegree ≤ Q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_strip, coeff_eq_zero_of_natDegree_lt hj, zero_divByMonic]

theorem subst_ne_const (a : K) : (C X * X + C (C a) : K[X][X]).natDegree = 1 := by
  rw [natDegree_add_C, natDegree_C_mul_X]; exact X_ne_zero

theorem shifted_ne_zero {V : K[X][X]} (hV : V ≠ 0) (a : K) : shifted V a ≠ 0 := by
  intro h
  rw [shifted, comp_eq_zero_iff] at h
  rcases h with h | ⟨_, h⟩
  · exact hV h
  · have := congrArg natDegree h
    rw [subst_ne_const, natDegree_C] at this
    exact one_ne_zero this

theorem eval_shifted (V : K[X][X]) (a : K) (u : K[X]) :
    (shifted V a).eval u = V.eval (X * u + C a) := by
  simp [shifted, eval_comp]

theorem eval_atZero (Q : K[X][X]) (t : K[X]) : (atZero Q).eval (t.eval 0) = (Q.eval t).eval 0 := by
  rw [atZero, eval_map]
  exact eval₂_hom (evalRingHom (0 : K)) t

theorem natDegree_shifted_le (V : K[X][X]) (a : K) : (shifted V a).natDegree ≤ V.natDegree := by
  have := natDegree_comp_le (p := V) (q := C X * X + C (C a))
  rw [subst_ne_const, mul_one] at this
  exact this

theorem mem_level_succ {Q : K[X][X]} {s : ℕ} {w : List K × K[X][X]} :
    w ∈ level Q (s + 1) ↔ ∃ v ∈ level Q s, ∃ a ∈ (atZero v.2).roots.toFinset,
      w = (v.1 ++ [a], strip (shifted v.2 a)) := by
  simp only [level, mem_biUnion, mem_image]
  constructor
  · rintro ⟨v, hv, a, ha, rfl⟩; exact ⟨v, hv, a, ha, rfl⟩
  · rintro ⟨v, hv, a, ha, rfl⟩; exact ⟨v, hv, a, ha, rfl⟩

theorem level_ne_zero {Q : K[X][X]} (hQ : Q ≠ 0) : ∀ s, ∀ v ∈ level Q s, atZero v.2 ≠ 0
  | 0, v, hv => by
      simp only [level, mem_singleton] at hv; subst hv; exact atZero_strip_ne_zero hQ
  | s + 1, w, hw => by
      obtain ⟨v, hv, a, _, rfl⟩ := mem_level_succ.1 hw
      have h1 := level_ne_zero hQ s v hv
      have h2 : v.2 ≠ 0 := by intro h; apply h1; rw [h]; simp [atZero]
      exact atZero_strip_ne_zero (shifted_ne_zero h2 a)

theorem strip_stmt : StripStmt := by
  intro K _ Q hQ
  exact ⟨⟨_, eq_strip⟩, atZero_strip_ne_zero hQ, level_ne_zero hQ⟩

noncomputable def tail (p : K[X]) : ℕ → K[X]
  | 0 => p
  | s + 1 => divX (tail p s)

theorem coeff_tail (p : K[X]) : ∀ s n, (tail p s).coeff n = p.coeff (n + s)
  | 0, _ => rfl
  | s + 1, n => by rw [tail, coeff_divX, coeff_tail p s]; congr 1; omega

theorem eval_strip_eq_zero {Q : K[X][X]} {t : K[X]} (h : Q.eval t = 0) : (strip Q).eval t = 0 := by
  rw [eval_strip] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ X_ne_zero)

theorem path_of_root {Q : K[X][X]} (hQ : Q ≠ 0) {p : K[X]} (hp : Q.eval p = 0) : ∀ s,
    ∃ v ∈ level Q s, v.1 = (List.range s).map p.coeff ∧ v.2.eval (tail p s) = 0
  | 0 => ⟨([], strip Q), by simp [level], by simp, eval_strip_eq_zero hp⟩
  | s + 1 => by
      obtain ⟨v, hv, h1, h2⟩ := path_of_root hQ hp s
      have h0 : (tail p s).coeff 0 = p.coeff s := by rw [coeff_tail, zero_add]
      refine ⟨_, mem_level_succ.2 ⟨v, hv, p.coeff s, ?_, rfl⟩, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, mem_roots (level_ne_zero hQ s v hv), IsRoot, ← h0,
          coeff_zero_eq_eval_zero, eval_atZero, h2, eval_zero]
      · simp [List.range_succ, h1]
      · apply eval_strip_eq_zero
        rw [eval_shifted, tail, ← h0, X_mul_divX_add, h2]

theorem ofPath_append (l : List K) (a : K) : ofPath (l ++ [a]) = ofPath l + X ^ l.length * C a := by
  unfold ofPath
  rw [List.length_append, List.length_singleton, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [List.getD_append _ _ _ _ (mem_range.1 hj)]
  · rw [List.getD_append_right _ _ _ _ le_rfl, mul_comm, C_mul_X_pow_eq_monomial]; simp

theorem root_of_path (Q : K[X][X]) : ∀ s, ∀ v ∈ level Q s, v.1.length = s ∧
    ∃ k, ∀ t, Q.eval (ofPath v.1 + X ^ s * t) = X ^ k * v.2.eval t
  | 0, v, hv => by
      simp only [level, mem_singleton] at hv; subst hv
      exact ⟨rfl, _, fun t => by simpa [ofPath] using eval_strip (Q := Q) t⟩
  | s + 1, w, hw => by
      obtain ⟨v, hv, a, _, rfl⟩ := mem_level_succ.1 hw
      obtain ⟨hl, k, hk⟩ := root_of_path Q s v hv
      refine ⟨by simp [hl], k + multiplicity (C X : K[X][X]) (shifted v.2 a), fun t => ?_⟩
      have e : ofPath (v.1 ++ [a]) + X ^ (s + 1) * t = ofPath v.1 + X ^ s * (X * t + C a) := by
        rw [ofPath_append, hl]; ring
      rw [e, hk, ← eval_shifted, eval_strip, pow_add, mul_assoc]

theorem finds_stmt : FindsStmt := by
  intro K _ Q hQ
  refine ⟨fun p s hp => ?_, fun D p => ⟨fun ⟨hd, hp⟩ => ?_, ?_⟩⟩
  · obtain ⟨v, hv, h, _⟩ := path_of_root hQ hp s; exact ⟨v, hv, h⟩
  · obtain ⟨v, hv, h1, h2⟩ := path_of_root hQ hp (D + 1)
    refine ⟨v, hv, ?_, ?_⟩
    · rw [h1, ofPath, List.length_map, List.length_range]
      conv_rhs => rw [as_sum_range' p (D + 1) (Nat.lt_succ_of_le hd)]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      simp [List.getD_eq_getElem?_getD, this]
    · have : tail p (D + 1) = 0 := by
        ext n; rw [coeff_tail, coeff_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)
      rwa [this] at h2
  · rintro ⟨v, hv, rfl, h0⟩
    obtain ⟨hl, k, hk⟩ := root_of_path Q _ v hv
    refine ⟨?_, by simpa [h0] using hk 0⟩
    rw [ofPath, hl]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_monomial_le _).trans ?_
    have := mem_range.1 hj; omega

theorem coeff_shifted (V : K[X][X]) (a : K) (j : ℕ) :
    (shifted V a).coeff j = (V.comp (X + C (C a))).coeff j * X ^ j := by
  rw [← comp_C_mul_X_coeff, comp_assoc, shifted]; simp

theorem atZero_comp (V : K[X][X]) (a : K) :
    atZero (V.comp (X + C (C a))) = (atZero V).comp (X + C a) := by
  simp [atZero, map_comp]

theorem child_degree {V : K[X][X]} (hV : atZero V ≠ 0) (a : K) :
    (atZero (strip (shifted V a))).natDegree ≤ (atZero V).rootMultiplicity a := by
  set h := (atZero V).rootMultiplicity a with hh
  set k := multiplicity (C X : K[X][X]) (shifted V a)
  have hne : (atZero V).comp (X + C a) ≠ 0 := by
    intro h0
    rcases comp_eq_zero_iff.1 h0 with h0 | ⟨_, h0⟩
    · exact hV h0
    · have := congrArg natDegree h0
      rw [natDegree_X_add_C, natDegree_C] at this; exact one_ne_zero this
  have hc : ((V.comp (X + C (C a))).coeff h).coeff 0 ≠ 0 := by
    rw [← coeff_atZero, atZero_comp, hh, rootMultiplicity_eq_natTrailingDegree]
    exact coeff_natTrailingDegree_ne_zero.2 hne
  have hk : k ≤ h := by
    by_contra hlt
    have d := dvd_coeff_of_dvd (pow_multiplicity_dvd (C X : K[X][X]) (shifted V a)) h
    have d2 : X ^ (h + 1) ∣ (shifted V a).coeff h := (pow_dvd_pow X (by omega)).trans d
    rw [coeff_shifted, pow_succ', mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero), X_dvd_iff] at d2
    exact hc d2
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_atZero, ← X_dvd_iff]
  have e := congrArg (fun R => R.coeff j) (eq_strip (Q := shifted V a))
  simp only [coeff_C_mul] at e
  have d : X ^ (k + 1) ∣ X ^ k * (strip (shifted V a)).coeff j := by
    rw [← e, coeff_shifted]; exact Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _
  rwa [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at d

theorem sum_biUnion_le {α β : Type} [DecidableEq β] (s : Finset α) (t : α → Finset β) (g : β → ℕ) :
    ∑ b ∈ s.biUnion t, g b ≤ ∑ a ∈ s, ∑ b ∈ t a, g b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
    omega

theorem level_sum {Q : K[X][X]} (hQ : Q ≠ 0) :
    ∀ s, ∑ v ∈ level Q s, (atZero v.2).natDegree ≤ Q.natDegree
  | 0 => by
      simp only [level, sum_singleton]
      exact natDegree_map_le.trans (natDegree_strip_le Q)
  | s + 1 => by
      refine le_trans ?_ (level_sum hQ s)
      rw [level]
      refine (sum_biUnion_le _ _ _).trans (sum_le_sum fun v hv => ?_)
      refine (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_
      refine (sum_le_sum fun a _ => child_degree (level_ne_zero hQ s v hv) a).trans ?_
      simp only [← count_roots]
      rw [Multiset.toFinset_sum_count_eq]
      exact card_roots' _

theorem width_stmt : WidthStmt := by
  intro K _ Q
  refine ⟨fun h a => child_degree h a, fun B s hQ hB => ⟨(level_sum hQ s).trans hB, ?_⟩⟩
  refine le_trans ?_ ((level_sum hQ s).trans hB)
  rw [level]
  refine card_biUnion_le.trans (sum_le_sum fun v _ => ?_)
  exact card_image_le.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))

theorem Weighted.strip {w M : ℕ} {V : K[X][X]} (h : Weighted w M V) : Weighted w M (RootSearch.strip V) := by
  intro i j hij
  have e := congrArg (fun R => (R.coeff j).coeff (i + multiplicity (C X : K[X][X]) V))
    (eq_strip (Q := V))
  simp only [coeff_C_mul, coeff_X_pow_mul] at e
  have := h _ j (by rw [e]; exact hij)
  omega

theorem Weighted.shifted {w M : ℕ} {V : K[X][X]} (h : Weighted (w + 1) M V) (a : K) :
    Weighted w M (RootSearch.shifted V a) := by
  intro i l hil
  rw [coeff_shifted, coeff_mul_X_pow'] at hil
  split_ifs at hil with hli
  swap
  · exact absurd rfl hil
  rw [← taylor_apply, taylor_coeff, eval_eq_sum_range, finsetSum_coeff] at hil
  obtain ⟨n, _, hn⟩ := exists_ne_zero_of_sum_ne_zero hil
  rw [hasseDeriv_coeff, ← C_pow, coeff_mul_C, ← C_eq_natCast, coeff_C_mul] at hn
  have := h (i - l) (n + l) (fun h0 => hn (by rw [h0]; simp))
  have e : (w + 1) * (n + l) = w * l + l + (w + 1) * n := by ring
  omega

theorem Weighted.degree_lt {w M : ℕ} {V : K[X][X]} (h : Weighted w M V) (j : ℕ) :
    (V.coeff j).degree < M := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  by_contra h0
  have := h i j h0
  omega

theorem level_natDegree (Q : K[X][X]) : ∀ s, ∀ v ∈ level Q s, v.2.natDegree ≤ Q.natDegree
  | 0, v, hv => by simp only [level, mem_singleton] at hv; subst hv; exact natDegree_strip_le Q
  | s + 1, w, hw => by
      obtain ⟨v, hv, a, _, rfl⟩ := mem_level_succ.1 hw
      exact (natDegree_strip_le _).trans ((natDegree_shifted_le _ a).trans (level_natDegree Q s v hv))

theorem level_weighted {Q : K[X][X]} {D M : ℕ} (h : Weighted D M Q) :
    ∀ s, s ≤ D → ∀ v ∈ level Q s, Weighted (D - s) M v.2
  | 0, _, v, hv => by simp only [level, mem_singleton] at hv; subst hv; exact h.strip
  | s + 1, hs, w, hw => by
      obtain ⟨v, hv, a, _, rfl⟩ := mem_level_succ.1 hw
      have h1 := level_weighted h s (by omega) v hv
      rw [show D - s = D - (s + 1) + 1 by omega] at h1
      exact (h1.shifted a).strip

theorem size_stmt : SizeStmt := by
  intro K _ Q B D M s v hv
  refine ⟨fun hB => ?_, fun hW hs => ?_⟩
  · have := (level_natDegree Q s v hv).trans hB
    exact ⟨this, fun a => (natDegree_shifted_le _ a).trans this⟩
  · have h1 := level_weighted hW s hs v hv
    refine ⟨h1, h1.degree_lt, fun hlt a => ?_⟩
    rw [show D - s = D - (s + 1) + 1 by omega] at h1
    exact (h1.shifted a).degree_lt

theorem linear_eq [CharP K 2] (S : Finset K) : linear S = ∏ a ∈ S, (X - C a) := by
  refine prod_congr rfl fun a _ => ?_
  rw [sub_eq_add_neg, ← C_neg, CharTwo.neg_eq]

theorem gcd_prod (S : Finset K) (t g : K[X]) (h1 : g ∣ ∏ a ∈ S, (X - C a)) (h2 : g ∣ t)
    (h3 : ∀ c, c ∣ ∏ a ∈ S, (X - C a) → c ∣ t → c ∣ g) :
    Associated g (∏ a ∈ S.filter fun a => t.eval a = 0, (X - C a)) := by
  apply associated_of_dvd_dvd
  · have hP : (∏ a ∈ S, (X - C a) : K[X]) ≠ 0 := prod_ne_zero_iff.2 fun a _ => X_sub_C_ne_zero a
    have hs : g.Splits := (Splits.prod fun a _ => Splits.X_sub_C a).of_dvd hP h1
    have hr : g.roots ≤ S.val := by
      have := roots.le_of_dvd hP h1
      rwa [roots_prod_X_sub_C] at this
    have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero hP h1
    have hr2 : g.roots ≤ (S.filter fun a => t.eval a = 0).val := by
      rw [filter_val, Multiset.le_filter]
      exact ⟨hr, fun a ha => ((mem_roots hg).1 ha).dvd h2⟩
    rw [hs.eq_prod_roots, (isUnit_C.2 (IsUnit.mk0 _ (leadingCoeff_ne_zero.2 hg))).mul_left_dvd]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hr2)
  · refine h3 _ (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) ?_
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.2 hab))) fun a ha => dvd_iff_isRoot.2 (mem_filter.1 ha).2

theorem gcd_stmt : GcdStmt := by
  intro K _ _ _ e f hK
  refine ⟨?_, fun S b => ?_⟩
  · have hq : (X ^ 2 ^ e + X : K[X]) = ∏ a ∈ (univ : Finset K), (X - C a) := by
      have h1 : 1 < Fintype.card K := Fintype.one_lt_card
      have hm : (X ^ Fintype.card K - X : K[X]).Monic :=
        monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
      have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
        rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq K h1]; rfl)
      rw [FiniteField.roots_X_pow_card_sub_X, hK, CharTwo.sub_eq_add] at this
      exact this.symm
    rw [linear_eq, hq]
    exact gcd_prod _ _ _ (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
      fun c h1 h2 => EuclideanDomain.dvd_gcd h2 h1
  · rw [linear_eq, linear_eq]
    exact gcd_prod _ _ _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
      fun c h1 h2 => EuclideanDomain.dvd_gcd h1 h2

theorem trace_stmt : TraceStmt := by
  intro K ι _ _ _ e hK
  have hr : Module.finrank (ZMod 2) K = e := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [hK, ZMod.card] at this
    exact (Nat.pow_right_injective le_rfl this).symm
  have ht : ∀ b a : K, (trPoly e b).eval a =
      algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K (b * a)) := by
    intro b a
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hr, trPoly, eval_finsetSum]
    simp
  refine ⟨fun b a => ⟨ht b a, ?_⟩, fun β a a' hne => ?_⟩
  · rw [ht]
    have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases this (Algebra.trace (ZMod 2) K (b * a)) with h | h <;> simp [h]
  · by_contra hall
    push Not at hall
    apply hne
    rw [← sub_eq_zero]
    have h0 : Algebra.traceForm (ZMod 2) K (a - a') = 0 := by
      refine β.ext fun i => ?_
      have := hall i
      rw [ht, ht] at this
      have := (algebraMap (ZMod 2) K).injective this
      rw [Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, this, sub_self, LinearMap.zero_apply]
    exact (traceForm_nondegenerate (ZMod 2) K).1 _ fun y => by rw [h0, LinearMap.zero_apply]

theorem search_all : StripStmt ∧ FindsStmt ∧ WidthStmt ∧ SizeStmt ∧ GcdStmt ∧ TraceStmt :=
  ⟨strip_stmt, finds_stmt, width_stmt, size_stmt, gcd_stmt, trace_stmt⟩

end Aggregate.Iop.RootSearch
