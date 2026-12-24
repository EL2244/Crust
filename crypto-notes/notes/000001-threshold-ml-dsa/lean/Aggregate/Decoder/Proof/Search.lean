import Aggregate.Decoder.Proof.RootsSplit
open Aggregate.Iop.Fields Aggregate.Iop.RootSearch

/-! # The search for roots as a routine: the levels, the candidates and the count -/

open Polynomial

namespace Aggregate.Roots

open Aggregate.Counted Aggregate.Iop
open Aggregate.Iop.RootSearch (atZero shifted Weighted ofPath)

variable {K : Type} [Field K]

/-! ## Rows as polynomials -/

/-- The polynomial with these rows. -/
noncomputable def poly2 (Q : List (List K)) : K[X][X] := poly (Q.map poly)

@[simp] theorem poly2_nil : poly2 ([] : List (List K)) = 0 := rfl
@[simp] theorem poly2_cons (c : List K) (Q : List (List K)) :
    poly2 (c :: Q) = C (poly c) + X * poly2 Q := rfl

theorem coeff_poly2 (Q : List (List K)) (j : ℕ) : (poly2 Q).coeff j = poly (Q.getD j []) := by
  rw [poly2, coeff_poly, ← poly_nil, List.getD_map]

theorem ofRows_eq (Q : List (List K)) : ofRows Q = poly2 Q := by
  rw [poly2, poly_eq_sum, List.length_map, ofRows]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofPath_eq, ← poly_nil, List.getD_map]

theorem ofRows_rows (Q : K[X][X]) : ofRows (rows Q) = Q := by
  rw [ofRows_eq, poly2, rows, List.map_map]
  conv_rhs => rw [← poly_range Q]
  congr 1
  exact List.map_congr_left fun j _ => poly_range _

theorem poly2_join : ∀ P Q : List (List K), poly2 (join add P Q) = poly2 P + poly2 Q
  | [], q => by simp [join]
  | a :: p, [] => by simp [join]
  | a :: p, b :: q => by simp only [join, poly2_cons, poly2_join p q, poly_add, C_add]; ring

theorem poly2_map {f : List K → List K} {u : K[X]} (hf : ∀ c, poly (f c) = u * poly c) :
    ∀ Q : List (List K), poly2 (Q.map f) = C u * poly2 Q
  | [] => by simp
  | c :: Q => by simp only [List.map_cons, poly2_cons, poly2_map hf Q, hf, C_mul]; ring

theorem translate_spec (a : K) : ∀ Q : List (List K),
    poly2 (translate a Q).val = (poly2 Q).comp (X + C (C a))
  | [] => by simp [translate]
  | c :: Q => by
      simp only [translate, val_bind, val_each, val_pure, val_scale, poly2_join, poly2_cons,
        poly2_map (poly_map_mul a), translate_spec a Q, add_comp, C_comp, mul_comp, X_comp]
      ring

theorem stretch_spec : ∀ Q : List (List K), poly2 (stretch Q) = (poly2 Q).comp (C X * X)
  | [] => by simp [stretch]
  | c :: Q => by
      simp only [stretch, poly2_cons, poly2_map (f := ((0 : K) :: ·)) (u := X) (by simp), stretch_spec Q,
        add_comp, C_comp, mul_comp, X_comp]
      ring

theorem shifted_spec (a : K) (Q : List (List K)) :
    poly2 (stretch (translate a Q).val) = shifted (poly2 Q) a := by
  rw [stretch_spec, translate_spec, comp_assoc, shifted]; simp

theorem heads_spec : ∀ Q : List (List K), poly (heads Q) = atZero (poly2 Q)
  | [] => by simp [heads, atZero]
  | c :: Q => by
      have := heads_spec Q
      simp only [heads, atZero, List.map_cons, poly_cons, poly2_cons] at this ⊢
      rw [this]
      cases c <;> simp

theorem tail_spec : ∀ Q : List (List K), (∀ a ∈ heads Q, a = 0) →
    poly2 Q = C X * poly2 (Q.map List.tail)
  | [], _ => by simp
  | c :: Q, h => by
      simp only [heads, List.map_cons, List.forall_mem_cons] at h
      have hc : poly c = X * poly c.tail := by
        cases c with
        | nil => simp
        | cons a c => simp [show a = 0 from h.1]
      simp only [List.map_cons, poly2_cons, tail_spec Q h.2, hc, C_mul]
      ring

variable [DecidableEq K]

theorem lower_spec (Q : List (List K)) (h : poly2 Q ≠ 0) :
    (∃ k, poly2 Q = C (X ^ k) * poly2 (lower Q)) ∧ atZero (poly2 (lower Q)) ≠ 0 := by
  induction Q using lower_induct with
  | case1 Q h0 ih =>
    rw [lower, if_pos h0]
    have ht := tail_spec Q h0.2
    obtain ⟨⟨k, hk⟩, h2⟩ := ih fun hz => h (by rw [ht, hz, mul_zero])
    exact ⟨⟨k + 1, by rw [ht, hk, pow_succ, C_mul]; ring⟩, h2⟩
  | case2 Q h0 =>
    rw [lower, if_neg h0]
    refine ⟨⟨0, by simp⟩, fun hz => h0 ⟨fun he => ?_, poly_eq_zero.1 ((heads_spec Q).trans hz)⟩⟩
    refine h (poly_eq_zero.2 fun a ha => ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    rw [List.flatten_eq_nil_iff.1 he c hc]; rfl

theorem strip_spec {Q : List (List K)} (h : poly2 Q ≠ 0) :
    poly2 (strip Q) = RootSearch.strip (poly2 Q) := by
  obtain ⟨⟨k, hk⟩, h2⟩ := lower_spec Q h
  rw [(strip_eq hk h2).2, strip, poly2_map (u := 1) (by simp [poly_trim])]
  simp

theorem length_row_le {T : List (List K)} {M : ℕ}
    (h : ∀ j, ((poly2 (strip T)).coeff j).degree < M) : ∀ c ∈ strip T, c.length ≤ M := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have := h j
  rw [coeff_poly2, List.getD_eq_getElem _ _ hj] at this
  simp only [strip, List.getElem_map] at this ⊢
  rw [poly_trim] at this
  exact length_trim_le this

/-! ## The levels depend on the polynomial alone -/

theorem roots_congr (e : ℕ) (bs : List K) {f f' : List K} (h : poly f = poly f') :
    roots e bs f = roots e bs f' := by
  have : trim f = trim f' := by
    refine poly_injective ?_ (by rw [poly_trim, poly_trim, h])
    by_cases h0 : poly f = 0
    · rw [trim_eq_nil.2 h0, trim_eq_nil.2 (h ▸ h0)]
    · have h1 := mt trim_eq_nil.1 h0
      have h2 := mt trim_eq_nil.1 (h ▸ h0 : poly f' ≠ 0)
      have := natDegree_trim h1
      have := natDegree_trim h2
      have := List.length_pos_iff.2 h1
      have := List.length_pos_iff.2 h2
      have := congrArg natDegree h
      omega
  rw [roots, roots, this]

/-- A vertex with its rows read as a polynomial. -/
noncomputable def view (v : List K × List (List K)) : List K × K[X][X] := (v.1, poly2 v.2)

/-- The roots of f in the routine's order. -/
noncomputable def found (e : ℕ) (bs : List K) (f : K[X]) : List K :=
  (roots e bs ((List.range (f.natDegree + 1)).map f.coeff)).val

/-- The levels in the routine's order. -/
noncomputable def listed (e : ℕ) (bs : List K) (Q : K[X][X]) : ℕ → List (List K × K[X][X])
  | 0 => [([], RootSearch.strip Q)]
  | s + 1 => (listed e bs Q s).flatMap fun w =>
      (found e bs (atZero w.2)).map fun a => (w.1 ++ [a], RootSearch.strip (shifted w.2 a))

variable {e : ℕ} {bs : List K}

theorem val_roots_heads (Q : List (List K)) :
    (roots e bs (heads Q)).val = found e bs (atZero (poly2 Q)) := by
  rw [found, roots_congr e bs ((heads_spec Q).trans (poly_range _).symm)]

theorem listed_ne_zero {Q : K[X][X]} (hQ : Q ≠ 0) : ∀ s, ∀ w ∈ listed e bs Q s, w.2 ≠ 0
  | 0, w, hw => by
      rw [listed, List.mem_singleton] at hw; subst hw; exact strip_ne_zero hQ
  | s + 1, w, hw => by
      simp only [listed, List.mem_flatMap, List.mem_map] at hw
      obtain ⟨v, hv, a, -, rfl⟩ := hw
      exact strip_ne_zero (shifted_ne_zero (listed_ne_zero hQ s v hv) a)

theorem val_level_succ (Q : List (List K)) (s : ℕ) : (level e bs Q (s + 1)).val =
    (level e bs Q s).val.flatMap fun v => (found e bs (atZero (poly2 v.2))).map fun a =>
      (v.1 ++ [a], strip (stretch (translate a v.2).val)) := by
  simp [level, children, val_roots_heads, List.flatMap]

theorem view_level {Q : List (List K)} (hQ : poly2 Q ≠ 0) :
    ∀ s, (level e bs Q s).val.map view = listed e bs (poly2 Q) s
  | 0 => by simp [level, listed, view, strip_spec hQ]
  | s + 1 => by
      have ih := view_level hQ s
      rw [val_level_succ, listed, ← ih, List.map_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun v hv => ?_
      have h0 : poly2 v.2 ≠ 0 :=
        listed_ne_zero (e := e) (bs := bs) hQ s (view v) (ih ▸ List.mem_map_of_mem hv)
      rw [List.map_map]
      refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp, view]
      rw [strip_spec (by rw [shifted_spec]; exact shifted_ne_zero h0 a), shifted_spec]

open scoped Classical in
theorem val_search {Q : List (List K)} (hQ : poly2 Q ≠ 0) (D : ℕ) : (search e bs D Q).val =
    ((listed e bs (poly2 Q) (D + 1)).filter fun w => w.2.eval 0 = 0).map (·.1) := by
  rw [← view_level hQ, List.filter_map, List.map_map]
  simp only [search, val_bind, val_pure]
  congr 1
  refine List.filter_congr fun v _ => ?_
  simp only [Function.comp, view, ← coeff_zero_eq_eval_zero, coeff_poly2, poly_eq_zero,
    decide_eq_decide]
  cases v.2 <;> simp

theorem same_stmt : SameStmt := by
  intro K _ _ e bs D Q Q' h h0
  rw [ofRows_eq] at h0
  rw [ofRows_eq, ofRows_eq] at h
  rw [val_search h0, val_search (h ▸ h0), h]

/-! ## The levels are those of the definition -/

variable [CharP K 2]

theorem found_spec (P : Parts e bs) {f : K[X]} (hf : f ≠ 0) :
    (found e bs f).Nodup ∧ (∀ a, a ∈ found e bs f ↔ a ∈ f.roots) ∧
      (found e bs f).length ≤ f.natDegree := by
  obtain ⟨n, m⟩ := roots_spec P (f := (List.range (f.natDegree + 1)).map f.coeff)
    (by rwa [poly_range])
  rw [poly_range] at m
  have m' : ∀ a, a ∈ found e bs f ↔ a ∈ f.roots := fun a => by rw [mem_roots hf]; exact m a
  refine ⟨n, m', le_trans ?_ (card_roots' f)⟩
  rw [← Multiset.coe_card]
  exact Multiset.card_le_card ((Multiset.le_iff_subset (by exact n)).2 fun a ha => (m' a).1 ha)

theorem mem_listed (P : Parts e bs) {Q : K[X][X]} (hQ : Q ≠ 0) :
    ∀ s w, w ∈ listed e bs Q s ↔ w ∈ RootSearch.level Q s
  | 0, w => by simp [listed, RootSearch.level]
  | s + 1, w => by
      rw [mem_level_succ]
      simp only [listed, List.mem_flatMap, List.mem_map, mem_listed P hQ s, Multiset.mem_toFinset]
      refine exists_congr fun v => and_congr_right fun hv => exists_congr fun a => ?_
      rw [(found_spec P (level_ne_zero hQ s v hv)).2.1, eq_comm]

theorem nodup_paths (P : Parts e bs) {Q : K[X][X]} (hQ : Q ≠ 0) :
    ∀ s, ((listed e bs Q s).map (·.1)).Nodup
  | 0 => by simp [listed]
  | s + 1 => by
      have ih := nodup_paths P hQ s
      rw [listed, List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun v hv => ?_, ?_⟩
      · rw [List.map_map]
        refine (found_spec P (level_ne_zero hQ s v ((mem_listed P hQ s v).1 hv))).1.map ?_
        intro a b h
        simpa using h
      · refine (List.pairwise_map.1 ih).imp fun {v w} h l h1 h2 => h ?_
        simp only [List.map_map, List.mem_map, Function.comp] at h1 h2
        obtain ⟨a, -, rfl⟩ := h1
        obtain ⟨b, -, h2⟩ := h2
        exact (List.append_inj_left' h2 rfl).symm

theorem search_spec (P : Parts e bs) {Q : List (List K)} (hQ : poly2 Q ≠ 0) (D : ℕ) :
    (∀ p ∈ (search e bs D Q).val, p.length = D + 1) ∧ ((search e bs D Q).val.map ofPath).Nodup ∧
    ∀ p, p ∈ (search e bs D Q).val.map ofPath ↔ p.natDegree ≤ D ∧ (poly2 Q).eval p = 0 := by
  have hl : ∀ p ∈ (search e bs D Q).val, p.length = D + 1 := by
    intro p hp
    rw [val_search hQ] at hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp
    exact (root_of_path _ _ w ((mem_listed P hQ _ w).1 (List.mem_of_mem_filter hw))).1
  refine ⟨hl, List.Nodup.map_on (fun p hp q hq h => ?_) ?_, fun p => ?_⟩
  · exact poly_injective ((hl p hp).trans (hl q hq).symm) (by rwa [ofPath_eq, ofPath_eq] at h)
  · rw [val_search hQ]
    exact (nodup_paths P hQ _).sublist (List.filter_sublist.map _)
  · rw [(finds_stmt K _ hQ).2 D p, val_search hQ]
    simp only [List.map_map, List.mem_map, List.mem_filter, mem_listed P hQ, decide_eq_true_eq,
      Function.comp]
    exact exists_congr fun v => by tauto

/-! ## The count -/

omit [CharP K 2] in
theorem level_shape (Q : List (List K)) : ∀ s, ∀ v ∈ (level e bs Q s).val,
    ∃ T, v.2 = strip T ∧ T.length = Q.length
  | 0, v, hv => by
      simp only [level, val_pure, List.mem_singleton] at hv; subst hv; exact ⟨Q, rfl, rfl⟩
  | s + 1, v, hv => by
      simp only [val_level_succ, List.mem_flatMap, List.mem_map] at hv
      obtain ⟨w, hw, a, -, rfl⟩ := hv
      obtain ⟨T, h1, h2⟩ := level_shape Q s w hw
      exact ⟨_, rfl, by rw [length_stretch, length_translate, h1, length_strip, h2]⟩

omit [CharP K 2] in
theorem cost_children (v : List K × List (List K)) : (children e bs v).cost =
    (roots e bs (heads v.2)).cost +
      ((found e bs (atZero (poly2 v.2))).map fun a => (translate a v.2).cost).sum := by
  simp [children, val_roots_heads]

omit [CharP K 2] in
theorem cost_level_succ (Q : List (List K)) (s : ℕ) : (level e bs Q (s + 1)).cost =
    (level e bs Q s).cost + ((level e bs Q s).val.map fun v => (children e bs v).cost).sum := by
  simp [level]

theorem sum_degrees (P : Parts e bs) {Q : List (List K)} (hQ : poly2 Q ≠ 0) (s : ℕ) :
    ((level e bs Q s).val.map fun v => (atZero (poly2 v.2)).natDegree).sum ≤
      (poly2 Q).natDegree := by
  classical
  have h : ((level e bs Q s).val.map fun v => (atZero (poly2 v.2)).natDegree) =
      (listed e bs (poly2 Q) s).map fun w => (atZero w.2).natDegree := by
    rw [← view_level hQ, List.map_map]; rfl
  rw [h, ← List.sum_toFinset _ ((nodup_paths P hQ s).of_map _)]
  convert level_sum hQ s using 2
  ext w
  rw [List.mem_toFinset, mem_listed P hQ]

theorem cost_level (P : Parts e bs) {Q : List (List K)} (hQ : poly2 Q ≠ 0) {D B M : ℕ}
    (hB : Q.length ≤ B + 1) (hW : Weighted D M (poly2 Q)) :
    ∀ s, s ≤ D + 1 → (level e bs Q s).cost ≤ s * (rootsBound e B + B * shiftBound B M)
  | 0, _ => by simp [level]
  | s + 1, hs => by
      have ih := cost_level P hQ hB hW s (by omega)
      have hd : (poly2 Q).natDegree ≤ B := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
        rw [coeff_poly2, List.getD_eq_default _ _ (by omega)]; rfl
      have hsum := (sum_degrees P hQ s).trans hd
      obtain ⟨c, hc⟩ : ∃ c, ∀ n, rootsBound e n = c * n ^ 2 := ⟨_, fun _ => rfl⟩
      have each : ∀ v ∈ (level e bs Q s).val, (children e bs v).cost ≤
          (atZero (poly2 v.2)).natDegree * (c * B + shiftBound B M) := by
        intro v hv
        have hv' : view v ∈ RootSearch.level (poly2 Q) s :=
          (mem_listed P hQ s _).1 (view_level (e := e) (bs := bs) hQ s ▸ List.mem_map_of_mem hv)
        obtain ⟨T, h1, h2⟩ := level_shape Q s v hv
        have hM : ∀ r ∈ v.2, r.length ≤ M := by
          have := (level_weighted hW s (by omega) _ hv').degree_lt
          simp only [view, h1] at this ⊢
          exact length_row_le this
        have hr := cost_roots_le P.len (heads v.2)
        rw [heads_spec, hc] at hr
        have hn : (atZero (poly2 v.2)).natDegree ≤ B :=
          natDegree_map_le.trans ((level_natDegree _ s _ hv').trans hd)
        have ht := List.sum_le_card_nsmul
          ((found e bs (atZero (poly2 v.2))).map fun a => (translate a v.2).cost) (shiftBound B M) (by
            intro x hx
            obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
            exact cost_translate a (by rw [h1, length_strip, h2]; exact hB) hM)
        rw [List.length_map, smul_eq_mul] at ht
        have h3 := Nat.mul_le_mul_right (shiftBound B M)
          (found_spec P (level_ne_zero hQ s _ hv')).2.2
        have h4 := Nat.mul_le_mul_left (c * (atZero (poly2 v.2)).natDegree) hn
        rw [cost_children]
        simp only [view] at h3
        nlinarith
      have h1 := List.sum_le_sum each
      rw [List.sum_map_mul_right] at h1
      have h2 := Nat.mul_le_mul_right (c * B + shiftBound B M) hsum
      rw [cost_level_succ, hc] at *
      nlinarith

theorem search_stmt : SearchStmt := by
  intro K _ _ _ e β D Q hQ
  have := charP_two (K := K)
  simp only [ofRows_eq] at hQ ⊢
  obtain ⟨h1, h2, h3⟩ := search_spec (parts_of_basis β) hQ D
  refine ⟨h1, h2, ?_, fun B M hB hW => ?_⟩
  · ext p
    rw [List.mem_toFinset, h3, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hQ, and_comm]
    rfl
  · simpa [search, searchBound] using cost_level (parts_of_basis β) hQ hB hW (D + 1) le_rfl

theorem searchBound_le (D B M : ℕ) :
    searchBound 64 D B M ≤ (D + 1) * B * (B + 1) ^ 2 * (M + 4097) := by
  have h1 : shiftBound B M ≤ (B + 1) ^ 2 * M :=
    Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans (by nlinarith))
  have h2 : 12868 * B ≤ (B + 1) ^ 2 * 4097 := by
    have : 4 * B ≤ (B + 1) ^ 2 := by zify; nlinarith [sq_nonneg ((B : ℤ) - 1)]
    omega
  have h3 : rootsBound 64 B + B * shiftBound B M ≤ B * ((B + 1) ^ 2 * 4097 + (B + 1) ^ 2 * M) := by
    rw [show rootsBound 64 B = B * (12868 * B) by unfold rootsBound; ring, ← mul_add]
    exact Nat.mul_le_mul_left _ (add_le_add h2 h1)
  exact (Nat.mul_le_mul_left _ h3).trans_eq (by ring)

theorem pinned_stmt : PinnedStmt := by
  intro _ D Q hQ
  have h := search_stmt Fields.K 64 Fields.β D (rows Q) (by rwa [ofRows_rows])
  rw [ofRows_rows] at h
  exact ⟨h.1, h.2.1, h.2.2.1, fun B M hB hW =>
    ⟨h.2.2.2 B M (by simpa [rows] using hB) hW, searchBound_le D B M⟩⟩

end Aggregate.Roots
