import Shared.QueryTrees.Alg
/-! # Lemmas on oracle algorithms, lazy sampling and the union bound over queries -/

open scoped ENNReal

namespace Shared.QueryTrees

theorem Pr_le_one {α : Type} (μ : PMF α) (S : Set α) : Pr μ S ≤ 1 := by
  rw [Pr, PMF.toOuterMeasure_apply, ← μ.tsum_coe]
  exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x

theorem Pr_mono {α : Type} (μ : PMF α) {S T : Set α} (h : S ⊆ T) : Pr μ S ≤ Pr μ T :=
  MeasureTheory.measure_mono h

theorem Pr_mono_support {α : Type} (μ : PMF α) {S T : Set α} (h : ∀ a ∈ μ.support, a ∈ S → a ∈ T) :
    Pr μ S ≤ Pr μ T :=
  PMF.toOuterMeasure_mono μ fun a ha => h a ha.2 ha.1

theorem Pr_union_le {α : Type} (μ : PMF α) (S T : Set α) : Pr μ (S ∪ T) ≤ Pr μ S + Pr μ T :=
  MeasureTheory.measure_union_le _ _

theorem Pr_map {α β : Type} (μ : PMF α) (f : α → β) (S : Set β) : Pr (μ.map f) S = Pr μ (f ⁻¹' S) :=
  PMF.toOuterMeasure_map_apply _ _ _

theorem Pr_bind_le {α β : Type} (μ : PMF α) (f : α → PMF β) (S : Set β) (B : Set α) (c : ℝ≥0∞)
    (h : ∀ a, a ∉ B → Pr (f a) S ≤ c) : Pr (μ.bind f) S ≤ Pr μ B + c := by
  rw [Pr, PMF.toOuterMeasure_bind_apply, Pr, PMF.toOuterMeasure_apply]
  calc ∑' a, μ a * (f a).toOuterMeasure S ≤ ∑' a, (B.indicator μ a + μ a * c) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ B
        · rw [Set.indicator_of_mem ha]
          exact le_trans (mul_le_of_le_one_right' (Pr_le_one _ _)) le_self_add
        · rw [Set.indicator_of_notMem ha, zero_add]
          gcongr
          exact h a ha
    _ = ∑' a, B.indicator μ a + c := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

theorem Pr_bind_le' {α β : Type} (μ : PMF α) (f : α → PMF β) (S : Set β) (c : ℝ≥0∞)
    (h : ∀ a, Pr (f a) S ≤ c) : Pr (μ.bind f) S ≤ c := by
  simpa [Pr] using Pr_bind_le μ f S ∅ c fun a _ => h a

namespace Alg

variable {I O α β : Type}

@[simp] theorem run_ret (G : I → O) (a : α) : run G (ret a : Alg I O α) = a := rfl
@[simp] theorem run_ask (G : I → O) (i : I) (k : O → Alg I O α) :
    run G (ask i k) = run G (k (G i)) := rfl
@[simp] theorem asked_ret (G : I → O) (a : α) : asked G (ret a : Alg I O α) = [] := rfl
@[simp] theorem asked_ask (G : I → O) (i : I) (k : O → Alg I O α) :
    asked G (ask i k) = i :: asked G (k (G i)) := rfl
@[simp] theorem bound_ret (p : I → Prop) (n : ℕ) (a : α) : Bound p n (ret a : Alg I O α) := by
  unfold Bound; trivial

theorem bound_ask {p : I → Prop} {n : ℕ} {i : I} {k : O → Alg I O α} : Bound p n (ask i k) ↔
    (p i → ∃ m, n = m + 1 ∧ ∀ o, Bound p m (k o)) ∧ (¬ p i → ∀ o, Bound p n (k o)) := by
  rw [Bound]

theorem run_bind (G : I → O) (f : α → Alg I O β) :
    ∀ A : Alg I O α, run G (A.bind f) = run G (f (run G A))
  | ret _ => rfl
  | ask i k => run_bind G f (k (G i))

theorem asked_bind (G : I → O) (f : α → Alg I O β) :
    ∀ A : Alg I O α, asked G (A.bind f) = asked G A ++ asked G (f (run G A))
  | ret _ => rfl
  | ask i k => congrArg (List.cons i) (asked_bind G f (k (G i)))

theorem Bound.mono {p : I → Prop} : ∀ {A : Alg I O α} {n m : ℕ}, n ≤ m → Bound p n A → Bound p m A
  | ret _, _, _, _, _ => bound_ret _ _ _
  | ask i k, n, m, h, hA => by
      rw [bound_ask] at hA ⊢
      refine ⟨fun hp => ?_, fun hp o => Bound.mono h (hA.2 hp o)⟩
      obtain ⟨n', rfl, hk⟩ := hA.1 hp
      exact ⟨m - 1, by omega, fun o => Bound.mono (by omega) (hk o)⟩

theorem Bound.bind {p : I → Prop} {f : α → Alg I O β} {m : ℕ} (hf : ∀ a, Bound p m (f a)) :
    ∀ {A : Alg I O α} {n : ℕ}, Bound p n A → Bound p (n + m) (A.bind f)
  | ret a, _, _ => (hf a).mono (Nat.le_add_left _ _)
  | ask i k, n, hA => by
      rw [bound_ask] at hA
      refine bound_ask.2 ⟨fun hp => ?_, fun hp o => Bound.bind hf (hA.2 hp o)⟩
      obtain ⟨n', rfl, hk⟩ := hA.1 hp
      exact ⟨n' + m, by omega, fun o => Bound.bind hf (hk o)⟩

theorem Bound.of_imp {p p' : I → Prop} (h : ∀ i, p' i → p i) :
    ∀ {A : Alg I O α} {n : ℕ}, Bound p n A → Bound p' n A
  | ret _, _, _ => bound_ret _ _ _
  | ask i k, n, hA => by
      rw [bound_ask] at hA
      refine bound_ask.2 ⟨fun hp => ?_, fun _ o => ?_⟩
      · obtain ⟨n', rfl, hk⟩ := hA.1 (h i hp)
        exact ⟨n', rfl, fun o => Bound.of_imp h (hk o)⟩
      · by_cases hq : p i
        · obtain ⟨n', rfl, hk⟩ := hA.1 hq
          exact (Bound.of_imp h (hk o)).mono (Nat.le_succ _)
        · exact Bound.of_imp h (hA.2 hq o)

theorem bound_ask_succ {p : I → Prop} {n : ℕ} {i : I} {k : O → Alg I O α}
    (h : ∀ o, Bound p n (k o)) : Bound p (n + 1) (ask i k) :=
  bound_ask.2 ⟨fun _ => ⟨n, rfl, h⟩, fun _ o => (h o).mono (Nat.le_succ _)⟩

theorem bound_ask_not {p : I → Prop} {n : ℕ} {i : I} {k : O → Alg I O α} (hi : ¬ p i)
    (h : ∀ o, Bound p n (k o)) : Bound p n (ask i k) :=
  bound_ask.2 ⟨fun hp => absurd hp hi, fun _ => h⟩

variable [DecidableEq I] [Fintype O] [Nonempty O]

@[simp] theorem lazy_ret (a : α) (D : Table I O) : lazy (ret a : Alg I O α) D = PMF.pure (a, D) := by
  rw [lazy]

theorem lazy_known {i : I} {k : O → Alg I O α} {D : Table I O} {o : O} (h : D.lookup i = some o) :
    lazy (ask i k) D = lazy (k o) D := by rw [lazy, h]

theorem lazy_new {i : I} {k : O → Alg I O α} {D : Table I O} (h : D.lookup i = none) :
    lazy (ask i k) D = (PMF.uniformOfFintype O).bind fun o => lazy (k o) ((i, o) :: D) := by
  rw [lazy, h]

theorem lazy_bind (f : α → Alg I O β) : ∀ (A : Alg I O α) (D : Table I O),
    lazy (A.bind f) D = (lazy A D).bind fun r => lazy (f r.1) r.2
  | ret a, D => by simp [bind]
  | ask i k, D => by
      cases h : D.lookup i with
      | some o => rw [bind, lazy_known h, lazy_known h, lazy_bind f (k o) D]
      | none =>
        rw [bind, lazy_new h, lazy_new h, PMF.bind_bind]
        congr 1; funext o; exact lazy_bind f (k o) _

end Alg

section Tables

variable {I O : Type} [DecidableEq I]

theorem Table.lookup_cons (i j : I) (o : O) (D : Table I O) :
    List.lookup j ((i, o) :: D) = if j = i then some o else D.lookup j := by
  by_cases h : j = i
  · simp [List.lookup, h]
  · have : (j == i) = false := by simpa using h
    simp [List.lookup, h, this]

theorem Table.lookup_eq_none_iff (i : I) : ∀ D : Table I O, D.lookup i = none ↔ i ∉ D.map Prod.fst
  | [] => by simp
  | (j, o) :: D => by
      rw [Table.lookup_cons]
      by_cases h : i = j
      · simp [h]
      · simp only [h, if_false, List.map_cons, List.mem_cons, false_or]
        exact Table.lookup_eq_none_iff i D

theorem Table.NodupKeys.cons {D : Table I O} (h : D.NodupKeys) {i : I} (hi : D.lookup i = none) (o : O) :
    Table.NodupKeys ((i, o) :: D) :=
  List.nodup_cons.2 ⟨(Table.lookup_eq_none_iff i D).1 hi, h⟩

theorem Table.sub_cons {D : Table I O} {i : I} (hi : D.lookup i = none) (o : O) :
    Table.Sub D ((i, o) :: D) := by
  intro j u hj
  rw [Table.lookup_cons, if_neg, hj]
  rintro rfl
  rw [hi] at hj
  cases hj

theorem Table.mem_of_lookup {i : I} {o : O} : ∀ {D : Table I O}, D.lookup i = some o → (i, o) ∈ D
  | [], h => by simp at h
  | (j, u) :: D, h => by
      rw [Table.lookup_cons] at h
      split_ifs at h with hj
      · cases h; simp [hj]
      · exact List.mem_cons_of_mem _ (Table.mem_of_lookup h)

theorem Table.lookup_of_mem {i : I} {o : O} :
    ∀ {D : Table I O}, D.NodupKeys → (i, o) ∈ D → D.lookup i = some o
  | [], _, h => by simp at h
  | (j, u) :: D, hn, h => by
      rw [Table.lookup_cons]
      have hn' := List.nodup_cons.1 hn
      rcases List.mem_cons.1 h with e | e
      · cases e; simp
      · have : i ≠ j := by
          rintro rfl
          exact hn'.1 (List.mem_map.2 ⟨_, e, rfl⟩)
        rw [if_neg this]
        exact Table.lookup_of_mem hn'.2 e

theorem Table.extends_ovr (D : Table I O) (G : I → O) : Table.Extends (D.ovr G) D := by
  intro i o h; simp [Table.ovr, h]

@[simp] theorem Table.ovr_nil (G : I → O) : Table.ovr ([] : Table I O) G = G := by
  funext i; simp [Table.ovr]

theorem Table.ovr_update {D : Table I O} {i : I} (hi : D.lookup i = none) (G : I → O) (o : O) :
    D.ovr (Function.update G i o) = Table.ovr ((i, o) :: D) G := by
  funext j
  unfold Table.ovr
  rw [Table.lookup_cons]
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [h]

end Tables

namespace Alg

variable {I O α β : Type} [DecidableEq I] [Fintype O] [Nonempty O]

theorem lazy_support : ∀ (A : Alg I O α) (D : Table I O) (r : α × Table I O), r ∈ (lazy A D).support →
    (D.NodupKeys → Table.NodupKeys r.2) ∧ Table.Sub D r.2 ∧ D <:+ r.2 ∧
      ∀ G, Table.Extends G r.2 → run G A = r.1 ∧ ∀ i ∈ asked G A, r.2.lookup i = some (G i)
  | ret a, D, r, h => by
      rw [lazy_ret, PMF.mem_support_pure_iff] at h
      subst h
      exact ⟨id, fun _ _ h => h, List.suffix_refl _, fun G _ => ⟨rfl, by simp⟩⟩
  | ask i k, D, r, h => by
      cases hi : D.lookup i with
      | some o =>
        rw [lazy_known hi] at h
        obtain ⟨h1, h2, h3, h4⟩ := lazy_support (k o) D r h
        refine ⟨h1, h2, h3, fun G hG => ?_⟩
        have e : G i = o := hG i o (h2 i o hi)
        rw [run_ask, asked_ask, e]
        refine ⟨(h4 G hG).1, fun j hj => ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · rw [e]; exact h2 _ o hi
        · exact (h4 G hG).2 j hj
      | none =>
        rw [lazy_new hi, PMF.mem_support_bind_iff] at h
        obtain ⟨o, -, h⟩ := h
        obtain ⟨h1, h2, h3, h4⟩ := lazy_support (k o) _ r h
        have hio : r.2.lookup i = some o := h2 i o (by rw [Table.lookup_cons, if_pos rfl])
        refine ⟨fun hn => h1 (hn.cons hi o), fun j u hj => h2 j u (Table.sub_cons hi o j u hj),
          (List.suffix_cons _ _).trans h3, fun G hG => ?_⟩
        have e : G i = o := hG i o hio
        rw [run_ask, asked_ask, e]
        refine ⟨(h4 G hG).1, fun j hj => ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · rw [e]; exact hio
        · exact (h4 G hG).2 j hj

theorem lazy_length : ∀ (A : Alg I O α) (D : Table I O) (t : ℕ), Bound (fun _ => True) t A →
    ∀ r ∈ (lazy A D).support, r.2.length ≤ D.length + t
  | ret a, D, t, _, r, h => by
      rw [lazy_ret, PMF.mem_support_pure_iff] at h
      subst h; simp
  | ask i k, D, t, hb, r, h => by
      obtain ⟨t', rfl, hk⟩ := (bound_ask.1 hb).1 trivial
      cases hi : D.lookup i with
      | some o =>
        rw [lazy_known hi] at h
        have := lazy_length (k o) D t' (hk o) r h
        omega
      | none =>
        rw [lazy_new hi, PMF.mem_support_bind_iff] at h
        obtain ⟨o, -, h⟩ := h
        have := lazy_length (k o) _ t' (hk o) r h
        simp only [List.length_cons] at this
        omega

theorem bad_event_aux (P : Table I O → Prop) (fs : I → Prop) [DecidablePred fs] (κ : ℝ≥0∞)
    (e : ℕ → ℝ≥0∞) (T : ℕ)
    (hstep : ∀ D : Table I O, D.NodupKeys → D.length < T → ¬ P D → ∀ i, D.lookup i = none →
      Pr (PMF.uniformOfFintype O) {u | P ((i, u) :: D)} ≤ (if fs i then κ else 0) + e (D.length + 1)) :
    ∀ (A : Alg I O α) (D : Table I O) (t F : ℕ), D.NodupKeys → D.length + t ≤ T → ¬ P D →
      Bound (fun _ => True) t A → Bound fs F A →
      Pr (lazy A D) {r | P r.2} ≤ F * κ + ∑ s ∈ Finset.range t, e (D.length + s + 1)
  | ret a, D, t, F, _, _, hP, _, _ => by
      rw [lazy_ret, Pr, PMF.toOuterMeasure_pure_apply, if_neg (by exact hP)]
      exact zero_le
  | ask i k, D, t, F, hn, hl, hP, hb, hf => by
      obtain ⟨t', rfl, hk⟩ := (bound_ask.1 hb).1 trivial
      cases hi : D.lookup i with
      | some o =>
        rw [lazy_known hi]
        have hf' : Bound fs F (k o) := by
          by_cases hq : fs i
          · obtain ⟨F', rfl, h⟩ := (bound_ask.1 hf).1 hq
            exact (h o).mono (Nat.le_succ _)
          · exact (bound_ask.1 hf).2 hq o
        refine (bad_event_aux P fs κ e T hstep (k o) D t' F hn (by omega) hP (hk o) hf').trans ?_
        rw [Finset.sum_range_succ]
        exact add_le_add le_rfl le_self_add
      | none =>
        rw [lazy_new hi, Finset.sum_range_succ']
        have hs := hstep D hn (by omega) hP i hi
        have key : ∀ F' : ℕ, (∀ o, Bound fs F' (k o)) →
            Pr ((PMF.uniformOfFintype O).bind fun o => lazy (k o) ((i, o) :: D)) {r | P r.2} ≤
              ((if fs i then κ else 0) + e (D.length + 1)) +
                (F' * κ + ∑ s ∈ Finset.range t', e (D.length + (s + 1) + 1)) := by
          intro F' hF'
          refine (Pr_bind_le _ _ _ {u | P ((i, u) :: D)} _ fun o ho => ?_).trans (add_le_add hs le_rfl)
          have := bad_event_aux P fs κ e T hstep (k o) ((i, o) :: D) t' F' (hn.cons hi o)
            (by simp only [List.length_cons]; omega) ho (hk o) (hF' o)
          refine this.trans (le_of_eq ?_)
          simp only [List.length_cons]
          congr 1
          exact Finset.sum_congr rfl fun s _ => by congr 1; omega
        by_cases hq : fs i
        · obtain ⟨F', rfl, h⟩ := (bound_ask.1 hf).1 hq
          refine (key F' h).trans (le_of_eq ?_)
          rw [if_pos hq]; push_cast; ring
        · refine (key F ((bound_ask.1 hf).2 hq)).trans (le_of_eq ?_)
          rw [if_neg hq]; ring

end Alg

theorem bad_event {I O α : Type} [DecidableEq I] [Fintype O] [Nonempty O] (P : Table I O → Prop)
    (fs : I → Prop) [DecidablePred fs] (κ : ℝ≥0∞) (e : ℕ → ℝ≥0∞) (T F : ℕ) (h0 : ¬ P [])
    (hstep : ∀ D : Table I O, D.NodupKeys → D.length < T → ¬ P D → ∀ i, D.lookup i = none →
      Pr (PMF.uniformOfFintype O) {u | P ((i, u) :: D)} ≤ (if fs i then κ else 0) + e (D.length + 1))
    (A : Alg I O α) (hT : A.Bound (fun _ => True) T) (hF : A.Bound fs F) :
    Pr (A.lazy []) {r | P r.2} ≤ F * κ + ∑ s ∈ Finset.range T, e (s + 1) := by
  simpa using Alg.bad_event_aux P fs κ e T hstep A [] T F List.nodup_nil (by simp) h0 hT hF

end Shared.QueryTrees
