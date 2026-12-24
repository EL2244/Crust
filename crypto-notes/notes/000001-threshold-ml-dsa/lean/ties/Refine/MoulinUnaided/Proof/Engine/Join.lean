import Refine.MoulinUnaided.Statement.EngineJoin
/-! # The lanes and the handed products against the model -/
noncomputable section
namespace Refine.MoulinUnaided.Met
open Classical Common _root_.Moulin Wire Finset
open _root_.Moulin.Engine (Setup Scene Party Cell nth)
open _root_.MoulinUnaided.Layout (Kind)
variable {G : Setup} {k : Kind} {D : Scene G} {j : Party G} {σ : Seat}

theorem slots_mem {x} : x ∈ shownSlots k ↔ ∃ s, s.Uses k ∧ (MoulinUnaided.Layout.placing k).at k (.sign s) = x := by
  simp only [shownSlots, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun _ => List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩
theorem slots_nodup : (shownSlots k).Nodup := ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _
theorem Sits.shown_iff (h : Sits k D j σ) {x : Fin 192 × Cell} : D.L.Shown D.t x.1 x.2 ↔ x ∈ shownSlots k := by
  obtain ⟨_, _, e⟩ := h.layout; rw [slots_mem, Moulin.Engine.Layout.Shown, e]; rfl
attribute [local irreducible] shownSlots
theorem sum_idx {α M : Type} [Fintype α] [BEq α] [LawfulBEq α] [AddCommMonoid M] {l : List α} (nd : l.Nodup) (p : α → Prop)
    [DecidablePred p] (hp : ∀ x, p x ↔ x ∈ l) (F : ℕ → α → M) :
    ∑ x with p x, F (l.idxOf x) x = ∑ i : Fin l.length, F i l[i] :=
  (sum_bij (fun i _ => l[i]) (fun i _ => by simp [hp]) (fun a _ b _ e => Fin.ext (nd.getElem_inj_iff.1 e))
    (fun x hx => by
      obtain ⟨i, lt, e⟩ := List.getElem_of_mem ((hp x).1 (mem_filter.1 hx).2); exact ⟨⟨i, lt⟩, mem_univ _, e⟩)
    fun i _ => by rw [Fin.getElem_fin, nd.idxOf_getElem]).symm
theorem lanes : Lanes := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, fun k G D j σ cells seen f h few => ?_⟩
  dsimp only
  have len : (first k cells).length = (shownSlots k).length := List.length_map _
  have whole (l : List (Engine.Form × Fp)) (n) (e : l.length = n) : read l f = ∑ i ∈ range n, nth (filled P n f) i • l.getD i 0 := by
    subst e; rw [read, sum_range]; exact sum_congr rfl fun i _ => by rw [nth, dif_pos i.2, List.getD_eq_getElem _ _ i.2]; rfl
  rw [whole _ _ (by rw [List.length_append, len]), sum_range_add, lane]
  generalize nth (filled P _ f) = w
  refine congrArg₂ _ ?_ ?_
  · simp only [Sum.elim_inl]
    rw [sum_range]
    refine .trans ?_ (sum_idx slots_nodup _ (fun _ => h.shown_iff) fun i x => w i • (Moulin.Engine.one (.inr x), cells x.1 x.2)).symm
    refine sum_congr rfl fun i _ => ?_
    have lt : i.val < (first k cells).length := i.2.trans_eq len.symm
    rw [List.getD_append _ _ _ _ lt, List.getD_eq_getElem _ _ lt]; simp only [first, List.getElem_map, Fin.getElem_fin]
  · simp only [Sum.elim_inr]
    rw [Fin.sum_univ_eq_sum_range fun i => w ((shownSlots k).length + i) • seen.getD i 0]
    refine (sum_congr rfl fun i _ => ?_).trans (sum_subset (range_subset_range.2 few) fun i _ hi => ?_)
    · rw [List.getD_append_right _ _ _ _ (by omega), len, Nat.add_sub_cancel_left]
    · rw [List.getD_eq_default _ _ (by simpa using hi), smul_zero]
/-- Adding at distinct places. -/
theorem fold_at : ∀ (l : List ℕ) (y v : List Fp), l.Nodup → y.length = l.length → ∀ a < v.length,
    ((l.zip y).foldl (fun v (n, x) => v.set n (v.getD n 0 + x)) v).getD a 0 = v.getD a 0 + if a ∈ l then y.getD (l.idxOf a) 0 else 0
  | [], _, _, _, _, _, _ => by simp
  | n :: l, x :: y, v, nd, e, a, lt => by
    rw [List.zip_cons_cons, List.foldl_cons, fold_at l y _ nd.of_cons (by simpa using e) a (by simpa)]
    by_cases c : a = n
    · subst c; simp [nd.notMem, lt]
    · simp [c, List.getElem?_set_ne (Ne.symm c), List.idxOf_cons_ne _ (Ne.symm c)]
theorem Sits.counted (h : Sits k D j σ) : #{i ∈ D.t.old | i < j} = σ.place ∧ σ.signers.length = D.T := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h.place
  have up := List.pairwise_iff_getElem.1 (Finset.sortedLT_sort D.t.old).pairwise
  refine ⟨?_, by rw [h.signers.1, List.length_map]; exact length_sort _⟩
  rw [← card_range σ.place]
  refine (card_bij (fun i hi => (Engine.signers D)[i]'((mem_range.1 hi).trans lt)) (fun i hi => mem_filter.2 ⟨(mem_sort _).1 (List.getElem_mem _),
    e ▸ up _ _ _ lt (mem_range.1 hi)⟩) (fun a _ b _ e => (sort_nodup _ _).getElem_inj_iff.1 e) fun x hx => ?_).symm
  obtain ⟨i, li, rfl⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).2 (mem_filter.1 hx).1)
  refine ⟨i, mem_range.2 (lt_of_not_ge fun ge => ?_), rfl⟩
  have := (mem_filter.1 hx).2
  rcases ge.eq_or_lt with c | c
  · subst c; exact absurd (e ▸ this) (lt_irrefl _)
  · exact absurd (e ▸ this) (up _ _ lt li c).not_gt
theorem handed : Handed := by
  intro k G D j σ ε ω E ch s s' l i r h eh party pl sg places y hv hy hr took p c lt
  have es : s'.products = (places.zip y).foldl (fun v (n, x) => v.set n (v.getD n 0 + x)) s.products := by
    unfold Prep.takeProducts at took
    rw [if_pos party, eh, pl, sg] at took
    cases h1 : due s.engine <;> simp only [h1, bind, Except.bind, reduceCtorEq] at took
    rename_i e; cases h2 : E.projected e l i <;> simp only [h2, pure, Except.pure, reduceCtorEq, Except.ok.injEq] at took
    rw [← took]
  rw [es]
  have := c.2
  have nd : places.Nodup := ((List.nodup_range' _).filter _).map_on fun a ha b hb e => by
    have := List.mem_range'_1.1 (List.mem_filter.1 ha).1; have := List.mem_range'_1.1 (List.mem_filter.1 hb).1; omega
  have mem : 16384 * p.val + c.val ∈ places ↔ p.val % D.T = #{i ∈ D.t.old | i < j} ∧ ¬ D.L.Shown D.t p c := by
    rw [h.counted.1, h.shown_iff (x := (p, c)), ← h.counted.2]
    have div : (16384 * k.cts + (16384 * p.val + c.val)) / 16384 - k.cts = p.val := by omega
    have inj : 16384 * k.cts + (16384 * p.val + c.val) ∈ ((shownSlots k).map fun x => place k (.inr x)) ↔ (p, c) ∈ shownSlots k := by
      refine ⟨fun m => ?_, fun m => List.mem_map.2 ⟨_, m, by simp only [place]; omega⟩⟩
      obtain ⟨⟨q, d⟩, m, e⟩ := List.mem_map.1 m
      have := d.2; simp only [place] at e
      rwa [show p = q from Fin.ext (by omega), show c = d from Fin.ext (by omega)]
    simp only [places, held, hidden, List.mem_map, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at inj ⊢
    refine ⟨fun ⟨a, ⟨b, m⟩, e⟩ => ?_, fun m => ⟨16384 * k.cts + (16384 * p.val + c.val), ⟨by omega, by rwa [div, inj]⟩, by omega⟩⟩
    rwa [show a = 16384 * k.cts + (16384 * p.val + c.val) by omega, div, inj] at m
  rw [fold_at _ _ _ nd hy _ (by omega), Scene.back, hr]; simp only [mem]
end Refine.MoulinUnaided.Met
