import Refine.SeedEngine.Proof.Honest.CheckBase
/-! # Levels and the end of an honest check -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
variable {R : Type} [CommRing R] {C : Checks R} {pt slot : ℕ → R} {P : Plan} {f : Folds} {S : ℕ}

theorem no_further (hf : FoldsOk C P f) (h1 : P.parties.folds = true → P.terms.slots.val = 1) (h0 : f.blocks.val ≠ []) :
    f.further.val.length = 0 := by
  have := hf.further.1
  rw [h1 (folds_of hf h0)] at this
  omega
theorem main_zero {l σ τ v} (T : Tracks C pt slot P f S l σ τ v) (h : f.further.val.length = 0) : (τ.main v.points).error C = 0 := by
  simpa [List.length_eq_zero_iff.1 (T.slots.1.trans h)] using T.zero

theorem levelled_shape (L : Sited C pt slot P) (hf : FoldsOk C P f) (h1 : P.terms.slots.val = 1) (h0 : f.blocks.val ≠ []) {l τ}
    (h : Levelled C P f l τ) : ∃ g w, Shape C τ g w := by
  induction h with
  | first x t i τ j e => exact ⟨_, _, first_shape hf L.ne (plain_grouped L.plain) h1 h0 (small_starless L.plain hf) e⟩
  | next l τ x t i τ' j _ e ih =>
    obtain ⟨g, w, s⟩ := ih
    have := s.step L.pack e
    split at this <;> exact ⟨_, _, this⟩
theorem levelled_chain {l τ} (h : Levelled C P f l τ) : ∃ (x : ℕ → Mem) (t : ℕ → Tape) (i j : ℕ → ℕ) (σ : ℕ → Side R),
    Side.batch C P f (x 0) (t 0) (i 0) = some (σ 0, j 0) ∧
    (∀ k < l, (σ k).fold C P f (x (k + 1)) k (t (k + 1)) (i (k + 1)) = some (some (σ (k + 1)), j (k + 1))) ∧ σ l = τ := by
  induction h with
  | first x t i τ j e => exact ⟨fun _ => x, fun _ => t, fun _ => i, fun _ => j, fun _ => τ, e, fun _ h => by omega, rfl⟩
  | next l τ x t i τ' j _ e ih =>
    obtain ⟨x', t', i', j', σ, e0, e1, rfl⟩ := ih
    refine ⟨Function.update x' (l + 1) x, Function.update t' (l + 1) t, Function.update i' (l + 1) i, Function.update j' (l + 1) j,
      Function.update σ (l + 1) τ', by simpa using e0, fun k hk => ?_, by simp⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · simpa [Function.update_of_ne (show k + 1 ≠ l + 1 by omega), Function.update_of_ne (show k ≠ l + 1 by omega)] using e1 k hk
    · simpa using e
/-- A plan that folds has no products in a ring with no level. -/
theorem levelled_bare (L : Sited C pt slot P) (hf : FoldsOk C P f) (hp : P.parties.folds = true) (h0 : f.blocks.val = []) (hl : f.last = none) {τ}
    (h : Levelled C P f 0 τ) (now) : (τ.main now).size C 1 = 0 := by
  have c := hf.counts.2
  have z : groups C P f = 0 ∧ singles C P f = 0 := by
    by_contra k
    rw [if_pos ⟨hp, by omega⟩, if_neg (by simp [L.simple.batch])] at c
    obtain ⟨l, c⟩ := c
    split at c <;> simp [h0, nats] at c
  cases h with
  | first x t i τ j e =>
    obtain ⟨⟨w, j'⟩, -, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    have a : ∀ y, ((smalls C P f w).filter (inSlot 0)).flatMap (lefts C y) = [] := fun y => List.flatMap_eq_nil_iff.2 fun l hl => by
      obtain ⟨k, hk, e⟩ := mem_smalls (List.mem_filter.1 hl).1
      have := List.sum_eq_zero_iff.1 ((if_neg (plain_grouped L.plain)).symm.trans z.1) _ (List.mem_map_of_mem (a := (order f)[k]!)
        (by rw [order_small hk]; exact List.mem_map_of_mem (List.getElem_mem hk)))
      rw [← List.length_eq_zero_iff, lefts_length, width, e, if_pos (small_at hf hk).2, Nat.mul_assoc]
      rw [takes, ← e, (simple_lines L.simple hf (List.mem_filter.1 hl).1).1, Option.elim_none, e, if_pos (small_at hf hk).2] at this
      rw [this, Nat.mul_zero]
    have b : ∀ y, ((wholes C P f w).filter (inSlot 0)).flatMap (lefts C y) = [] := fun y => List.flatMap_eq_nil_iff.2 fun l hl => by
      have hl := (List.mem_filter.1 hl).1
      rw [wholes_eq] at hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      have hk := List.mem_range.1 hk
      have r : ¬ _ = C.small := fun e => L.ne (e.symm.trans (whole_at hf hk).2)
      have := List.sum_eq_zero_iff.1 (Nat.add_eq_zero_iff.1 (Nat.add_eq_zero_iff.1 (Nat.add_eq_zero_iff.1 z.2).1).1).1 _ (List.mem_map_of_mem (a := (order f)[f.small.val.length + k]!)
        (by rw [order_whole hk]; exact List.mem_map_of_mem (List.getElem_mem hk)))
      rw [takes, (L.simple.lines _ (line_eq (whole_at hf hk).1 ▸ List.getElem_mem _)).1, Option.elim_none, if_neg r] at this
      rw [← List.length_eq_zero_iff, lefts_length, width]
      exact (congrArg (· * _) (if_neg r)).trans this
    simp [Parts.size, Parts.near, Parts.far, claimIn, a, b, hl, upto, (stars_nil L.plain hf w 0 _).1, (dots_nil L.simple hf w 0 _).1]

theorem level_in (L : Sited C pt slot P) (hf : FoldsOk C P f) (h1 : P.parties.folds = true → P.terms.slots.val = 1) :
    LevelIn C pt slot P f S := fun l hl x v σ τ T G => by
  have h0 : f.blocks.val ≠ [] := List.length_pos_iff.1 (by omega)
  have b := blocks_bounds hf.counts hl
  have m : PartsOn pt slot S 0 P.terms.f.val (fun j => (σ j).main (x j).points) (τ.main v.points) := T.shared _ G 0
  have len : ((τ.main v.points).values C (blocks f l)).length = 2 * blocks f l - 2 := by simp [Parts.values]
  have dv : C.pack ∣ (τ.main v.points).xs.length := by
    obtain ⟨g, w, s⟩ := levelled_shape L hf (h1 (folds_of hf h0)) h0 T.levelled
    exact ⟨g, (s _).1⟩
  refine ⟨len ▸ L.wrap (on_values m _), fun t i e K => ?_⟩
  have lv := fun τ' j => Levelled.next l τ v t i τ' j T.levelled
  unfold Side.fold at lv ⊢
  generalize C.draw t 1 i = o at lv ⊢
  cases o with
  | none => exact fun _ => rfl
  | some a =>
    simp only [Option.map_some]
    by_cases c : Meets C.nodes (a.1.getD 0 0)
    · simp only [if_pos c, implies_true]
    · simp only [if_neg c]
      have ev : C.values (keptAt P v (nats f.levels.val)[l]!) = (τ.main v.points).values C (blocks f l) := by rw [e, Side.values, L.values]
      refine ⟨_, fun j => rfl, T.slots, fun now G' s => ?_, ?_, ?_⟩
      · cases s with
        | succ s => exact T.shared _ G (s + 1)
        | zero =>
          simp only [Side.inSlot, List.getD_cons_zero, ite_self]
          refine on_next ?_ _ _ (fun k => e ▸ ((L.reads K).2 k).2) _
          cases ha : (f.split && l == 0)
          · exact m
          · obtain ⟨sp, rfl⟩ : f.split = true ∧ l = 0 := by simpa using ha
            exact T.shared now (fun _ => G' ⟨h0, .inr ⟨rfl, sp⟩⟩) 0
      · exact lv _ a.2 (by simp only [Option.map_some, if_neg c])
      · have z := no_further hf h1 h0
        simp only [ite_self, List.length_eq_zero_iff.1 (T.slots.1.trans z), List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ev]
        exact next_zero L.nodes L.pack (by omega) b.2 dv (main_zero T z) ..
theorem _root_.Refine.SeedEngine.Batch.Proof.levelTracks_holds : LevelTracks := inEach fun _ _ _ _ _ _ _ _ => level_in

theorem getD_errors (C : Checks R) (l : List (Parts R)) {s : ℕ} (h : s < l.length) :
    (l.map (·.error C)).getD s 0 = (l.getD s ⟨[], [], [], [], 0⟩).error C := by
  simp [List.getD_eq_getElem?_getD, h]
theorem sum_getD (l : List R) : ∑ s ∈ range l.length, l.getD s 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.sum_cons, add_comm, ← ih]; rfl

theorem end_in (L : Sited C pt slot P) (hf : FoldsOk C P f) (h1 : P.parties.folds = true → P.terms.slots.val = 1) :
    EndIn C pt slot P f S := fun x v σ τ T => by
  have G : GroupsOn C P f S f.blocks.val.length (fun j => (x j).points) v := fun w => by
    obtain ⟨h0, w⟩ := w
    have := List.length_pos_iff.2 h0
    rcases w with w | ⟨w, sp⟩
    · omega
    · have := ((blocks_facts hf.counts h0).2.2.2 sp).1
      omega
  have m : PartsOn pt slot S 0 P.terms.f.val (fun j => (σ j).main (x j).points) (τ.main v.points) := T.shared _ G 0
  refine ⟨L.wrap (on_map [()] (g := fun j _ => (((σ j).main (x j).points).laid C 1).X () 0) fun _ _ => on_X m 1 0), fun h => ?_⟩
  have last := hf.last
  simp only [Side.tested, L.values]
  cases e : f.last with
  | some a =>
    rw [e] at last
    have sh := h a e
    have s1 : (τ.main v.points).size C 1 = 1 := by
      obtain ⟨x', t', i', j', σ', e0, e1, rfl⟩ := levelled_chain T.levelled
      exact ends_of L.pack L.ne (plain_grouped L.plain) hf h1 last.1 x' t' i' j' σ' (small_starless L.plain hf) e0 e1 _
    rw [if_pos (folds_of hf last.1)]
    have z := no_further hf h1 last.1
    have e0 := main_zero T z
    simp only [Parts.error, s1, Triple.error, univ_unique, sum_singleton, SeedEngine.inner, sum_range_one] at e0
    refine ⟨fun j _ => by simp [z], fun _ _ => 0, fun i hi => ⟨by simp, fun s hs => ?_⟩⟩
    obtain rfl : s = 0 := by omega
    have xs (j) (hj : j ∈ members S) : (C.values (shownAt P (x j) a.2.val)).getD 0 0 = ((τ.main v.points).laid C 1).X () 0 := by
      rw [sh j hj, Side.left, L.values]; rfl
    obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
    · exact ((on_X (C := C) m 1 0).sub (OnCurve.const _ _ _ _ _)).congr (fun j hj => by rw [← xs j hj]; simp [Triple.tested]) (sub_self _)
    · exact (((on_Y (C := C) m 1 0).mul_left (((τ.main v.points).laid C 1).X () 0)).sub m.2.2.2.2).congr
        (fun j hj => by rw [← xs j hj]; simp [Triple.tested, Parts.laid]) e0
  | none =>
    by_cases o : order f = []
    · simp only [o, if_true]
      exact ⟨fun j _ => by simp, fun _ _ => 0, fun i hi => by simp at hi⟩
    · simp only [o, if_false]
      refine ⟨fun j hj => by simp [T.slots.2 j hj, Nat.add_comm], fun s _ => (τ.inSlot v.points s).error C, fun i hi => ⟨?_, fun s hs => ?_⟩⟩
      · rw [← T.zero, ← sum_getD, List.length_map, List.length_cons, T.slots.1, Nat.add_comm]
        exact sum_congr rfl fun s hs => (getD_errors C _ (by rw [List.length_cons, T.slots.1]; exact mem_range.1 hs)).symm
      · obtain rfl : i = 0 := by simpa using hi
        have er : OnCurve pt (slot s) S (if P.parties.folds then P.terms.f.val else 2 * P.terms.f.val)
            (fun j => ((σ j).inSlot (x j).points s).error C) ((τ.inSlot v.points s).error C) := by
          split
          · next hp =>
            rw [e] at last
            have := hf.further.1
            rw [h1 hp] at this
            obtain rfl : s = 0 := by omega
            exact on_bare m (levelled_bare L hf hp last e (by simpa [last] using T.levelled) _)
          · exact on_error (T.shared _ G s)
        exact er.congr (fun j hj => by
          simp only [Option.isSome_none, Bool.false_eq_true, if_false, Nat.one_mul, Nat.add_zero]
          exact (getD_errors C _ (by rw [List.length_cons, T.slots.2 j hj]; omega)).symm) rfl
theorem _root_.Refine.SeedEngine.Batch.Proof.endTracks_holds : EndTracks := inEach fun _ _ _ _ _ _ _ _ => end_in

end Refine.SeedEngine.Batch.Check.Proof
