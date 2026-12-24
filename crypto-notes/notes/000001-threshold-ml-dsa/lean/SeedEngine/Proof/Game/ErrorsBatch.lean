import SeedEngine.Proof.Game.ErrorsBase
import SeedEngine.Proof.CheckLevel
/-! The error of the check, from the rows through the levels to Open. -/
noncomputable section
namespace SeedEngine.Proof.Game.Errors
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {N : G.Matching} {W : G.World} {x : G.H → G.Priv} {T : G.Track}
  {t : G.Table} {v : G.View} {sums : G.Replies} {u : G.Seen} {D : G.H → G.World} {S : Set G.H} {j : G.H}

theorem sum_filter_slot {Λ : Type} [CommRing Λ] (L : List (G.σ × Λ × Λ)) (w : Λ) :
    ∑ s, (((L.filter fun a => a.1 = s).map fun a => (w * a.2.1, a.2.2)).map fun a => a.1 * a.2).sum =
      w * (L.map fun a => a.2.1 * a.2.2).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have e (s : G.σ) : ((((a :: L).filter fun a => a.1 = s).map fun a => (w * a.2.1, a.2.2)).map fun a => a.1 * a.2).sum =
        (if a.1 = s then w * a.2.1 * a.2.2 else 0) +
          (((L.filter fun a => a.1 = s).map fun a => (w * a.2.1, a.2.2)).map fun a => a.1 * a.2).sum := by
      by_cases h : a.1 = s <;> simp [List.filter_cons, h]
    rw [sum_congr rfl fun s _ => e s, sum_add_distrib, ih, sum_ite_eq, if_pos (mem_univ _), List.map_cons, List.sum_cons]
    ring

theorem lines_sum {Λ : Type} [CommRing Λ] (ls : List G.Line) (r : G.Line → G.Row Λ) (w : G.Line → Λ) :
    ∑ s, (((ls.flatMap fun l => ((r l).prods.filter fun a => a.1 = s).map fun a => (w l * a.2.1, a.2.2)).map
      fun a => a.1 * a.2).sum - -(ls.map fun l => w l * (r l).lin s).sum) = (ls.map fun l => w l * (r l).value).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.map_cons, List.sum_cons, ← ih, Row.value, mul_add, ← sum_filter_slot, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    ring

theorem entries_sum (c : G.Rg) (o : Option G.H) :
    ∑ s, (((P.entries c o W u s).map fun a => a.1 * a.2).sum - (P.batch c o W u).Z s) =
      (P.lines.map fun l => P.omega c u l * (P.row c o W u l).value).sum :=
  lines_sum P.lines (P.row c o W u) (P.omega c u)

theorem sum_range_getElem {A Λ : Type} [AddCommMonoid Λ] (L : List A) (f : A → Λ) :
    ∑ i ∈ range L.length, (L[i]?.map f).getD 0 = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]; simp

/-- Each product stands at one position, so the inner product is the sum of the products. -/
theorem sum_layout {Λ : Type} [CommRing Λ] (L : List (Λ × Λ)) (lay : ℕ → Option ℕ) (n : ℕ) (a : ℕ → Λ)
    (h : ∀ i ≤ L.length, ∃! m, m < n ∧ lay m = some i) :
    ∑ m ∈ range n, ((lay m).map fun i => (L[i]?.map Prod.fst).getD (a i)).getD 0 *
      ((lay m).bind fun i => L[i]?.map Prod.snd).getD 0 = (L.map fun a => a.1 * a.2).sum := by
  have e (m : ℕ) : ((lay m).map fun i => (L[i]?.map Prod.fst).getD (a i)).getD 0 *
      ((lay m).bind fun i => L[i]?.map Prod.snd).getD 0 =
      ∑ i ∈ range L.length, if lay m = some i then (L[i]?.map fun a => a.1 * a.2).getD 0 else 0 := by
    cases lay m with
    | none => simp
    | some k =>
      simp only [Option.some.injEq, sum_ite_eq, mem_range, Option.map_some, Option.getD_some, Option.bind_some]
      by_cases hk : k < L.length
      · simp [hk]
      · simp [hk]
  rw [sum_congr rfl fun m _ => e m, sum_comm, ← sum_range_getElem]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨m, ⟨hm, hl⟩, hu⟩ := h i (mem_range.1 hi).le
  rw [sum_eq_single_of_mem m (mem_range.2 hm), if_pos hl]
  exact fun k hk hne => if_neg fun c => hne (hu k ⟨mem_range.1 hk, c⟩)

/-- The first error is the weighted sum of the rows. -/
theorem batch_error (hP : P.Shape X) {c : G.Rg} (hc : P.Folds c) (o : Option G.H) :
    (P.batch c o W u).error (P.blocks c).prod = (P.lines.map fun l => P.omega c u l * (P.row c o W u l).value).sum := by
  rw [← entries_sum]
  refine sum_congr rfl fun s _ => ?_
  have h := hP.folds c o W u s
  rw [if_pos hc] at h
  exact congrArg (· - _) ((sum_layout _ _ _ _ h).trans (hP.joins c o W u s))

theorem recorded_level {c : G.Rg} {i : Fin G.top} {m : Fin 14} (hi : i.val < (P.blocks c).length)
    (hm : m.val < 2 * (P.blocks c).getD i 0 - 2) : P.Recorded (.level c i m) ∧ ¬ P.IsLoose (.level c i m) := by
  refine ⟨⟨?_, ?_, ?_, ?_, nofun⟩, ?_⟩
  · simp only [Program.when]
    rw [if_pos ⟨hi, hm⟩]
    omega
  · rintro ⟨_, _, _, _, _, _, e, _⟩; cases e
  · rintro ⟨_, e, _⟩; cases e
  · intro j e; cases e
  · rintro ⟨_, e, _⟩; cases e

theorem recorded_opened (hP : P.Shape X) {c : G.Rg} (hc : P.Folds c) (s : G.σ) :
    P.Recorded (.opened c s) ∧ ¬ P.IsLoose (.opened c s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, nofun⟩, ?_⟩
  · have := hP.depth
    simp only [Program.when, Program.closing]
    rw [if_pos hc]
    omega
  · rintro ⟨_, _, _, _, _, _, e, _⟩; cases e
  · rintro ⟨_, e, _⟩; cases e
  · intro j e; cases e
  · rintro ⟨_, e, _⟩; cases e

theorem block_bounds (hP : P.Shape X) {c : G.Rg} {i : ℕ} (hi : i < (P.blocks c).length) :
    1 ≤ (P.blocks c).getD i 0 ∧ (P.blocks c).getD i 0 ≤ 8 := by
  rw [List.getD_eq_getElem _ _ hi]
  exact (hP.blocks c).2.1 _ (List.getElem_mem hi)

theorem slip_eq (hP : P.Shape X) (h : Whole P N W x T t v sums) {c : G.Rg} {i m : ℕ} (hi : i < (P.blocks c).length)
    (h1 : 1 ≤ m) (hm : m < 2 * (P.blocks c).getD i 0 - 1) :
    T.slip P v c i m = ∑ s, (P.folded c none W v.seen i).part (G.ring c).node ((P.blocks c).getD i 0)
      ((P.blocks c).drop (i + 1)).prod ((G.ring c).node m) s - P.levelWire c none W v.seen i m := by
  have hb := block_bounds hP hi
  have ht := (hP.blocks c).1
  have hh : i < G.top ∧ m - 1 < 14 := ⟨by omega, by omega⟩
  have hr := recorded_level (P := P) (c := c) (i := ⟨i, hh.1⟩) (m := ⟨m - 1, hh.2⟩) hi (by simp only; omega)
  rw [Track.slip, Program.levelWire, dif_pos hh, dif_pos hh, h.record _ hr.1 hr.2]
  simp only [actual, Program.owner, Program.term, Setting.weights, Pi.one_apply, one_mul, Nat.sub_add_cancel h1]
  ring

theorem error_eq (hP : P.Shape X) (h : Whole P N W x T t v sums) {c : G.Rg} (hc : P.Folds c)
    (hr : ∀ l, (P.row c none W v.seen l).value = T.rowValue P t v c l) {i : ℕ} (hi : i ≤ (P.blocks c).length) :
    T.error P t v c i = (P.folded c none W v.seen i).error ((P.blocks c).drop i).prod := by
  induction i with
  | zero =>
    rw [List.drop_zero, Program.folded, batch_error hP hc, Track.error]
    simp only [hr]
  | succ i ih =>
    have hi' : i < (P.blocks c).length := hi
    have hb := block_bounds hP hi'
    have e : ((P.blocks c).drop i).prod = (P.blocks c).getD i 0 * ((P.blocks c).drop (i + 1)).prod := by
      rw [List.drop_eq_getElem_cons hi', List.prod_cons, List.getD_eq_getElem _ _ hi']
    rw [Program.folded, levelError G.σ _ _ (G.ring c).nodes _ _ hb.1 hb.2, ← e, ← ih hi'.le, Track.error]
    congr 1
    · congr 2
      exact sum_congr rfl fun m hm => slip_eq hP h hi' (mem_Ico.1 hm).1 (by have := (mem_Ico.1 hm).2; omega)
    · exact sum_congr rfl fun m hm => by rw [slip_eq hP h hi' (mem_Ico.1 hm).1 (mem_Ico.1 hm).2]

theorem check_span (hP : P.Shape X) (h : Whole P N W x T t v sums) {c : G.Rg}
    (hr : ∀ l, (P.row c none W v.seen l).value = T.rowValue P t v c l) :
    Ideal.span (Set.range fun i => T.generators N P t v sums c (some i)) =
      Ideal.span (Set.range fun i => ∑ s, P.tested c none W v.seen (some i) s) := by
  by_cases hc : P.Folds c
  · have e : (fun i => ∑ s, P.tested c none W v.seen (some i) s) = fun i => ∑ s,
        (P.folded c none W v.seen (P.blocks c).length).tested (fun s => P.reply v.seen (.opened c s)) i s := by
      funext i
      simp only [Program.tested, if_pos hc]
    rw [e, openIdeal, Option.range_eq]
    congr 2
    · rw [Track.generators, error_eq hP h hc hr le_rfl, List.drop_length, List.prod_nil]
    · congr 1
      funext s
      have hs := recorded_opened hP hc s
      simp only [comp_apply, Track.generators, if_pos hc]
      rw [h.record _ hs.1 hs.2]
      simp only [actual, Program.owner, Program.term, Setting.weights, Pi.one_apply, one_mul]
  · congr 2
    funext i
    cases i with
    | none =>
      have e : P.blocks c = [] := not_not.1 hc
      simp only [Program.tested, if_neg hc, if_true, Track.generators]
      rw [entries_sum, e, List.length_nil, Track.error]
      simp only [hr]
    | some s => simp [Program.tested, Track.generators, hc]

theorem slip_zero (hP : P.Shape X) (hs : T.Sound N P t v sums) {c : G.Rg} {i m : ℕ} (hi : i < (P.blocks c).length)
    (h1 : 1 ≤ m) (hm : m < 2 * (P.blocks c).getD i 0 - 1) : T.slip P v c i m = 0 := by
  unfold Track.slip
  split_ifs with hh
  · have hr := recorded_level (P := P) (c := c) (i := ⟨i, hh.1⟩) (m := ⟨m - 1, hh.2⟩) hi (by simp only; omega)
    rw [hs.2.1 _ hr.1 hr.2, sub_self]
  · rfl

theorem error_zero (hP : P.Shape X) (hs : T.Sound N P t v sums) {c : G.Rg} {i : ℕ} (hi : i ≤ (P.blocks c).length) :
    T.error P t v c i = 0 := by
  induction i with
  | zero => simp [Track.error, hs.2.2.1]
  | succ i ih =>
    have hi' : i < (P.blocks c).length := hi
    have hb := block_bounds hP hi'
    rw [Track.error, ih hi'.le, sum_eq_zero, sum_eq_zero, sub_zero, mul_zero, add_zero]
    · exact fun m hm => by rw [slip_zero hP hs hi' (mem_Ico.1 hm).1 (mem_Ico.1 hm).2, mul_zero]
    · exact fun m hm => slip_zero hP hs hi' (mem_Ico.1 hm).1 (by have := (mem_Ico.1 hm).2; omega)

theorem check_zero (hP : P.Shape X) (hs : T.Sound N P t v sums) (c : G.Rg) (i : Option G.σ) :
    T.generators N P t v sums c (some i) = 0 := by
  cases i with
  | none => exact error_zero hP hs le_rfl
  | some s =>
    simp only [Track.generators]
    split_ifs with hc
    · have hr := recorded_opened hP hc s
      rw [hs.2.1 _ hr.1 hr.2, sub_self]
    · rfl

end SeedEngine.Proof.Game.Errors
