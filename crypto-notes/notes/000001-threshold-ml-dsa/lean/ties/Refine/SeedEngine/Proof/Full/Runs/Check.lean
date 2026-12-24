import Refine.SeedEngine.Proof.Full.Runs.Folds
/-! # A check of a run -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val vec_eq word_eq)

theorem cover_eq [Mode] (h : Firm c n) (hc : c.growth.covered.val.length = c.plan.lines.val.length) : runs.Program.cover c =
    ok (vec ((uncovered c).map word),
      { c with growth.covered := vec (c.growth.covered.val.mapIdx fun i b => b || decide (i ∈ uncovered c)) }) := by
  have l4 := h.lens.2.2.2.1
  have key : runs.Program.cover_loop ⟨0#usize, c.plan.lines.len⟩ c.plan.lines c.«name» c.growth.covered (vec []) = ok (c.«name»,
      vec (c.growth.covered.val.mapIdx fun i b => b || decide (i ∈ uncovered c)), vec ((uncovered c).map word)) := by
    unfold runs.Program.cover_loop
    refine range_eq _ (fun k => (vec (c.growth.covered.val.mapIdx fun i b => b || decide (i < k ∧ i ∈ uncovered c)),
      vec (((List.range k).filter (· ∈ uncovered c)).map word))) _ _ _ _ (by simp) ?_ ?_ ?_
    · refine Prod.ext (vec_eq (List.ext_getElem (by simp) fun _ _ _ => by simp)) (by simp)
    · intro i it it' _ hi e
      have hi : i.val < c.plan.lines.val.length := by simpa using hi
      have e1 : (vec (c.growth.covered.val.mapIdx fun j b => b || decide (j < i.val ∧ j ∈ uncovered c))).val = _ := vec_val (by simp; omega)
      have f : (((List.range i.val).filter (· ∈ uncovered c)).map word).length ≤ i.val := by
        rw [List.length_map]; exact (List.length_filter_le ..).trans (by simp)
      have at' : (c.growth.covered.val.mapIdx fun j b => b || decide (j < i.val ∧ j ∈ uncovered c))[i.val]! = c.growth.covered.val[i.val]! := by
        rw [getElem!_pos _ _ (by simp; omega), getElem!_pos c.growth.covered.val _ (by omega)]; simp
      have m : i.val ∈ uncovered c ↔ c.growth.covered.val[i.val]! = false ∧ c.plan.lines.val[i.val]!.«name» = c.«name».1 := by
        simp only [uncovered, everyLine, List.mem_filter, List.mem_range, hi, true_and, decide_eq_true_eq]; rfl
      simp only [runs.Program.cover_loop.body, e, bind_tc_ok, unc, idx _ i (by rw [e1]; simp; omega), idx _ i hi, e1, at',
        idxMut _ i (by rw [e1]; simp; omega), List.range_succ, List.filter_append]
      by_cases q : i.val ∈ uncovered c
      · refine (if_pos (by simpa using m.1 q)).trans ?_
        rw [push_eq _ _ (by rw [vec_val (by omega)]; omega), bind_tc_ok, snoc_vec' _ _ (by omega)]
        refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (Prod.ext (congrArg vec (List.ext_getElem (by simp) fun j _ _ => ?_)) (by simp [q]))
        rw [List.getElem_set]
        split
        · subst_vars; simp [q]
        · simp only [List.getElem_mapIdx]; congr 2; exact propext (and_congr (by omega) Iff.rfl)
      · refine (if_neg (fun z => q (m.2 (by simpa using z)))).trans ?_
        refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (Prod.ext (congrArg vec (List.ext_getElem (by simp) fun j _ _ => ?_)) (by simp [q]))
        simp only [List.getElem_mapIdx]; congr 2
        exact propext (and_congr_left fun z => ⟨by omega, fun y => by have : j ≠ i.val := fun e => q (e ▸ z); omega⟩)
    · intro it it' e
      have lt : ∀ i ∈ uncovered c, i < c.plan.lines.val.length := fun i hi => List.mem_range.1 (List.mem_filter.1 hi).1
      simp only [runs.Program.cover_loop.body, e, bind_tc_ok, unc, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
      congr 5
      · congr 1; funext i b; congr 2; exact propext (and_iff_right_of_imp (lt i))
      · congr 1; rw [uncovered, everyLine]; exact List.filter_congr fun i hi => by simp [List.mem_range.1 hi]
  unfold runs.Program.cover
  simp only [new_eq, key, bind_tc_ok, unc]
theorem among_uncovered (c : Program) : Among c (uncovered c) :=
  ⟨List.nodup_range.filter _, fun _ hi => List.mem_range.1 (List.mem_filter.1 hi).1⟩
theorem allFolds_eq (W : Words64) (h : Firm c n) {among : List ℕ} (ha : Among c among) {after : ℕ} (hc : after < 2 ^ 31) {d : Program} {m : ℕ}
    (hd : Firm d m) (b : Beside c d) (hm : max n after + 68 ≤ m) (hs : m + 180000 < 2 ^ 32 - 2 ^ 22) (l : List (Ring × Ring × ℕ))
    (hl : l.length ≤ 3 ∧ ∀ R ∈ l, R ∈ rings) (s : Slice runs.Due) (e : s.val = l.map (dueOf c.plan among after)) :
    let a := l.mapM (m := Makes) (folds c.plan among after) d
    runs.Program.all_folds d s (word (openRound c.plan among after)) (word (verdictRound c.plan among after)) = ok (vec a.1, a.2) ∧
      Firm a.2 (m + 180000) ∧ Beside c a.2 := by
  have keeps (l : List (Ring × Ring × ℕ)) (hl : l.length ≤ 3 ∧ ∀ R ∈ l, R ∈ rings) := mapM_keeps (folds c.plan among after)
    (fun k x => Firm x (m + 60000 * k) ∧ Beside c x) l d ⟨hd, b⟩ fun k hk x y => by
      obtain ⟨y1, y2⟩ := y
      have u1 : max n after + 68 ≤ m + 60000 * k := hm.trans (Nat.le_add_right ..)
      have u2 : k ≤ 2 := by omega
      have u3 : m + 60000 * k + 60000 < 2 ^ 32 - 2 ^ 22 := by omega
      have := (folds_eq W h ha hc y1 y2 u1 u3 (hl.2 _ (List.getElem_mem hk))).2
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact this
  refine ⟨?_, (keeps l hl).1.mono (by omega) hs, (keeps l hl).2⟩
  unfold runs.Program.all_folds runs.Program.all_folds_loop
  refine made_loop _ _ d _ _ (by simp [e]) _ (fun i it it' k hk out hi z ho => ?_) (fun it it' d out z => ?_) (by omega)
  · have hi : i.val = k := by simpa using hi
    have y := keeps (l.take k) ⟨by simp; omega, fun R hR => hl.2 R (List.mem_of_mem_take hR)⟩
    rw [List.length_take, min_eq_left hk.le] at y
    have : Inhabited runs.Due := ⟨dueOf c.plan among after l[k]⟩
    simp only [runs.Program.all_folds_loop.body, z, bind_tc_ok, unc, sidx s i (by simp [e]; omega), e, hi]
    rw [getElem!_pos (l.map _) _ (by simpa using hk), List.getElem_map,
      (folds_eq W h ha hc y.1 y.2 (by omega) (by omega) (hl.2 _ (List.getElem_mem hk))).1, bind_tc_ok, unc, push_eq _ _ (by omega), bind_tc_ok]
  · simp only [runs.Program.all_folds_loop.body, z, bind_tc_ok, unc]
theorem lines_split (P : Plan) (among : List ℕ) (h : ∀ i ∈ among, Served (line P i).ring) :
    (rings.map fun R => (linesOf P among R).length).sum = among.length := by
  induction among with
  | nil => simp [rings, linesOf, linesIn]
  | cons i l ih =>
    have := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [rings, linesOf, linesIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append, List.filter_cons,
      List.length_cons] at this ⊢
    rcases h i List.mem_cons_self with (a | a | a | a) | a | a <;> simp [a] <;> omega
theorem sum_some {α β : Type} (f : α → List β) (l : List α) :
    ((l.filter (f · ≠ [])).map fun x => (f x).length).sum = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases e : f x = [] <;> simp_all
theorem counted_eq (h : Firm c n) {among : List ℕ} (ha : Among c among) (after : ℕ) (l : List (Ring × Ring × ℕ)) (s : Slice runs.Due)
    (e : s.val = l.map (dueOf c.plan among after)) (hl : (l.map fun R => (linesOf c.plan among R).length).sum < 2 ^ 32) :
    runs.counted s = ok (word (l.map fun R => (linesOf c.plan among R).length).sum) := by
  have hs := h.small
  unfold runs.counted runs.counted_loop
  refine range_eq _ (fun k => word ((l.take k).map fun R => (linesOf c.plan among R).length).sum) _ _ _ _ (by simp)
    (by simp [Build.Code.zero_word]) ?_ ?_
  · intro i it it' _ hi z
    have hi : i.val < l.length := by simpa [e] using hi
    have : Inhabited runs.Due := ⟨dueOf c.plan among after l[i.val]⟩
    have t : ((l.take (i.val + 1)).map fun R => (linesOf c.plan among R).length).sum =
        ((l.take i.val).map fun R => (linesOf c.plan among R).length).sum + (linesOf c.plan among l[i.val]).length := by
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]; rfl
    have le : ((l.take (i.val + 1)).map fun R => (linesOf c.plan among R).length).sum ≤ (l.map fun R => (linesOf c.plan among R).length).sum :=
      ((List.take_sublist ..).map _).sum_le_sum fun _ _ => Nat.zero_le _
    have a1 := Counting.linesIn_le h ha l[i.val].1
    have a2 := Counting.linesIn_le h ha l[i.val].2.1
    have a3 : (linesOf c.plan among l[i.val]).length = (linesIn c.plan among l[i.val].1).length + (linesIn c.plan among l[i.val].2.1).length :=
      List.length_append
    simp only [runs.counted_loop.body, z, bind_tc_ok, unc, sidx s i (by simpa [e] using hi), e]
    rw [getElem!_pos (l.map _) _ (by simpa using hi), List.getElem_map]
    simp only [dueOf, Counting.words_len (l := linesIn c.plan among l[i.val].1) (by omega),
      Counting.words_len (l := linesIn c.plan among l[i.val].2.1) (by omega)]
    rw [add_eq _ _ (by rw [word_val (by omega), word_val (by omega)]; omega), bind_tc_ok, word_val (by omega), word_val (by omega),
      add_eq _ _ (by rw [word_val (by omega), word_val (by omega)]; omega), bind_tc_ok, word_val (by omega), word_val (by omega), t, a3]
  · intro it it' z
    simp only [runs.counted_loop.body, z, bind_tc_ok, unc]
    rw [List.take_of_length_le (by simp [e])]
theorem check_eq (W : Words64) {c₀ : Program} (h₀ : Firm c₀ n) (after : Usize) (hc : n + after.val < 2 ^ 31) :
    runs.Program.check c₀ after = ok (runCheck after c₀) := by
  have h := h₀.settle
  have e0 := settle_eq h₀
  have cov : (settle c₀).growth.covered.val.length = (settle c₀).plan.lines.val.length := by
    have := h₀.lens.2.2.2.1; have := h₀.grown.1
    show (vec _).val.length = (vec _).val.length
    rw [vec_val (by simp; omega), vec_val (by simp; omega)]; simp; omega
  unfold runs.Program.check runCheck
  generalize settle c₀ = c at *
  have ha := among_uncovered c
  have ln := h.lens
  have len : (uncovered c).length ≤ c.plan.lines.val.length := (List.length_filter_le ..).trans (by simp [everyLine])
  have av : (vec ((uncovered c).map word)).val = (uncovered c).map word := vec_val (by simp; omega)
  have nw := nats_words (l := uncovered c) fun i hi => by have := ha.2 i hi; omega
  have h2 := h.covered (l := c.growth.covered.val.mapIdx fun i b => b || decide (i ∈ uncovered c)) (by simp)
  have dv : nats (vec ((uncovered c).map word)).deref.val = uncovered c := by simpa [av] using nw
  have e2 := ringsDue_eq W h2 (vec ((uncovered c).map word)).deref (by rw [dv]; exact ha) after (by omega)
  rw [dv] at e2
  obtain ⟨r1, r2, -⟩ := rounds_le h ha after.val
  obtain ⟨o, e3, ho⟩ := spec_imp_exists (verdictIn_spec c.plan (word (verdictRound c.plan (uncovered c) after.val)))
  rw [word_val (by omega)] at ho
  have fl : (rings.filter (linesOf c.plan (uncovered c) · ≠ [])).length ≤ 3 := List.length_filter_le ..
  have dv' {α : Type} (l : List α) (hl : l.length < 2 ^ 32) : (vec l).deref.val = l := by simp [vec_val hl]
  have h3 := (h.atSlot (s := 0#usize) (by simp))
  obtain ⟨e4, f, b⟩ := allFolds_eq W h3 (among := uncovered c) ha (after := after.val) (by omega)
    (((h2.atSlot (s := 0#usize) (by simp)).need (c.plan.run ∧ uncovered c ≠ [] ∧ ¬ Judges c.plan (verdictRound c.plan (uncovered c) after.val))).mono
      (m := n + after.val + 68) (by omega) (by omega)) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, List.prefix_rfl, le_rfl⟩ (by omega) (by omega)
    (rings.filter (linesOf c.plan (uncovered c) · ≠ [])) ⟨fl, fun R hR => (List.mem_filter.1 hR).1⟩
    (vec ((rings.filter (linesOf c.plan (uncovered c) · ≠ [])).map (dueOf c.plan (uncovered c) after.val))).deref
    (dv' _ (by rw [List.length_map]; omega))
  have all : ((rings.filter (linesOf c.plan (uncovered c) · ≠ [])).map fun R => (linesOf c.plan (uncovered c) R).length).sum =
      (uncovered c).length := (sum_some ..).trans (lines_split _ _ fun i hi => (h.lines _ (mem_at (ha.2 i hi))).1.served)
  have e5 := counted_eq h ha after.val (rings.filter (linesOf c.plan (uncovered c) · ≠ [])) _ (dv' _ (by rw [List.length_map]; omega))
    (by omega)
  rw [all] at e5
  simp only [e0, bind_tc_ok, cover_eq h cov, unc, e2, empty_eq, av, e3, need_eq, e5]
  rw [need_true (need _ _) (by rw [len_eq, av, List.length_map]; exact decide_eq_true rfl), need_congr _ (q := c.plan.run ∧ uncovered c ≠ [] ∧ ¬ Judges c.plan (verdictRound c.plan (uncovered c) after.val))
    (by rw [← ho]; cases o <;> simp [core.option.Option.is_none])]
  refine (congrArg (· >>= _) e4).trans ?_
  have k1 := b.same.2.2.2.1
  have k2 := b.same.2.2.2.2.1
  simp only [bind_tc_ok, unc, checksRule_eq, k1, k2, push_eq _ _ (show c.plan.checks.val.length + 1 < _ by omega),
    last_eq _ _ (show c.plan.checks.val.length + 1 < _ by omega)]
  simp only [len_eq]
  rfl

end Refine.SeedEngine.Batch.Full.Code
