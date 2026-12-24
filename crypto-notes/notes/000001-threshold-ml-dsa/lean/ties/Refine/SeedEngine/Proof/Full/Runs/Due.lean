import Refine.SeedEngine.Proof.Full.Sorted
import Refine.SeedEngine.Proof.Full.Runs.Stands
/-! # The rings of a check before their places are made -/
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
open Build (word_val vec_val vec_eq word_eq most_append most_cons most_nil most_le le_most)
open Counting

/-- The ring R of a check, as the code holds it. -/
def dueOf (P : Plan) (among : List ℕ) (after : ℕ) (R : Ring × Ring × ℕ) : runs.Due :=
  ⟨R.2.1, vec ((linesIn P among R.1).map word), vec ((linesIn P among R.2.1).map word), vec ((fewest P among R).map word),
    decide (Splits P among R), word (if Single P among R then singles P among R else 0), word (stands P among after R)⟩
/-- Lines that exist, each once. -/
def Among (c : Program) (among : List ℕ) : Prop := among.Nodup ∧ ∀ i ∈ among, i < c.plan.lines.val.length

theorem Counting.single_pos {P : Plan} {among : List ℕ} {R : Ring × Ring × ℕ} (h : Single P among R) : 0 < singles P among R := by
  by_contra e
  refine h.2 ?_
  unfold eights
  exact if_neg fun x => by have := h.1; omega
theorem Counting.mem_linesIn {P : Plan} {among : List ℕ} {ring : Ring} {i : ℕ} (h : i ∈ linesIn P among ring) : i ∈ among := (List.mem_filter.1 h).1
theorem Counting.linesIn_le [Mode] (h : Firm c n) {among : List ℕ} (ha : Among c among) (ring : Ring) : (linesIn c.plan among ring).length ≤ n := by
  have := (List.subperm_of_subset ha.1 (l₂ := List.range c.plan.lines.val.length) fun i hi => List.mem_range.2 (ha.2 i hi)).length_le
  have := List.length_filter_le (fun i => decide ((line c.plan i).ring = ring)) among
  have := h.lines_le
  simp only [List.length_range, linesIn] at *
  omega
theorem Counting.stands_le (h : Firm c n) {among : List ℕ} (ha : Among c among) (after : ℕ) (R : Ring × Ring × ℕ) :
    stands c.plan among after R ≤ max n after := by
  refine max_le (le_max_right ..) ((most_le fun x hx => ?_).trans (le_max_left ..))
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact standing_le h (mem_at (ha.2 i ((List.mem_append.1 hi).elim mem_linesIn mem_linesIn)))
theorem Counting.least_short (h : Firm c n) {among : List ℕ} (ha : Among c among) {R : Ring × Ring × ℕ} (hR : R ∈ rings) (l : ℕ) :
    (least (singles c.plan among R) l).length ≤ 32 := by
  have := sizes_le h ha hR; have := h.small
  rw [least_length]; exact depth_le_of (by omega) l
theorem Counting.fewest_le (h : Firm c n) {among : List ℕ} (ha : Among c among) {R : Ring × Ring × ℕ} (hR : R ∈ rings) :
    (fewest c.plan among R).length ≤ 66 ∧ ∀ b ∈ fewest c.plan among R, 2 ≤ b ∧ b ≤ 8 := by
  unfold fewest; split
  · exact ⟨(least_short h ha hR 0).trans (by norm_num), least_small _ _⟩
  · exact eights_small ..
theorem Counting.open_ge (P : Plan) (among : List ℕ) (after : ℕ) {R : Ring × Ring × ℕ} (hR : R ∈ rings) (hf : fewest P among R ≠ []) :
    stands P among after R + (fewest P among R).length + 1 ≤ openRound P among after :=
  le_most (List.mem_map.2 ⟨R, hR, if_neg hf⟩)
theorem Counting.fewest_single {P : Plan} {among : List ℕ} {R : Ring × Ring × ℕ} (h : Single P among R) :
    fewest P among R ≠ [] ∧ (fewest P among R).length = depth (singles P among R) 0 := by
  have e : (fewest P among R).length = depth (singles P among R) 0 := by rw [fewest, if_pos h, least_length]
  have := depth_pos (single_pos h) 0
  exact ⟨List.ne_nil_of_length_pos (by omega), e⟩
/-- The rounds and counts of a check are small, and the levels fit between the wires and Open. -/
theorem rounds_le (h : Firm c n) {among : List ℕ} (ha : Among c among) (after : ℕ) :
    openRound c.plan among after ≤ max n after + 67 ∧ verdictRound c.plan among after ≤ max n after + 68 ∧
    openRound c.plan among after < verdictRound c.plan among after ∧ ∀ R ∈ rings, let l := counts c.plan among after R
      l.length ≤ 66 ∧ (∀ b ∈ l, 2 ≤ b ∧ b ≤ 8) ∧ (l ≠ [] → l.length + 1 ≤ openRound c.plan among after) := by
  have a : openRound c.plan among after ≤ max n after + 67 := most_le fun x hx => by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
    have := stands_le h ha after R; have := (fewest_le h ha hR).1
    split <;> omega
  have b : most ((rings.filter (linesOf c.plan among · ≠ [])).map (stands c.plan among after)) ≤ max n after := most_le fun x hx => by
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hx
    exact stands_le h ha after R
  refine ⟨a, by unfold verdictRound; omega, by unfold verdictRound; omega, fun R hR => ?_⟩
  by_cases s : Single c.plan among R
  · have e := fewest_single s
    have o := open_ge c.plan among after hR e.1
    simp only [counts, if_pos s]
    refine ⟨(least_short h ha hR _).trans (by norm_num), least_small _ _, fun _ => ?_⟩
    have := depth_le_levels (n := singles c.plan among R) (l := openRound c.plan among after - 1 - stands c.plan among after R) (by omega)
    rw [least_length]; omega
  · have e : fewest c.plan among R = eights c.plan among R := if_neg s
    simp only [counts, if_neg s]
    exact ⟨(eights_small ..).1, (eights_small ..).2, fun x => by have := open_ge c.plan among after hR (e ▸ x); rw [e] at this; omega⟩

theorem Counting.words_nil {l : List ℕ} (h : l.length < 2 ^ 32) : (vec (l.map word)).val = [] ↔ l = [] := by
  rw [vec_val (by simpa using h), List.map_eq_nil_iff]
theorem Counting.words_len {l : List ℕ} (h : l.length < 2 ^ 32) : (vec (l.map word)).len = word l.length := by
  rw [len_eq, vec_val (by simpa using h), List.length_map]
theorem Counting.standsIn_eq (h : Firm c n) {among : List ℕ} (ha : Among c among) (ring : Ring) :
    runs.Program.stands c (vec ((linesIn c.plan among ring).map word)).deref =
      ok (word (most ((linesIn c.plan among ring).map fun i => standing c.plan (line c.plan i)))) := by
  have := linesIn_le h ha ring; have := h.small; have := h.lines_le
  have e : nats (vec ((linesIn c.plan among ring).map word)).deref.val = linesIn c.plan among ring := by
    rw [deref_val, vec_val (by simp; omega), nats_words fun x hx => by have := ha.2 x (mem_linesIn hx); omega]
  rw [stands_eq h _ fun i hi => ha.2 _ (mem_linesIn (ring := ring) (P := c.plan) (by rw [← e]; exact List.mem_map_of_mem hi)), e]
theorem Counting.standing_most (h : Firm c n) {among : List ℕ} (ha : Among c among) (ring : Ring) :
    most ((linesIn c.plan among ring).map fun i => standing c.plan (line c.plan i)) ≤ n := most_le fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact standing_le h (mem_at (ha.2 i (mem_linesIn hi)))
/-- Ring number i, with its lanes as a word. -/
theorem Counting.ringAt (i : Usize) (hi : i.val < 3) :
    Array.index_usize runs.RINGS i = ok (rings[i.val]!.1, rings[i.val]!.2.1, word rings[i.val]!.2.2) ∧ rings[i.val]! ∈ rings := by
  refine ⟨eq_ok ?_, mem_at hi⟩
  step as ⟨r, hr⟩
  have e1 : word 256 = 256#usize := (word_eq (x := 256#usize) rfl).symm
  have e2 : word 11 = 11#usize := (word_eq (x := 11#usize) rfl).symm
  have e3 : word 26 = 26#usize := (word_eq (x := 26#usize) rfl).symm
  obtain e | e | e : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  all_goals simp only [hr, runs.RINGS, e, rings]; simp [e1, e2, e3]
theorem Counting.due_eq (W : Words64) (h : Firm c n) (among : Slice Usize) (ha : Among c (nats among.val)) (i after : Usize) (hi : i.val < 3) :
    runs.Program.due c among i after = ok (dueOf c.plan (nats among.val) after.val rings[i.val]!) := by
  obtain ⟨e, hR⟩ := ringAt i hi
  have hs := h.small
  have z := sizes_le h ha hR
  unfold runs.Program.due
  simp only [e, bind_tc_ok, unc]
  generalize rings[i.val]! = R at *
  have s1 := standing_most h ha R.1
  have s2 := standing_most h ha R.2.1
  rw [sorted_eq W h among ⟨ha.1, fun j hj => ha.2 _ (List.mem_map_of_mem hj)⟩ hR]
  simp only [bind_tc_ok, unc, eights_eq W h ha hR, standsIn_eq h ha, larger_eq, empty_eq,
    words_nil ((eights_small c.plan (nats among.val) R).1.trans_lt (by norm_num))]
  have st : word (max after.val (word (max (word (most ((linesIn c.plan (nats among.val) R.1).map fun i => standing c.plan (line c.plan i)))).val
      (word (most ((linesIn c.plan (nats among.val) R.2.1).map fun i => standing c.plan (line c.plan i)))).val)).val) =
      word (stands c.plan (nats among.val) after.val R) := by
    rw [word_val (n := most _) (by omega), word_val (n := most _) (by omega), word_val (by omega), stands, linesOf, List.map_append, most_append]
    rfl
  have g : word (groups c.plan (nats among.val) R) = 0#usize ↔ groups c.plan (nats among.val) R = 0 := by
    rw [UScalar.eq_equiv, word_val (by omega)]; rfl
  rw [st]
  by_cases s : Single c.plan (nats among.val) R
  · have p := single_pos s
    rw [if_pos (by simpa [g, Single] using s), leastCode_eq W _ _ (by rw [word_val (by omega)]; omega), bind_tc_ok, word_val (by omega), dueOf, fewest,
      if_pos s, if_pos s]
    rfl
  · rw [if_neg (by simpa [g, Single] using s), dueOf, fewest, if_neg s, if_neg s, Build.Code.zero_word]
theorem Counting.open_eq (h : Firm c n) {among : List ℕ} (ha : Among c among) {after : ℕ} (hc : after < 2 ^ 31) {R : Ring × Ring × ℕ} (hR : R ∈ rings) :
    runs.Due.open (dueOf c.plan among after R) =
      ok (word (if fewest c.plan among R = [] then 0 else stands c.plan among after R + (fewest c.plan among R).length + 1)) := by
  have hs := h.small
  have a := stands_le h ha after R
  have b := (fewest_le h ha hR).1
  unfold runs.Due.open
  simp only [dueOf, empty_eq, bind_tc_ok, words_nil (b.trans_lt (by norm_num)), decide_eq_true_eq, words_len (b.trans_lt (by norm_num))]
  split
  · rw [Build.Code.zero_word]
  · rw [add_eq _ _ (by rw [word_val (by omega), word_val (by omega)]; omega), bind_tc_ok, word_val (by omega), word_val (by omega),
      add_eq _ _ (by rw [word_val (by omega)]; simp; omega), word_val (by omega)]
    rfl
theorem ringsDue_eq (W : Words64) (h : Firm c n) (among : Slice Usize) (ha : Among c (nats among.val)) (after : Usize)
    (hc : after.val < 2 ^ 31) : runs.Program.rings_due c among after =
      ok (vec ((rings.filter (linesOf c.plan (nats among.val) · ≠ [])).map (dueOf c.plan (nats among.val) after.val)),
        word (openRound c.plan (nats among.val) after.val), word (verdictRound c.plan (nats among.val) after.val)) := by
  have hs := h.small
  obtain ⟨r1, r2, -⟩ := rounds_le h ha after.val
  have three : rings.length = 3 := rfl
  have due := fun i hi => due_eq W h among ha i after hi
  generalize nats among.val = A at *
  let g (R : Ring × Ring × ℕ) : ℕ := if fewest c.plan A R = [] then 0 else stands c.plan A after.val R + (fewest c.plan A R).length + 1
  have hg (R) (hR : R ∈ rings) : g R ≤ openRound c.plan A after.val := le_most (List.mem_map_of_mem hR)
  have m1 (k : ℕ) : most ((rings.take k).map g) ≤ openRound c.plan A after.val := most_le fun x hx => by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
    exact hg R (List.mem_of_mem_take hR)
  have m2 (l : List (Ring × Ring × ℕ)) : most (l.map (stands c.plan A after.val)) ≤ max n after.val := most_le fun x hx => by
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hx
    exact stands_le h ha _ R
  have short (k : ℕ) : (((rings.take k).filter (linesOf c.plan A · ≠ [])).map (dueOf c.plan A after.val)).length ≤ 3 := by
    rw [List.length_map]; exact (List.length_filter_le ..).trans ((List.length_take_le' ..).trans three.le)
  have e : runs.Program.rings_due_loop ⟨0#usize, 3#usize⟩ c among after (alloc.vec.Vec.new runs.Due) 0#usize 0#usize =
      ok (vec ((rings.filter (linesOf c.plan A · ≠ [])).map (dueOf c.plan A after.val)), word (openRound c.plan A after.val),
        word (most ((rings.filter (linesOf c.plan A · ≠ [])).map (stands c.plan A after.val)))) := by
    unfold runs.Program.rings_due_loop
    refine range_eq _ (fun k => (vec (((rings.take k).filter (linesOf c.plan A · ≠ [])).map (dueOf c.plan A after.val)), word (most ((rings.take k).map g)),
      word (most (((rings.take k).filter (linesOf c.plan A · ≠ [])).map (stands c.plan A after.val))))) _ _ _ _ (by simp)
      (by simp [new_eq, Build.Code.zero_word]) ?_ ?_
    · intro i it it' _ hi e
      have hi : i.val < 3 := hi
      have hR := (ringAt i hi).2
      have l1 := linesIn_le h ha rings[i.val]!.1
      have l2 := linesIn_le h ha rings[i.val]!.2.1
      have tk : rings.take (i.val + 1) = rings.take i.val ++ [rings[i.val]!] := by
        rw [List.take_succ_eq_append_getElem (three ▸ hi), getElem!_pos rings _ (three ▸ hi)]
      have a1 := m1 i.val
      have a2 := hg _ hR
      have a3 := m2 ((rings.take i.val).filter (linesOf c.plan A · ≠ []))
      have a4 := stands_le h ha after.val rings[i.val]!
      have a5 := short i.val
      simp only [runs.Program.rings_due_loop.body, e, bind_tc_ok, uncurry_apply_pair, due i hi, open_eq h ha hc hR,
        larger_eq]
      rw [tk]
      generalize rings[i.val]! = R at *
      have d1 : (dueOf c.plan A after.val R).small.len = word (linesIn c.plan A R.1).length := words_len (by omega)
      have d2 : (dueOf c.plan A after.val R).whole.len = word (linesIn c.plan A R.2.1).length := words_len (by omega)
      have d3 : (dueOf c.plan A after.val R).stands.val = stands c.plan A after.val R := word_val (by omega)
      have d4 : (word (linesIn c.plan A R.1).length).val + (word (linesIn c.plan A R.2.1).length).val = (linesOf c.plan A R).length := by
        rw [word_val (by omega), word_val (by omega), linesOf, List.length_append]
      have d5 : (linesOf c.plan A R).length < 2 ^ 64 := by rw [linesOf, List.length_append]; omega
      rw [d1, d2, add_wide W _ _ (by omega), bind_tc_ok, d4, d3, word_val (n := most _) (by omega), word_val (n := most _) (by omega),
        word_val (n := ite _ _ _) (by exact lt_of_le_of_lt a2 (by omega)), List.filter_append, List.map_append, List.map_append, List.map_append,
        most_append, most_append]
      by_cases x : linesOf c.plan A R = []
      · rw [if_neg (by rw [gt_iff_lt, UScalar.lt_equiv, Build.Code.word_wide W d5]; simp [x]), List.filter_cons_of_neg (by simpa using x)]
        simp [most, g]
      · rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv, Build.Code.word_wide W d5]; exact List.length_pos_iff.2 x),
          List.filter_cons_of_pos (by simpa using x), push_eq _ _ (by rw [vec_val (by omega)]; omega), bind_tc_ok, snoc, vec_val (by omega)]
        simp [most, g]
    · intro it it' e
      simp only [runs.Program.rings_due_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      rfl
  have a := m2 (rings.filter (linesOf c.plan A · ≠ []))
  unfold runs.Program.rings_due
  simp only [e, bind_tc_ok, unc, larger_eq]
  rw [word_val (n := most _) (by omega), word_val (n := openRound ..) (by omega), add_eq _ _ (by rw [word_val (by omega)]; show _ + 1 < _; omega),
    bind_tc_ok, word_val (by omega), verdictRound, max_comm]
  rfl
theorem counts_eq (W : Words64) (h : Firm c n) {among : List ℕ} (ha : Among c among) {after : ℕ} (hc : after < 2 ^ 31)
    {R : Ring × Ring × ℕ} (hR : R ∈ rings) : runs.Due.counts (dueOf c.plan among after R) (word (openRound c.plan among after)) =
      ok (vec ((counts c.plan among after R).map word)) := by
  have hs := h.small
  have z := sizes_le h ha hR
  have r := (rounds_le h ha after).1
  have a := stands_le h ha after R
  unfold runs.Due.counts counts
  by_cases s : Single c.plan among R
  · have p := single_pos s
    have o := open_ge c.plan among after hR (fewest_single s).1
    have e1 : (word (openRound c.plan among after)).val = _ := word_val (by omega)
    have e2 : (word (singles c.plan among R)).val = _ := word_val (by omega)
    simp only [dueOf, if_pos s]
    rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv, e2]; exact p), sub_eq _ _ (by rw [e1]; simp; omega), bind_tc_ok, e1,
      sub_eq _ _ (by rw [word_val (by omega), word_val (by simp; omega)]; simp; omega), bind_tc_ok, leastCode_eq W _ _ (by omega), e2,
      word_val (n := stands ..) (by omega), word_val (n := openRound .. - _) (by simp; omega), word_val (by simp; omega)]
    rfl
  · simp only [dueOf, if_neg s, fewest, Build.Code.zero_word]
    rw [if_neg (by simp), cloneWords]

end Refine.SeedEngine.Batch.Full.Code
