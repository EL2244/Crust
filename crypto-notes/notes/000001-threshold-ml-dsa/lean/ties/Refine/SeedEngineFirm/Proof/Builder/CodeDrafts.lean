import Refine.SeedEngine.Proof.Full.Runs.Folds
import Refine.SeedEngine.Proof.Full.Finish.LinkTies
import Refine.SeedEngineFirm.Proof.Builder.Reads
/-! # The rings of a tally before their places are made -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set ruled vec snoc Makes most card need wire head told bare one addNode addShown addStep addLine Panel Starred Binary upto
  word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq last_eq len_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq need_eq need_true need_need
  need_congr ext' ext'' nodeAt idxMut_last mem_at Forms.bind_eq)
open Full (Mode Firm FormRing WireRing room lone)
variable {c d : Program} {n m : ℕ}

open Build.Code.Rows (Alike blocksAt SplitsAt eights_at)
open Full (least depth starOf)
open Full.Code (Among alikeIn groupsIn singlesIn weightOf range_eq nats_words)
open Full.Code.Counting (standingAll words_nil words_len most_take)

/-- The ring R of a tally, as the code holds it. -/
def draftOf (P : Plan) (l : List ℕ) (after : ℕ) (R : Ring × Ring × ℕ) : firm.Draft :=
  ⟨R.2.1, vec ((bySlot P l R.1).map word), vec ((bySlot P l R.2.1).map word), vec ((fewest P l R).map word), decide (Splits P l R),
    word (if Single P l R then singles P l R else 0), word (stands P l after R)⟩
theorem inSlot_eq (P : Plan) (l : List ℕ) (s : ℕ) (ring : Ring) : inSlot P l s ring = alikeIn P (Spread.inSlot P l s) ring := by
  rw [alikeIn, Spread.inSlot, List.filter_filter]
  refine List.filter_congr fun i _ => ?_
  have : Spread.slotAt P i = (line P i).slot.elim 0 (·.val) := by unfold Spread.slotAt; cases (line P i).slot <;> rfl
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, this, and_comm]; rfl
theorem filter_two {α : Type} (l : List α) (p q r : α → Bool) (h : ∀ x, (p x → r x) ∧ (q x → r x) ∧ ¬ (p x ∧ q x)) :
    (l.filter p).length + (l.filter q).length ≤ (l.filter r).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x
    simp only [List.filter_cons]
    cases e1 : p x <;> cases e2 : q x <;> cases e3 : r x <;> simp_all <;> omega
theorem upTo_le (P : Plan) (l : List ℕ) (ring : Ring) (k : ℕ) : ((List.range k).flatMap (inSlot P l · ring)).length ≤ l.length := by
  suffices _ ≤ (l.filter fun i => (line P i).slot.elim 0 (·.val) < k).length from this.trans (List.length_filter_le ..)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
    exact (Nat.add_le_add_right ih _).trans (filter_two l _ _ _ fun x => by simp only [decide_eq_true_eq]; omega)
theorem mem_bySlot {P : Plan} {l : List ℕ} {ring : Ring} {i : ℕ} (h : i ∈ bySlot P l ring) : i ∈ l :=
  let ⟨_, _, x⟩ := List.mem_flatMap.1 h; (List.mem_filter.1 x).1
theorem mem_linesOf {P : Plan} {l : List ℕ} {R : Ring × Ring × ℕ} {i : ℕ} (h : i ∈ linesOf P l R) : i ∈ l :=
  (List.mem_append.1 h).elim mem_bySlot mem_bySlot
theorem extend_eq (a b : List ℕ) (h : a.length + b.length < 2 ^ 32) : alloc.vec.Vec.extend_from_slice core.clone.CloneUsize (vec (a.map word))
    (vec (b.map word)).deref = ok (vec ((a ++ b).map word)) := by
  have e1 : (vec (a.map word)).val = a.map word := vec_val (by simp; omega)
  have e2 : (vec (b.map word)).deref.val = b.map word := by rw [deref_val, vec_val (by simp; omega)]
  have := Build.le_max h
  exact eq_ok (spec_mono (extend_spec' _ (fun _ => rfl) _ _ (by simpa [e1, e2] using this)) fun x hx =>
    vec_eq (by rw [hx, e1, e2, List.map_append]))
theorem eights_eq (P : Plan) (l : List ℕ) (R : Ring × Ring × ℕ) : eights P l R = blocksAt P R.2.1 R.2.2 0 (groups P l R) (singles P l R) := rfl
theorem eights_small (P : Plan) (l : List ℕ) (R : Ring × Ring × ℕ) : (eights P l R).length ≤ 66 ∧ ∀ b ∈ eights P l R, 2 ≤ b ∧ b ≤ 8 :=
  Full.Code.blocksAt_small ..
theorem single_pos {P : Plan} {l : List ℕ} {R : Ring × Ring × ℕ} (h : Single P l R) : 0 < singles P l R := by
  by_contra e
  refine h.2.2 ?_
  unfold eights
  exact if_neg fun x => by have := h.2.1; omega
theorem fewest_single {P : Plan} {l : List ℕ} {R : Ring × Ring × ℕ} (h : Single P l R) :
    fewest P l R ≠ [] ∧ (fewest P l R).length = depth (singles P l R) 0 := by
  have e : (fewest P l R).length = depth (singles P l R) 0 := by rw [fewest, if_pos h, Full.least_length]
  have := Full.depth_pos (single_pos h) 0
  exact ⟨List.ne_nil_of_length_pos (by omega), e⟩
theorem open_ge (P : Plan) (l : List ℕ) (after : ℕ) {all : List (Ring × Ring × ℕ)} {R : Ring × Ring × ℕ} (hR : R ∈ all)
    (hf : fewest P l R ≠ []) : stands P l after R + (fewest P l R).length + 1 ≤ openRound P l after all :=
  le_most (List.mem_map.2 ⟨R, hR, if_neg hf⟩)

variable [M : Mode]
/-- What the code asks of the two rings of a test. -/
def Pair (R : Ring × Ring × ℕ) : Prop := WireRing R.2.1 ∧ ¬ Binary R.2.1 ∧ (0 < R.2.2 ∧ R.2.2 ≤ 256) ∧ ∀ r, Alike r R.1 → r ≠ R.2.1
theorem rings_pair (hm : M.firm = true) (h : Firm c n) {R : Ring × Ring × ℕ} (hR : R ∈ rings c) : Pair R := by
  have w : 1 ≤ (c.wide.getD 1#usize).val ∧ (c.wide.getD 1#usize).val ≤ 41 := by
    cases e : c.wide with
    | none => simp
    | some b => exact h.wide b e
  simp only [rings, Full.rings, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with (rfl | rfl | rfl) | rfl
  rotate_right
  · exact ⟨.inr ⟨hm, _, rfl, w⟩, by simp [Binary], by simp, by rintro r (rfl | ⟨⟨_, rfl⟩, -⟩) <;> simp⟩
  all_goals exact ⟨Full.Served.wire (by simp [Full.Served, PlainRing]), by simp [Binary], by simp, by rintro r (rfl | ⟨⟨_, rfl⟩, -⟩) <;> simp⟩
omit M in
theorem ringAt_eq (c : Program) (i : Usize) (hi : i.val < 4) :
    firm.Program.ring_at c i = ok ((rings c)[i.val]!.1, (rings c)[i.val]!.2.1, word (rings c)[i.val]!.2.2) ∧ (rings c)[i.val]! ∈ rings c := by
  refine ⟨?_, mem_at (by simpa [rings, Full.rings] using hi)⟩
  have u : core.option.Option.unwrap_or c.wide 1#usize = c.wide.getD 1#usize := by cases c.wide <;> rfl
  unfold firm.Program.ring_at
  simp only [lift, bind_tc_ok, u]
  by_cases a : i.val < 3
  · rw [if_pos (by simpa using a), (Full.Code.Counting.ringAt i a).1, rings, Build.getElem!_prefix (List.prefix_append ..) (by exact a)]
  · rw [if_neg (by simpa using a), show i.val = 3 by omega, word_eq (x := 256#usize) (n := 256) rfl]; rfl
theorem load_le (h : Firm c n) {l : List ℕ} (ha : Among c l) :
    (l.map fun i => weightOf (line c.plan i) + starOf c.plan (line c.plan i)).sum ≤ 2 * n := by
  refine (Full.Code.sum_among c.plan.lines.val (fun L => weightOf L + starOf c.plan L) ha.1 ha.2).trans ?_
  have := h.sums.2.2.1
  have := h.stars
  rw [List.sum_map_add]
  unfold weightOf; omega
omit M in
theorem among_slot {l : List ℕ} (ha : Among c l) (s : ℕ) : Among c (Spread.inSlot c.plan l s) :=
  ⟨ha.1.filter _, fun i hi => ha.2 i (List.mem_filter.1 hi).1⟩
omit M in
theorem among_le {l : List ℕ} (ha : Among c l) : l.length ≤ c.plan.lines.val.length := by
  simpa using (List.subperm_of_subset ha.1 fun i hi => List.mem_range.2 (ha.2 i hi)).length_le
theorem slot_sizes (h : Firm c n) {l : List ℕ} (ha : Among c l) {R : Ring × Ring × ℕ} (hR : Pair R) (s : ℕ) :
    groupsIn c.plan (Spread.inSlot c.plan l s) R + singlesIn c.plan (Spread.inSlot c.plan l s) R ≤ 2 * n :=
  (Full.Code.sizes_wide _ _ fun _ _ a => ⟨fun b => hR.2.2.2 _ a (b.resolve_right fun x => hR.2.1 x.2), hR.2.2.1.1⟩).trans
    (load_le h (among_slot ha s))
omit M in
theorem sizes_at (P : Plan) (l : List ℕ) (R : Ring × Ring × ℕ) :
    groups P l R = most ((List.range P.terms.slots.val).map fun s => groupsIn P (Spread.inSlot P l s) R) ∧
    singles P l R = most ((List.range P.terms.slots.val).map fun s => singlesIn P (Spread.inSlot P l s) R) := by
  simp only [groups, singles, inSlot_eq]
  exact ⟨rfl, rfl⟩
theorem sizes_le (h : Firm c n) {l : List ℕ} (ha : Among c l) {R : Ring × Ring × ℕ} (hR : Pair R) :
    groups c.plan l R ≤ 2 * n ∧ singles c.plan l R ≤ 2 * n := by
  rw [(sizes_at ..).1, (sizes_at ..).2]
  constructor <;> refine most_le fun x hx => ?_ <;> obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx <;> have := slot_sizes h ha hR s <;> omega
theorem bySlot_eq (hm : M.firm = true) (h : Firm c n) (hn : n < 2 ^ 31) (among : Slice Usize) (ha : Among c (nats among.val)) (i : Usize)
    (hi : i.val < 4) : let R := (rings c)[i.val]!; firm.Program.by_slot c among i =
      ok (vec ((bySlot c.plan (nats among.val) R.1).map word), vec ((bySlot c.plan (nats among.val) R.2.1).map word),
        word (groups c.plan (nats among.val) R), word (singles c.plan (nats among.val) R)) := by
  intro R
  obtain ⟨e, hR⟩ := ringAt_eq c i hi
  replace hR := rings_pair hm h hR
  have hL := h.lines_le
  have len := among_le ha
  have av : among.val = (nats among.val).map word := by simp [nats, List.map_map, Function.comp_def]
  rw [(sizes_at ..).1, (sizes_at ..).2]
  unfold firm.Program.by_slot firm.Program.slots firm.Program.by_slot_loop
  simp only [e, bind_tc_ok, unc]
  generalize nats among.val = l at *
  change Pair R at hR
  refine range_eq _ (fun k => (vec (((List.range k).flatMap (inSlot c.plan l · R.1)).map word),
    vec (((List.range k).flatMap (inSlot c.plan l · R.2.1)).map word),
    word (most ((List.range k).map fun s => groupsIn c.plan (Spread.inSlot c.plan l s) R)),
    word (most ((List.range k).map fun s => singlesIn c.plan (Spread.inSlot c.plan l s) R)))) _ _ _ _ (by simp)
    (by simp [new_eq, Build.Code.zero_word]) ?_ ?_
  · intro s it it' _ _ z
    have b := among_slot ha s.val
    have b1 := among_le b
    have v : nats (vec ((Spread.inSlot c.plan l s.val).map word)).deref.val = Spread.inSlot c.plan l s.val := by
      rw [deref_val, vec_val (by simp; omega), nats_words fun x hx => by have := b.2 x hx; omega]
    have so := Full.Code.sorted_wide h (vec ((Spread.inSlot c.plan l s.val).map word)).deref
      ⟨by rw [v]; exact b.1, fun j hj => b.2 _ (v ▸ List.mem_map_of_mem hj)⟩ R (word R.2.2) (word_val (by have := hR.2.2.1; omega))
      (fun _ _ => ⟨fun a => ⟨fun b => hR.2.2.2 _ a (b.resolve_right fun x => hR.2.1 x.2), hR.2.2.1.1⟩, (·.resolve_right fun x => hR.2.1 x.2)⟩)
      (by rw [v]; have := load_le h b; omega)
    have u (r) := upTo_le c.plan l r (s.val + 1)
    have m (g : ℕ → ℕ) (hg : ∀ s, g s ≤ 2 * n) : word (max (word (most ((List.range s.val).map g))).val (word (g s.val)).val) =
        word (most ((List.range (s.val + 1)).map g)) := by
      have : most ((List.range s.val).map g) ≤ 2 * n := most_le fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact hg y
      have := hg s.val
      rw [word_val (by omega), word_val (by omega), List.range_succ, List.map_append, most_append]; simp [most]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, inSlot_eq c.plan l s.val] at u
    rw [v] at so
    simp only [firm.Program.by_slot_loop.body, z, bind_tc_ok, unc, Build.Code.inSlot_eq c l (by omega) ha.2 (by omega) among av s]
    refine Forms.bind_eq so ?_
    simp only [unc, larger_eq, bind_tc_ok, extend_eq _ _ ((u R.1).trans_lt (by omega)), extend_eq _ _ ((u R.2.1).trans_lt (by omega)),
      m _ fun s => (Nat.le_add_right ..).trans (slot_sizes h ha hR s), m _ fun s => (Nat.le_add_left ..).trans (slot_sizes h ha hR s)]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, inSlot_eq c.plan l s.val]
  · intro it it' z
    simp only [firm.Program.by_slot_loop.body, z, bind_tc_ok, unc]
    rfl
theorem standing_most (h : Firm c n) {l : List ℕ} (hl : ∀ i ∈ l, i < c.plan.lines.val.length) : most (l.map (standing c.plan)) ≤ n :=
  most_le fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact Full.Code.Counting.standingAll_le h (mem_at (hl i hi))
theorem standsIn_eq (h : Firm c n) {l : List ℕ} (hl : ∀ i ∈ l, i < c.plan.lines.val.length) (hk : l.length < 2 ^ 32) :
    runs.Program.stands c (vec (l.map word)).deref = ok (word (most (l.map (standing c.plan)))) := by
  have := h.small; have := h.lines_le
  have e : nats (vec (l.map word)).deref.val = l := by
    rw [deref_val, vec_val (by simpa using hk), nats_words fun x hx => by have := hl x hx; omega]
  rw [Full.Code.Counting.stands_any h _ fun i hi => hl _ (e ▸ List.mem_map_of_mem hi), e]
  rfl
theorem stands_le (h : Firm c n) {l : List ℕ} (ha : Among c l) (after : ℕ) (R : Ring × Ring × ℕ) : stands c.plan l after R ≤ max n after :=
  max_le (le_max_right ..) ((standing_most h fun i hi => ha.2 i (mem_linesOf hi)).trans (le_max_left ..))
theorem bySlot_le (h : Firm c n) {l : List ℕ} (ha : Among c l) (ring : Ring) : (bySlot c.plan l ring).length ≤ n :=
  (upTo_le ..).trans ((among_le ha).trans h.lines_le)
theorem least_short (h : Firm c n) (hn : n < 2 ^ 31) {l : List ℕ} (ha : Among c l) {R : Ring × Ring × ℕ} (hR : Pair R) (k : ℕ) :
    (least (singles c.plan l R) k).length ≤ 32 := by
  have := (sizes_le h ha hR).2
  rw [Full.least_length]; exact Full.depth_le_of (by omega) k
theorem fewest_le (h : Firm c n) (hn : n < 2 ^ 31) {l : List ℕ} (ha : Among c l) {R : Ring × Ring × ℕ} (hR : Pair R) :
    (fewest c.plan l R).length ≤ 66 := by
  unfold fewest; split
  · exact (least_short h hn ha hR 0).trans (by norm_num)
  · exact (eights_small ..).1
theorem draft_eq (W : Words64) (hm : M.firm = true) (h : Firm c n) (hn : n + 2 ^ 19 < 2 ^ 31) (among : Slice Usize) (ha : Among c (nats among.val))
    (after i : Usize) (hi : i.val < 4) : firm.Program.draft c among after i = ok (draftOf c.plan (nats among.val) after.val (rings c)[i.val]!) := by
  obtain ⟨e, hR⟩ := ringAt_eq c i hi
  replace hR := rings_pair hm h hR
  have z := sizes_le h ha hR
  unfold firm.Program.draft
  simp only [e, bind_tc_ok, unc, bySlot_eq hm h (by omega) among ha i hi]
  generalize (rings c)[i.val]! = R at *
  generalize nats among.val = l at *
  have p : (word R.2.2).val = R.2.2 := word_val (by have := hR.2.2.1; omega)
  have b (r) : (∀ i ∈ bySlot c.plan l r, i < c.plan.lines.val.length) ∧ (bySlot c.plan l r).length < 2 ^ 32 :=
    ⟨fun i hi => ha.2 i (mem_bySlot hi), (bySlot_le h ha r).trans_lt (by omega)⟩
  have s1 := standing_most h (b R.1).1
  have s2 := standing_most h (b R.2.1).1
  rw [eights_at W c (by rw [p]; exact hR.2.2.1) (by omega) _ (by simp), p, show (0#usize).val = 0 from rfl, ← eights_eq]
  simp only [bind_tc_ok, unc, standsIn_eq h (b _).1 (b _).2, larger_eq, Local.empty_eq,
    words_nil ((eights_small c.plan l R).1.trans_lt (by norm_num))]
  have st : word (max after.val (word (max (word (most ((bySlot c.plan l R.1).map (standing c.plan)))).val
      (word (most ((bySlot c.plan l R.2.1).map (standing c.plan)))).val)).val) = word (stands c.plan l after.val R) := by
    rw [word_val (n := most _) (by omega), word_val (n := most _) (by omega), word_val (by omega), stands, linesOf, List.map_append, most_append]
  have g : word (groups c.plan l R) = 0#usize ↔ groups c.plan l R = 0 := by rw [UScalar.eq_equiv, word_val (by omega)]; rfl
  rw [st]
  by_cases s : Single c.plan l R
  · have p := single_pos s
    rw [if_pos (by simpa [g, Single, and_assoc] using s), Full.Code.leastCode_eq W _ _ (by rw [word_val (by omega)]; omega), bind_tc_ok,
      word_val (by omega), draftOf, fewest, if_pos s, if_pos s]
    rfl
  · rw [if_neg (by simpa [g, Single, and_assoc] using s), draftOf, fewest, if_neg s, if_neg s, Build.Code.zero_word]
    rfl
/-- The rounds and counts of a tally are small, and the levels fit between the wires and Open. -/
theorem rounds_le (hm : M.firm = true) (h : Firm c n) (hn : n < 2 ^ 31) {l : List ℕ} (ha : Among c l) (after : ℕ) :
    openRound c.plan l after (rings c) ≤ max n after + 67 ∧ commitRound c.plan l after (rings c) ≤ max n after + 68 ∧
    openRound c.plan l after (rings c) < commitRound c.plan l after (rings c) ∧ ∀ R ∈ rings c, let k := counts c.plan l after (rings c) R
      k.length ≤ 66 ∧ (∀ b ∈ k, 2 ≤ b ∧ b ≤ 8) ∧ (k ≠ [] → after + k.length + 1 ≤ openRound c.plan l after (rings c)) := by
  have a : openRound c.plan l after (rings c) ≤ max n after + 67 := most_le fun x hx => by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
    have := stands_le h ha after R; have := fewest_le h hn ha (rings_pair hm h hR)
    split <;> omega
  have b : most ((taking c.plan l (rings c)).map (stands c.plan l after)) ≤ max n after := most_le fun x hx => by
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hx
    exact stands_le h ha after R
  refine ⟨a, by unfold commitRound; omega, by unfold commitRound; omega, fun R hR => ?_⟩
  have z : after ≤ stands c.plan l after R := le_max_left ..
  by_cases s : Single c.plan l R
  · have e := fewest_single s
    have o := open_ge c.plan l after hR e.1
    simp only [counts, if_pos s]
    refine ⟨(least_short h hn ha (rings_pair hm h hR) _).trans (by norm_num), Full.least_small _ _, fun _ => ?_⟩
    have := Full.depth_le_levels (n := singles c.plan l R) (l := openRound c.plan l after (rings c) - 1 - stands c.plan l after R) (by omega)
    rw [Full.least_length]; omega
  · have e : fewest c.plan l R = eights c.plan l R := if_neg s
    simp only [counts, if_neg s]
    exact ⟨(eights_small ..).1, (eights_small ..).2, fun x => by have := open_ge c.plan l after hR (e ▸ x); rw [e] at this; omega⟩
theorem drafts_eq (W : Words64) (hm : M.firm = true) (h : Firm c n) (among : Slice Usize) (ha : Among c (nats among.val)) (after : Usize)
    (hn : n + 2 ^ 19 < 2 ^ 31 ∧ after.val < 2 ^ 31) : firm.Program.drafts c among after =
      ok (vec ((taking c.plan (nats among.val) (rings c)).map (draftOf c.plan (nats among.val) after.val)),
        word (openRound c.plan (nats among.val) after.val (rings c)), word (commitRound c.plan (nats among.val) after.val (rings c))) := by
  obtain ⟨r1, r2, -⟩ := rounds_le hm h (by omega) ha after.val
  have four : (rings c).length = 4 := rfl
  have due := fun i hi => draft_eq W hm h hn.1 among ha after i hi
  generalize nats among.val = A at *
  let g (R : Ring × Ring × ℕ) : ℕ := if fewest c.plan A R = [] then 0 else stands c.plan A after.val R + (fewest c.plan A R).length + 1
  have hg (R) (hR : R ∈ rings c) : g R ≤ openRound c.plan A after.val (rings c) := le_most (List.mem_map_of_mem hR)
  have m1 (k : ℕ) : most (((rings c).take k).map g) ≤ openRound c.plan A after.val (rings c) := most_le fun x hx => by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
    exact hg R (List.mem_of_mem_take hR)
  have m2 (l : List (Ring × Ring × ℕ)) : most (l.map (stands c.plan A after.val)) ≤ max n after.val := most_le fun x hx => by
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hx
    exact stands_le h ha _ R
  have e : firm.Program.drafts_loop ⟨0#usize, 4#usize⟩ c among after (alloc.vec.Vec.new firm.Draft) 0#usize 0#usize =
      ok (vec ((taking c.plan A (rings c)).map (draftOf c.plan A after.val)), word (openRound c.plan A after.val (rings c)),
        word (most ((taking c.plan A (rings c)).map (stands c.plan A after.val)))) := by
    unfold firm.Program.drafts_loop
    refine range_eq _ (fun k => (vec ((taking c.plan A ((rings c).take k)).map (draftOf c.plan A after.val)), word (most (((rings c).take k).map g)),
      word (most ((taking c.plan A ((rings c).take k)).map (stands c.plan A after.val))))) _ _ _ _ (by simp)
      (by simp [new_eq, Build.Code.zero_word, taking]) ?_ ?_
    · intro i it it' _ hi e
      have hi : i.val < 4 := hi
      have hR := (ringAt_eq c i hi).2
      have l1 := bySlot_le h ha (rings c)[i.val]!.1
      have l2 := bySlot_le h ha (rings c)[i.val]!.2.1
      have l3 := fewest_le h (by omega) ha (rings_pair hm h hR)
      have tk : (rings c).take (i.val + 1) = (rings c).take i.val ++ [(rings c)[i.val]!] := by
        rw [List.take_succ_eq_append_getElem (four ▸ hi), getElem!_pos (rings c) _ (four ▸ hi)]
      have a1 := m1 i.val
      have a2 := hg _ hR
      have a3 := m2 (taking c.plan A ((rings c).take i.val))
      have a4 := stands_le h ha after.val (rings c)[i.val]!
      have a5 : ((taking c.plan A ((rings c).take i.val)).map (draftOf c.plan A after.val)).length ≤ 4 := by
        rw [List.length_map]; exact (List.length_filter_le ..).trans ((List.length_take_le' ..).trans four.le)
      obtain ⟨⟨b, _⟩, eb, hb⟩ := spec_imp_exists (Local.linked_spec (fun t ht => (h.ties t ht).2) (rings c)[i.val]!.2.1)
      simp only [firm.Program.drafts_loop.body, e, bind_tc_ok, uncurry_apply_pair, due i hi, larger_eq, Local.empty_eq]
      rw [tk]
      generalize (rings c)[i.val]! = R at *
      have d1 : (draftOf c.plan A after.val R).small.len = word (bySlot c.plan A R.1).length := words_len (by omega)
      have d2 : (draftOf c.plan A after.val R).whole.len = word (bySlot c.plan A R.2.1).length := words_len (by omega)
      have d3 : (draftOf c.plan A after.val R).stands.val = stands c.plan A after.val R := word_val (by omega)
      have d4 : (word (bySlot c.plan A R.1).length).val + (word (bySlot c.plan A R.2.1).length).val = (linesOf c.plan A R).length := by
        rw [word_val (by omega), word_val (by omega), linesOf, List.length_append]
      have d5 : (linesOf c.plan A R).length < 2 ^ 32 := by rw [linesOf, List.length_append]; omega
      have d6 : (draftOf c.plan A after.val R).blocks.val = [] ↔ fewest c.plan A R = [] := words_nil (by omega)
      have d7 : (draftOf c.plan A after.val R).blocks.len = word (fewest c.plan A R).length := words_len (by omega)
      refine Forms.bind_eq (a := word (most (((rings c).take i.val ++ [R]).map g))) ?_ ?_
      · rw [List.map_append, most_append]
        by_cases x : fewest c.plan A R = []
        · rw [if_pos (by simpa [d6] using x)]; simp [g, x, most]
        · rw [if_neg (by simpa [d6] using x), d7, add_eq _ _ (by rw [d3, word_val (by omega)]; omega), bind_tc_ok, d3, word_val (by omega),
            add_eq _ _ (by rw [word_val (by omega)]; simp; omega), bind_tc_ok, word_val (n := most _) (by omega),
            word_val (n := stands .. + _) (by omega), word_val (by simp; omega)]
          simp [g, x, most]
      have yes (x : linesOf c.plan A R ≠ [] ∨ ∃ i, GapIn c.plan R.2.1 i) : taking c.plan A ((rings c).take i.val ++ [R]) =
          taking c.plan A ((rings c).take i.val) ++ [R] := by rw [taking, List.filter_append, List.filter_cons_of_pos (by simpa using x)]; rfl
      rw [d1, d2, add_eq _ _ (by omega), bind_tc_ok, d4, d3, word_val (n := most _) (by omega),
        push_eq _ _ (by rw [vec_val (by omega)]; omega), snoc, vec_val (by omega), show (draftOf c.plan A after.val R).ring = R.2.1 from rfl, eb]
      simp only [bind_tc_ok, uncurry_apply_pair]
      by_cases x : linesOf c.plan A R = []
      · rw [if_neg (by rw [gt_iff_lt, UScalar.lt_equiv, word_val d5]; simp [x])]
        by_cases y : ∃ i, GapIn c.plan R.2.1 i
        · rw [if_pos (hb.2 y), yes (.inr y)]; simp [most_append, Build.most_cons]
        · rw [if_neg (mt hb.1 y), taking, taking, List.filter_append, List.filter_cons_of_neg (by simpa [x] using y)]; simp
      · rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv, word_val d5]; exact List.length_pos_iff.2 x), yes (.inl x)]; simp [most_append, Build.most_cons]
    · intro it it' e
      simp only [firm.Program.drafts_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      rfl
  have a := m2 (taking c.plan A (rings c))
  unfold firm.Program.drafts
  simp only [e, bind_tc_ok, unc, larger_eq]
  rw [word_val (n := most _) (by omega), word_val (n := openRound ..) (by omega), add_eq _ _ (by rw [word_val (by omega)]; show _ + 1 < _; omega),
    bind_tc_ok, word_val (by omega), commitRound, max_comm]
  rfl

end Refine.SeedEngineFirm.Builder.Code
