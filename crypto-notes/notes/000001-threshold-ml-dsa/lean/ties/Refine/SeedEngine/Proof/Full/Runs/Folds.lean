import Refine.SeedEngine.Proof.Full.Drawn
import Refine.SeedEngine.Proof.Full.Runs.Names
import Refine.SeedEngine.Proof.Full.Runs.Stages
import Refine.SeedEngine.Proof.Full.Runs.Due
/-! # The places and blinds of one ring of a check -/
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

/-- A loop that makes one item a turn is mapM. -/
theorem made_loop {α β : Type} (f : α → Makes β) (l : List α) (c : Program) (a b : Usize) (hab : a.val + l.length = b.val)
    (body : Span × Program × alloc.vec.Vec β → Result (ControlFlow (Span × Program × alloc.vec.Vec β) (alloc.vec.Vec β × Program)))
    (hs : ∀ (i : Usize) it it' k (hk : k < l.length) out, i.val = a.val + k → nextOf it = ok (some i, it') → out.val.length = k →
      body (it, ((l.take k).mapM (m := Makes) f c).2, out) = ok (.cont (it', (f l[k] ((l.take k).mapM (m := Makes) f c).2).2,
        snoc out (f l[k] ((l.take k).mapM (m := Makes) f c).2).1)))
    (hd : ∀ it it' d out, nextOf it = ok (none, it') → body (it, d, out) = ok (.done (out, d))) (hl : l.length < 2 ^ 32) :
    loop body (⟨a, b⟩, c, vec []) = ok (vec (l.mapM (m := Makes) f c).1, (l.mapM (m := Makes) f c).2) := by
  refine range_eq _ (fun k => (((l.take (k - a.val)).mapM (m := Makes) f c).2, vec ((l.take (k - a.val)).mapM (m := Makes) f c).1)) _ _ _ _
    (by omega) (by simp only [Nat.sub_self, List.take_zero]; rfl) ?_ ?_
  · intro i it it' h1 h2 e
    have hk : i.val - a.val < l.length := by omega
    have z := mapM_length f (l.take (i.val - a.val)) c
    rw [List.length_take, min_eq_left hk.le] at z
    rw [hs i it it' _ hk _ (by omega) e (by rw [vec_val (by omega), z]), snoc_vec' _ _ (by omega), show i.val + 1 - a.val = i.val - a.val + 1 by omega,
      List.take_succ_eq_append_getElem hk, mapM_snoc]
  · intro it it' e
    rw [hd _ _ _ _ e, show b.val - a.val = l.length by omega, List.take_length]

theorem level_eq (W : Words64) (h : Firm c n) {ring : Ring} (hr : Served ring) (b round : ℕ) (hb : 1 ≤ b ∧ b ≤ 8) :
    runs.Program.level c ring (word b) (word round) = ok (level ring c.plan.parties.preparers b round c) := by
  have hs := h.small
  have r := room_le26 hr (k := 2 * b - 2)
  have e : (word b).val = b := word_val (by omega)
  have e2 : (word (2 * b)).val = 2 * b := word_val (by omega)
  have e3 : (word (2 * b - 2)).val = 2 * b - 2 := word_val (by omega)
  unfold runs.Program.level
  rw [mul_wide W _ _ (by simp [e]; omega), bind_tc_ok, e, show (2#usize).val = 2 from rfl, sub_eq _ _ (by simp [e2]; omega), bind_tc_ok, e2,
    show (2#usize).val = 2 from rfl, step_eq' (by have := h.lens; omega) h.forced, bind_tc_ok, unc, Build.addStep_fst,
    masked_eq W h _ _ hr.wire _ _ _ _ ⟨by rw [e3]; omega, by omega⟩ fun _ => .inl rfl, bind_tc_ok]
  rfl
theorem levels_eq (W : Words64) (h : Firm c n) {ring : Ring} (hr : Served ring) {l : List ℕ} {weighed : ℕ} (s : Slice Usize)
    (e : s.val = l.map word) (hb : ∀ b ∈ l, 2 ≤ b ∧ b ≤ 8) (hs : n + 400 * l.length < 2 ^ 32 - 2 ^ 22) (h1 : weighed + l.length ≤ n) :
    runs.Program.levels c ring s (word weighed) =
      ok (vec (levels ring c.plan.parties.preparers l weighed c).1, (levels ring c.plan.parties.preparers l weighed c).2) := by
  unfold runs.Program.levels runs.Program.levels_loop levels
  refine made_loop _ _ c _ _ (by simp [e]) _ (fun i it it' k hk out hi z ho => ?_) (fun it it' d out z => ?_) (by simp; omega)
  · rw [List.length_zipIdx] at hk
    have hi : i.val = k := by simpa using hi
    have f := h.levels hr c.plan.parties.preparers (l := l.take k) (weighed := weighed) (fun b x => (hb b (List.mem_of_mem_take x)).2)
      (by simp; omega) (by simp; omega)
    rw [levels, show (l.take k).zipIdx = l.zipIdx.take k from List.ext_getElem (by simp) fun _ _ _ => by simp] at f
    have y := hb _ (List.getElem_mem hk)
    have w1 : (word weighed).val = weighed := word_val (by omega)
    have w2 : (word (weighed + 1)).val = weighed + 1 := word_val (by omega)
    simp only [runs.Program.levels_loop.body, z, bind_tc_ok, unc, sidx s i (by simp [e]; omega), e, hi]
    rw [add_eq _ _ (by simp [w1]; omega), bind_tc_ok, w1, show (1#usize).val = 1 from rfl, add_eq _ _ (by omega), bind_tc_ok, w2, hi,
      getElem!_pos (l.map word) _ (by simpa using hk), List.getElem_map, level_eq W f.1 hr _ _ ⟨by omega, y.2⟩, bind_tc_ok, unc,
      push_eq _ _ (by omega), bind_tc_ok, f.2.same.2.1]
    simp only [List.getElem_zipIdx, Nat.zero_add]
  · simp only [runs.Program.levels_loop.body, z, bind_tc_ok, unc]
theorem openers_eq (c : Program) : runs.Program.openers c = ok c.plan.parties.preparers := by
  unfold runs.Program.openers runs.Program.openers_loop
  refine Build.Code.loop_done ?_
  simp [runs.Program.openers_loop.body, openFromAll_eq, off_eq]
theorem last_eq' (W : Words64) (h : Firm c n) (hs : n + 40 < 2 ^ 32 - 2 ^ 22) {ring : Ring} (hr : Served ring) (l : List ℕ) (hl : l.length < 2 ^ 32)
    (round : ℕ) : runs.Program.last c ring (word l.length) (word round) = ok (lastMask ring c.plan.parties.preparers l round c) := by
  have r := room_le26 hr (k := 1)
  unfold runs.Program.last lastMask
  by_cases e : l = []
  · subst e; rw [if_pos (by exact Build.Code.zero_word), if_pos rfl]
  have k := h.drawnIn (m := n + 30) (by omega) .Mask .All hr.wire (count := 1#usize) 0#u32 false (by rw [listed_zero]; simp; omega) (by simp)
  rw [if_neg (fun q => e (List.length_eq_zero_iff.1 (by simpa [word_val hl] using congrArg UScalar.val q))), if_neg e,
    drawn_eq W h _ _ hr.wire _ ⟨by simp; omega, by simp⟩ fun _ => .inl rfl, bind_tc_ok, unc, openers_eq, bind_tc_ok]
  exact told_code k _ _ ring _ _ fun a u d => ok (some ((drawn .Mask .All ring 1#usize false c).1, a), d)
theorem copies_eq' (W : Words64) (h : Firm c n) (hs : n + 1700 * 15 < 2 ^ 32 - 2 ^ 22) (a : Wire) (ha : a.val < c.plan.nodes.val.length)
    (hc : (wire c a).count.val ≤ 62) (hf : 0 < c.plan.regions.val.length) (used : U32) (p : ℕ → Prop) (hp : ∀ s, used.val.testBit s ↔ p s) :
    runs.Program.copies c a used =
      let b := (List.range' 1 (c.plan.terms.slots.val - 1)).mapM (m := Makes) (fun s => if p s then
        apart .Blind (wire c a).ring (wire c a).count (word s) (some (word (c.plan.regions.val.length - 1))) else pure a) c
      ok (vec b.1, b.2) := by
  obtain ⟨t1, t2, t3, -, t5, t6, -⟩ := h.terms
  have l := h.lens
  have hr : Served (wire c a).ring := (h.wire ha).1.served
  unfold runs.Program.copies runs.Program.copies_loop
  dsimp only
  rw [sub_eq _ _ (by simp; omega), bind_tc_ok, new_eq]
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, show (1#usize).val = 1 from rfl]
  refine made_loop _ _ c _ _ (by simp; omega) _ (fun i it it' k hk out hi z ho => ?_) (fun it it' d out z => ?_) (by simp; omega)
  · rw [List.length_range'] at hk
    have hi : i.val = 1 + k := by simpa using hi
    have f := h.copies hr (count := (wire c a).count) (first := word (c.plan.regions.val.length - 1)) a p (k := k) (by omega) hc
      (by rw [word_val (by omega)]; omega) (by omega)
    rw [List.take_range'_of_length_ge hk.le]
    generalize (List.range' 1 k).mapM (m := Makes) _ c = d at f ⊢
    have hw : wire d.2 a = wire c a := f.2.node ha
    have ha' := ha.trans_le f.2.nodes.length_le
    simp only [runs.Program.copies_loop.body, z, bind_tc_ok, unc, Build.Code.shr_eq used i (by omega), lift, runs.Program.copy_if,
      nodeAt _ a ha', count_at _ a ha', hw, decide_eq_true_eq, Build.Code.bit_one_iff, hp, List.getElem_range', Nat.one_mul, ← hi,
      Build.word_of_val]
    split
    · rw [apart_eq W f.1 _ hr.wire _ _ _ (by omega), bind_tc_ok, unc, push_eq _ _ (by omega), bind_tc_ok]
    · rw [bind_tc_ok, unc, push_eq _ _ (by omega), bind_tc_ok]; rfl
  · simp only [runs.Program.copies_loop.body, z, bind_tc_ok, unc]

theorem fromBool_val (b : Bool) : (UScalar.cast_fromBool .Usize b).val = b.toNat := by
  cases b
  · rfl
  · show (1#System.Platform.numBits).toNat = 1
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
theorem cloneCounts (v : alloc.vec.Vec Usize) : alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem empty_eq {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty Global v = ok (decide (v.val = [])) := by
  unfold alloc.vec.Vec.is_empty; cases v.val <;> simp
theorem linesIn_le (c : Program) {among : List ℕ} (ha : Among c among) (ring : Ring) :
    (linesIn c.plan among ring).length ≤ c.plan.lines.val.length ∧ ∀ i ∈ linesIn c.plan among ring, i < c.plan.lines.val.length := by
  refine ⟨(List.length_filter_le ..).trans ?_, fun i hi => ha.2 i (List.mem_filter.1 hi).1⟩
  simpa using (List.subperm_of_subset ha.1 fun i hi => List.mem_range.2 (ha.2 i hi)).length_le
theorem nats_words {l : List ℕ} (h : ∀ i ∈ l, i < 2 ^ 32) : nats (l.map word) = l := by
  rw [nats, List.map_map]
  exact (List.map_congr_left fun i hi => word_val (h i hi)).trans (List.map_id _)
/-- One ring, on a program d that stands beside the program c at the start of the check. -/
theorem folds_eq (W : Words64) (h : Firm c n) {among : List ℕ} (ha : Among c among) {after : ℕ} (hc : after < 2 ^ 31) {d : Program} {m : ℕ}
    (hd : Firm d m) (b : Beside c d) (hm : max n after + 68 ≤ m) (hs : m + 60000 < 2 ^ 32 - 2 ^ 22) {R : Ring × Ring × ℕ} (hR : R ∈ rings) :
    runs.Program.folds d (dueOf c.plan among after R) (word (openRound c.plan among after)) (word (verdictRound c.plan among after)) =
      ok (folds c.plan among after R d) ∧
    Firm (folds c.plan among after R d).2 (m + 60000) ∧ Beside c (folds c.plan among after R d).2 := by
  obtain ⟨r1, r2, r3, r4⟩ := rounds_le h ha after
  obtain ⟨r4, r5, r6⟩ := r4 R hR
  obtain ⟨t1, t2, t3, -, t5, t6, -⟩ := h.terms
  have hr := served_whole hR
  have e0 := counts_eq W h ha hc hR
  have sm := linesIn_le c ha R.1
  have l4 := h.lens.2.2.2.1
  unfold folds
  generalize counts c.plan among after R = l at *
  generalize openRound c.plan among after = o at *
  generalize verdictRound c.plan among after = v at *
  dsimp only
  generalize hw : (if l = [] then v - 1 else o - 1 - l.length) = w
  have hw' : w + l.length ≤ m := by rw [← hw]; split <;> simp_all <;> omega
  have f1 := hd.levels hr c.plan.parties.preparers (l := l) (weighed := w) (fun x y => (r5 x y).2) (by omega) hw'
  have e1 := levels_eq W hd hr (l := l) (weighed := w) (vec (l.map word)).deref (by simp [vec_val (l := l.map word) (by simp; omega)]) r5
    (by omega) hw'
  rw [b.same.2.1] at e1
  generalize levels R.2.1 c.plan.parties.preparers l w d = p at *
  have f2 := f1.1.lastMask (by omega) hr c.plan.parties.preparers l (round := o) (by omega)
  have e2 := last_eq' W f1.1 (by omega) hr l (by omega) o
  have some' : (lastMask R.2.1 c.plan.parties.preparers l o p.2).1.isSome = !decide (l = []) := by unfold lastMask; split <;> simp [*]
  rw [(b.trans f1.2).same.2.1] at e2
  generalize lastMask R.2.1 c.plan.parties.preparers l o p.2 = q at *
  have b2 := (b.trans f1.2).trans f2.2
  generalize ht : (if l = [] then 1 else 2) = k
  have hk : k ≤ 2 := by rw [← ht]; split <;> omega
  have k1 : (word k).val = k := word_val (by omega)
  have km : k * c.plan.terms.n.val ≤ 62 := by nlinarith
  have k2 : (word (k * c.plan.terms.n.val)).val = _ := word_val (by omega)
  have rm := room_le26 (served_whole hR) (k := k * c.plan.terms.n.val)
  have f3 := f2.1.apart (m := m + 400 * l.length + 40 + 1700) (by omega) .Blind hr.wire (count := word (k * c.plan.terms.n.val)) (slot := 0#usize)
    (copy := none) (by rw [k2]; omega) (by omega) (by simp) nofun
  have b3 := b2.trans (beside_apart f2.1 .Blind R.2.1 (word (k * c.plan.terms.n.val)) 0#usize none)
  have e3 := apart_eq W f2.1 .Blind hr.wire (word (k * c.plan.terms.n.val)) 0#usize none (by omega)
  have ln := f2.1.lens
  have x1 : (apart .Blind R.2.1 (word (k * c.plan.terms.n.val)) 0#usize none q.2).1.val = q.2.plan.nodes.val.length :=
    word_val (n := q.2.plan.nodes.val.length) (by omega)
  have x2 : (apart .Blind R.2.1 (word (k * c.plan.terms.n.val)) 0#usize none q.2).2.plan.nodes.val = q.2.plan.nodes.val ++ [_] :=
    Build.snoc_val _ (by show q.2.plan.nodes.val.length + 1 < _; omega)
  have x3 : (apart .Blind R.2.1 (word (k * c.plan.terms.n.val)) 0#usize none q.2).2.plan.regions.val.length =
      q.2.plan.regions.val.length + 1 := Build.Code.snoc_length _ _ (by omega)
  generalize apart .Blind R.2.1 (word (k * c.plan.terms.n.val)) 0#usize none q.2 = a at *
  have x4 : wire a.2 a.1 = ⟨R.2.1, word (k * c.plan.terms.n.val), 0#usize, 0#u32, false, 0#usize, false,
      .Drawn (word q.2.plan.regions.val.length) 0#usize⟩ := by unfold wire node; rw [x1, x2]; exact Build.getElem!_snoc ..
  have sv : (vec ((linesIn c.plan among R.1).map word)).deref.val = (linesIn c.plan among R.1).map word := by
    simp [vec_val (l := (linesIn c.plan among R.1).map word) (by simp; omega)]
  have nw := nats_words (l := linesIn c.plan among R.1) fun i hi => by have := sm.2 i hi; omega
  obtain ⟨used, e4, u⟩ := spec_imp_exists (slotsOf_spec f3 (vec ((linesIn c.plan among R.1).map word)).deref (by
    rw [sv, b3.same.2.2.1]
    intro i hi
    exact sm.2 _ (nw ▸ List.mem_map_of_mem (f := UScalar.val) hi)))
  have e5 := copies_eq' W f3 (by omega) a.1 (by rw [x1, x2]; simp) (by rw [x4]; exact k2.trans_le km) (by omega) used (Uses c.plan among R) fun s => by
    rw [u, sv, nw, Uses]
    refine exists_congr fun i => and_congr_right fun hi => ?_
    have lt := sm.2 i hi
    have el : line a.2.plan i = line c.plan i := by unfold line; rw [b3.same.2.2.1]
    rw [el]
    refine or_congr Iff.rfl (exists_congr fun x => and_congr_right fun hx => ?_)
    rw [b3.node ((h.lines _ (line_eq lt ▸ List.getElem_mem lt)).2.2.2.1 _ (by simp only [lineWires, nats, List.mem_append, List.mem_map]; exact .inl (.inr ⟨x, hx, rfl⟩)))]
  have f4 := f3.copies hr (count := word (k * c.plan.terms.n.val)) (first := word q.2.plan.regions.val.length) a.1 (Uses c.plan among R)
    (k := c.plan.terms.slots.val - 1) (by omega) (by omega) (by rw [word_val (by omega)]; omega) (by omega)
  rw [x4, x3, Nat.add_sub_cancel, b3.same.1] at e5
  refine ⟨?_, f4.1.mono (by omega) hs, b3.trans f4.2⟩
  have lv : (vec (l.map word)).val = l.map word := vec_val (by simp; omega)
  have e6 : (if decide (l.map word = []) = true then word v - 1#usize else (do let i ← word o - 1#usize; i - word l.length)) = ok (word w) := by
    rw [← hw]
    by_cases z : l = []
    · rw [if_pos (by simp [z]), if_pos z, sub_eq _ _ (by rw [word_val (by omega)]; simp; omega), word_val (by omega)]; rfl
    · have := r6 z
      rw [if_neg (by simp [z]), if_neg z, sub_eq _ _ (by rw [word_val (by omega)]; simp; omega), bind_tc_ok, word_val (by omega),
        sub_eq _ _ (by rw [word_val (by omega), word_val (by omega)]; simp; omega), word_val (by omega), word_val (by omega)]; rfl
  have e7 : 1#usize + UScalar.cast_fromBool .Usize (!decide (l = [])) = ok (word k) := by
    rw [← ht]
    by_cases z : l = [] <;> simp only [z, decide_true, decide_false, Bool.not_true, Bool.not_false, if_true, if_false] <;>
      rw [add_eq _ _ (by rw [fromBool_val]; simp), fromBool_val] <;> rfl
  unfold runs.Program.folds
  simp only [e0, bind_tc_ok, empty_eq, lv, len_eq, List.length_map]
  rw [e6]
  simp only [bind_tc_ok, dueOf, e1, unc, e2, core.option.Option.is_some, some', lift, e7, b2.same.1]
  rw [mul_wide W _ _ (by rw [k1]; omega)]
  simp only [bind_tc_ok, k1, e3, unc, e4, e5, cloneCounts, new_eq]

end Refine.SeedEngine.Batch.Full.Code
