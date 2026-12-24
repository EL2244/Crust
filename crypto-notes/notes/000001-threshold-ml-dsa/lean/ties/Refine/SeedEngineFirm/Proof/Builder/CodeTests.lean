import Refine.SeedEngineFirm.Proof.Builder.CodeDrafts
import Refine.SeedEngineFirm.Proof.Builder.CodePlaces
import Refine.SeedEngine.Proof.Full.Runs.Check
/-! # The places and blinds of a tally -/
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

open Full (level levels apart masked mapM_keeps mapM_snoc mapM_length least)
open Full.Code (Among Keep keep_masked keep_apart keep_told range_eq nats_words made_loop mem_snoc)
open Full.Code.Counting (words_nil words_len)
variable [M : Mode] {e : Program} {T : ℕ} {ring : Ring}

/-- d has the lines of c, and its new places lie in the rounds up to T. -/
structure Stage (c d : Program) (m T : ℕ) : Prop where
  keep : Keep c d m
  lines : d.plan.lines = c.plan.lines
  rounds : ∀ s ∈ d.plan.steps.val, s ∈ c.plan.steps.val ∨ s.round.val ≤ T ∧ ∀ k, s.kind ≠ .Cut k
theorem Stage.refl (h : Firm c n) : Stage c c n T := ⟨.refl h, rfl, fun _ => .inl⟩
theorem Stage.trans (a : Stage c d n T) (b : Stage d e m T) : Stage c e m T :=
  ⟨a.keep.trans b.keep, b.lines.trans a.lines, fun s hs => (b.rounds s hs).elim (a.rounds s) .inr⟩
theorem Stage.mono (a : Stage c d n T) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 22) : Stage c d m T := ⟨a.keep.mono hm hs, a.lines, a.rounds⟩
theorem stage_apart (h : Firm c n) (hn : n + 258 < 2 ^ 32 - 2 ^ 22) (hr : WireRing ring) (u : Use) {s : ℕ} (hs : s < 32) {copy : Option Usize}
    (hc : ∀ i ∈ copy, i.val < c.plan.regions.val.length) : Stage c (apart u ring 1#usize (word s) copy c).2 (n + 258) T :=
  ⟨keep_apart h hn u hr (by have := Full.room_wire hr 1; simp at this ⊢; omega) (by rwa [word_val (by omega)]) hc, rfl, fun _ => .inl⟩
theorem stage_level (h : Firm c n) (hn : n + 4000 < 2 ^ 32 - 2 ^ 22) (hr : WireRing ring) (U : U32) {b r : ℕ} (hb : b ≤ 8)
    (h1 : 0 < r ∧ r ≤ n ∧ r ≤ T) : Stage c (level ring U b r c).2 (n + 4000) T := by
  have e1 : (word r).val = r := word_val (by omega)
  have e2 : (word (2 * b - 2)).val = 2 * b - 2 := word_val (by omega)
  have := Full.room_wire hr (2 * b - 2)
  obtain ⟨_, _, _, _, x⟩ := Full.Code.masked_steps (c := c) (bare (word r) .Kept ring (word (2 * b - 2)) U) .All 0#u32
  refine ⟨(keep_masked h hn (word r) .Kept (word (2 * b - 2)) U .All 0#u32 hr (by rw [e2]; omega) (by rw [e1]; omega)).1,
    (Full.Code.masked_same ..).2.2.2.2.2.2.2, fun s hs => (mem_snoc (by have := h.lens; omega) (x ▸ hs)).imp_right ?_⟩
  rintro rfl
  exact ⟨e1.trans_le h1.2.2, nofun⟩
theorem stage_levels (h : Firm c n) (hr : WireRing ring) (U : U32) {l : List ℕ} {w : ℕ} (hb : ∀ b ∈ l, b ≤ 8)
    (hs : n + 4000 * l.length < 2 ^ 32 - 2 ^ 22) (h1 : w + l.length ≤ n ∧ w + l.length ≤ T) :
    Stage c (levels ring U l w c).2 (n + 4000 * l.length) T := by
  have := mapM_keeps (fun b : ℕ × ℕ => level ring U b.1 (w + 1 + b.2)) (fun k d => Stage c d (n + 4000 * k) T) l.zipIdx c (.refl h)
    fun k hk d a => by
      rw [List.length_zipIdx] at hk
      rw [List.getElem_zipIdx]
      exact a.trans ((stage_level a.keep.firm (by omega) hr U (hb _ (List.getElem_mem hk)) (by omega)).mono (by omega) (by omega))
  rwa [List.length_zipIdx] at this
theorem levels_eq (W : Words64) (h : Firm c n) (hr : WireRing ring) {l : List ℕ} {w : ℕ} (s : Slice Usize) (e : s.val = l.map word)
    (hb : ∀ b ∈ l, 2 ≤ b ∧ b ≤ 8) (hs : n + 4000 * l.length < 2 ^ 32 - 2 ^ 22) (h1 : w + l.length ≤ n) :
    firm.Program.firm_levels c ring s (word w) = ok (vec (levels ring c.plan.parties.wide l w c).1, (levels ring c.plan.parties.wide l w c).2) := by
  unfold firm.Program.firm_levels firm.Program.firm_levels_loop levels
  rw [new_eq]
  refine made_loop _ _ c _ _ (by simp [e]) _ (fun i it it' k hk out hi z ho => ?_) (fun it it' d out z => ?_) (by simp; omega)
  · rw [List.length_zipIdx] at hk
    have hi : i.val = k := by simpa using hi
    have f := stage_levels (T := n) h hr c.plan.parties.wide (l := l.take k) (w := w) (fun b x => (hb b (List.mem_of_mem_take x)).2)
      (by simp; omega) (by simp; omega)
    rw [levels, show (l.take k).zipIdx = l.zipIdx.take k from List.ext_getElem (by simp) fun _ _ _ => by simp, List.length_take] at f
    generalize (l.zipIdx.take k).mapM (m := Makes) _ c = a at f
    have y := hb _ (List.getElem_mem hk)
    have r := Full.room_wire hr (2 * l[k] - 2)
    have w1 : (word w).val = w := word_val (by omega)
    have w2 : (word (w + 1)).val = w + 1 := word_val (by omega)
    have w3 : (word l[k]).val = l[k] := word_val (by omega)
    have w4 : (word (2 * l[k])).val = 2 * l[k] := word_val (by omega)
    have w5 : (word (2 * l[k] - 2)).val = 2 * l[k] - 2 := word_val (by omega)
    simp only [firm.Program.firm_levels_loop.body, z, bind_tc_ok, unc, sidx s i (by simp [e]; omega), e, hi]
    rw [add_eq _ _ (by simp [w1]; omega), bind_tc_ok, w1, show (1#usize).val = 1 from rfl, add_eq _ _ (by omega), bind_tc_ok, w2, hi,
      getElem!_pos (l.map word) _ (by simpa using hk), List.getElem_map, mul_wide W _ _ (by simp [w3]; omega), bind_tc_ok, w3,
      show (2#usize).val = 2 from rfl, sub_eq _ _ (by simp [w4]; omega), bind_tc_ok, w4, show (2#usize).val = 2 from rfl,
      Full.Code.step_eq' (by have := f.keep.firm.lens; omega) f.keep.firm.forced, bind_tc_ok, unc, Build.addStep_fst,
      Full.Code.masked_eq W f.keep.firm _ _ hr _ _ _ _ ⟨by rw [w5]; omega, by omega⟩ fun _ => .inl rfl, bind_tc_ok, unc,
      push_eq _ _ (by omega), bind_tc_ok, f.keep.parties]
    simp only [List.getElem_zipIdx, Nat.zero_add, level]
  · simp only [firm.Program.firm_levels_loop.body, z, bind_tc_ok, unc]
theorem stage_told (h : Firm c n) (hn : n + 3 < 2 ^ 32 - 2 ^ 22) (hr : WireRing ring) (U : U32) {r s : ℕ} (h1 : 0 < r ∧ r ≤ n ∧ r ≤ T) (hs : s < 32) :
    Stage c (told { bare (word r) .Open ring 1#usize U with slot := word s } c).2 (n + 3) T := by
  have e1 : (word r).val = r := word_val (by omega)
  refine ⟨keep_told h hn _ (by simp [bare]) ⟨e1.trans_le (by omega), (word_val (n := s) (by omega)).trans_lt hs, rfl⟩ (h1.1.trans_eq e1.symm)
    ⟨hr, rfl⟩, rfl,
    fun t ht => (mem_snoc (v := c.plan.steps) (by have := h.lens; omega) ht).imp_right ?_⟩
  rintro rfl
  exact ⟨e1.trans_le h1.2.2, nofun⟩
theorem stage_last (h : Firm c n) (hn : n + 519 < 2 ^ 32 - 2 ^ 22) (hr : WireRing ring) {r s : ℕ} (h1 : 0 < r ∧ r ≤ n ∧ r ≤ T) (hs : s < 32) :
    Stage c (last ring r s c).2 (n + 519) T :=
  have a := stage_apart (T := T) h (by omega) hr .Mask hs (copy := none) nofun
  have b := stage_told (T := T) a.keep.firm (by omega) hr c.plan.parties.narrow (r := r) (by omega) hs
  (a.trans b).trans (stage_apart b.keep.firm (by omega) hr .Blind hs nofun)
theorem stage_lasts (h : Firm c n) (hr : WireRing ring) {r : ℕ} (l : List ℕ) (h1 : l ≠ [] → 0 < r ∧ r ≤ n ∧ r ≤ T) (hl : ∀ s ∈ l, s < 32)
    (hs : n + 519 * l.length < 2 ^ 32 - 2 ^ 22) : Stage c (l.mapM (m := Makes) (last ring r) c).2 (n + 519 * l.length) T :=
  mapM_keeps (last ring r) (fun k d => Stage c d (n + 519 * k) T) l c (.refl h) fun k hk d a =>
    have := h1 (List.ne_nil_of_length_pos (by omega))
    a.trans ((stage_last a.keep.firm (by omega) hr (by omega) (hl _ (List.getElem_mem hk))).mono (by omega) (by omega))
theorem lasts_eq (W : Words64) (h : Firm c n) (hn : n + 8304 < 2 ^ 32 - 2 ^ 22) (hr : WireRing ring) {r : ℕ} (h1 : 0 < r ∧ r ≤ n) (U : U32)
    (q : ℕ → Bool) (hq : ∀ s, U.val.testBit s ↔ q s) : let a := ((List.range c.plan.terms.slots.val).filter q).mapM (m := Makes) (last ring r) c
    firm.Program.lasts c ring (word r) U = ok (vec a.1, a.2) := by
  have sl := h.slots_le.1
  unfold firm.Program.lasts firm.Program.lasts_loop
  refine range_eq _ (fun k => ((((List.range k).filter q).mapM (m := Makes) (last ring r) c).2,
    vec (((List.range k).filter q).mapM (m := Makes) (last ring r) c).1)) _ _ _ _ (by simp) (Prod.ext rfl (new_eq _)) ?_ ?_
  · intro i it it' _ hi z
    have le : ((List.range i.val).filter q).length ≤ i.val := (List.length_filter_le ..).trans (by simp)
    have f := stage_lasts (T := n) (r := r) h hr ((List.range i.val).filter q) (fun _ => by omega)
      (fun s hs => by have := List.mem_range.1 (List.mem_filter.1 hs).1; omega) (by omega)
    have ln := mapM_length (last ring r) ((List.range i.val).filter q) c
    simp only [firm.Program.lasts_loop.body, z, bind_tc_ok, unc, Build.Code.shr_eq U i (by omega), lift, Build.Code.bit_one_iff, hq,
      List.range_succ, List.filter_append, List.filter_singleton]
    cases q i.val
    · simp
    rw [if_pos rfl, cond_true, mapM_snoc]
    generalize ((List.range i.val).filter q).mapM (m := Makes) (last ring r) c = a at f ln
    have x := stage_apart (T := n) f.keep.firm (by omega) hr .Mask (s := i.val) (by omega) (copy := none) nofun
    have y := stage_told (T := n) x.keep.firm (by omega) hr a.2.plan.parties.narrow (r := r) (s := i.val) (by omega) (by omega)
    rw [Build.word_of_val] at x y
    rw [Full.Code.apart_eq W f.keep.firm _ hr _ _ _ (by simp), bind_tc_ok]
    refine (Full.Code.told_code x.keep.firm _ _ _ _ _ fun p _ d => do
      let (s1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Step) d.plan.steps p
      let (blind, self4) ← Program.apart { d with plan := { d.plan with steps := back { s1 with slot := i } } } .Blind ring 1#usize i none
      let out1 ← alloc.vec.Vec.push (vec a.1) ⟨i, (apart .Mask ring 1#usize i none a.2).1, p, blind⟩
      ok (ControlFlow.cont (it', self4, out1))).trans ?_
    simp only [Build.told_steps, Build.told_fst, idxMut_last _ _ ((Nat.add_le_add_left (show 1 ≤ 99 by omega) _).trans_lt x.keep.firm.lens.2.1), bind_tc_ok, unc]
    refine Forms.bind_eq (Full.Code.apart_eq W y.keep.firm _ hr _ _ _ (by simp)) ?_
    rw [unc, Build.Code.push_map _ (by omega), bind_tc_ok, last, Build.word_of_val]
    rfl
  · intro it it' z
    simp only [firm.Program.lasts_loop.body, z, bind_tc_ok, unc]
/-- The blind in slot s, where the first blind has the region with number first. -/
def blindAt (ring : Ring) (Part : ℕ → Prop) (first s : ℕ) : Makes (Option Wire) := fun d => if Part s then
  let a := apart .Blind ring 1#usize (word s) (if first < d.plan.regions.val.length then some (word first) else none) d; (some a.1, a.2)
  else (none, d)
theorem stage_blinds (h : Firm c n) (hr : WireRing ring) (Part : ℕ → Prop) (first : ℕ) {k : ℕ} (hk : k ≤ 16) (hn : n + 4128 < 2 ^ 32 - 2 ^ 22) :
    Stage c ((List.range k).mapM (m := Makes) (blindAt ring Part first) c).2 (n + 258 * k) T := by
  have := mapM_keeps (blindAt ring Part first) (fun k d => Stage c d (n + 258 * k) T) (List.range k) c (.refl h) fun j hj d a => by
    rw [List.length_range] at hj
    obtain ⟨l1, l2, l3⟩ : n + 258 * j + 258 ≤ n + 258 * (j + 1) ∧ n + 258 * (j + 1) < 2 ^ 32 - 2 ^ 22 ∧ n + 258 * j ≤ n + 258 * (j + 1) := by omega
    rw [List.getElem_range, blindAt]
    split
    · refine a.trans ((stage_apart a.keep.firm (l1.trans_lt l2) hr .Blind (hj.trans_le (hk.trans (by norm_num))) fun i hi => ?_).mono l1 l2)
      split at hi <;> cases hi
      exact (Full.word_le _).trans_lt ‹_›
    · exact a.mono l3 l2
  rwa [List.length_range] at this
theorem blind_eq (W : Words64) (h : Firm c n) (hn : n + 4128 < 2 ^ 32 - 2 ^ 22) (hr : WireRing ring) (U : U32) (Part : ℕ → Prop)
    (hp : ∀ s, U.val.testBit s ↔ Part s) : firm.Program.blind c ring U = ok (vec (blinds ring Part c).1, (blinds ring Part c).2) ∧
      Stage c (blinds ring Part c).2 (n + 4128) T := by
  have sl := h.slots_le.1
  have e0 : blinds ring Part c = (List.range (if ∃ s, Part s then c.plan.terms.slots.val else 0)).mapM (m := Makes)
    (blindAt ring Part c.plan.regions.val.length) c := rfl
  rw [e0]
  refine ⟨?_, (stage_blinds h hr _ _ (by split <;> omega) hn).mono (by split <;> omega) hn⟩
  obtain ⟨v, e1, hv⟩ := spec_imp_exists (fromElem_spec (core.option.Option.Insts.CoreCloneClone Wire.Insts.CoreCloneClone) none rfl
    c.plan.terms.slots)
  have key (b : Usize) (hb : b.val ≤ c.plan.terms.slots.val) : firm.Program.blind_loop ⟨0#usize, b⟩ c ring U v c.plan.regions.len =
      let a := (List.range b.val).mapM (m := Makes) (blindAt ring Part c.plan.regions.val.length) c
      ok (a.2, vec (a.1 ++ List.replicate (c.plan.terms.slots.val - b.val) none)) := by
    unfold firm.Program.blind_loop
    refine range_eq _ (fun k => let a := (List.range k).mapM (m := Makes) (blindAt ring Part c.plan.regions.val.length) c
      (a.2, vec (a.1 ++ List.replicate (c.plan.terms.slots.val - k) none))) _ _ _ _ (by simp) (Prod.ext rfl (vec_eq hv)) ?_ ?_
    · intro i it it' _ hi z
      have f := stage_blinds (T := n) h hr Part c.plan.regions.val.length (k := i.val) (by omega) hn
      have ln := mapM_length (blindAt ring Part c.plan.regions.val.length) (List.range i.val) c
      rw [List.length_range] at ln
      rw [List.range_succ, mapM_snoc]
      generalize (List.range i.val).mapM (m := Makes) _ c = a at f ln
      have r : List.replicate (c.plan.terms.slots.val - i.val) (none : Option Wire) =
          none :: List.replicate (c.plan.terms.slots.val - (i.val + 1)) none := by rw [← List.replicate_succ]; congr 1; omega
      have vv : (vec (a.1 ++ List.replicate (c.plan.terms.slots.val - i.val) none)).val = _ := vec_val (by simp; omega)
      simp only [firm.Program.blind_loop.body, z, bind_tc_ok, unc, Build.Code.shr_eq U i (by omega), lift, Build.Code.bit_one_iff, hp, blindAt,
        Build.word_of_val]
      split
      · refine Forms.bind_eq (a := if c.plan.regions.val.length < a.2.plan.regions.val.length then some (word c.plan.regions.val.length) else none)
          (by simp only [gt_iff_lt, UScalar.lt_equiv, ← len_eq]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; split <;> rfl) ?_
        rw [Full.Code.apart_eq W f.keep.firm _ hr _ _ _ (by simp), bind_tc_ok, unc, idxMut _ i (by rw [vv]; simp; omega), bind_tc_ok, vv, r, unc]
        dsimp only
        rw [List.set_append_right _ _ ln.le, ln, Nat.sub_self, List.set_cons_zero, List.append_assoc]
        rfl
      · rw [r, List.append_assoc]; rfl
    · intro it it' z
      simp only [firm.Program.blind_loop.body, z, bind_tc_ok, unc]
  unfold firm.Program.blind
  simp only [e1, bind_tc_ok, Local.zero_iff hp]
  by_cases x : ∃ s, Part s
  · have l : v.len.val = c.plan.terms.slots.val := by simp [hv]
    simp only [x, not_true, if_false, if_true, bind_tc_ok, key v.len l.le, l, unc, Nat.sub_self, List.replicate_zero, List.append_nil]
  · simp only [x, not_false_eq_true, if_true, if_false, bind_tc_ok, key 0#usize (by simp), unc, new_eq]
    rfl
theorem partIn_iff (h : Firm c n) (k : Stage c d m T) {i : ℕ} (hi : i < c.plan.lines.val.length) (s : ℕ) :
    PartIn d.plan (line c.plan i) s ↔ PartIn c.plan (line c.plan i) s := by
  unfold PartIn
  rw [k.keep.numbers]
  refine or_congr Iff.rfl (or_congr (exists_congr fun w => and_congr_right fun hw => ?_) (and_congr_right' (exists_congr fun x =>
    and_congr_right fun hx => exists_congr fun b => and_congr_right fun hb => ?_)))
  · rw [(k.keep.node ((h.lines _ (mem_at hi)).2.2.2.1 _ (by
      simp only [Full.lineWires, nats, List.mem_append, List.mem_map]; exact .inl (.inr ⟨w, hw, rfl⟩)))).2]
  · rw [(k.keep.node ((h.numbers x hx).2.2 b hb)).2]
theorem gapPart_iff (h : Firm c n) (k : Keep c d m) (ring : Ring) (s : ℕ) : GapPart d.plan ring s ↔ GapPart c.plan ring s := by
  have e (i) : sides d.plan i = sides c.plan i := by unfold sides; rw [k.ties]
  unfold GapPart GapIn modOf
  simp only [k.ties, e, and_assoc]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have x (w) (hw : w ∈ sides c.plan i) : node d.plan w = node c.plan w := (k.node ((h.ties i hi).2 w hw)).2
  rw [if_congr (exists_congr fun w => and_congr_right fun hw => by rw [x w (List.mem_of_mem_head? hw)] :
    (∃ w ∈ (sides c.plan i).head?, (node d.plan w).ring = .Short) ↔ ∃ w ∈ (sides c.plan i).head?, (node c.plan w).ring = .Short) rfl rfl]
  exact and_congr_right' (or_congr Iff.rfl (exists_congr fun w => and_congr_right fun hw => by rw [x w hw]))
theorem parts_eq (h : Firm c n) (x : Program) (k : Stage c { x with slot := 0#usize } m T) {l : List ℕ} (hl : ∀ i ∈ l, i < c.plan.lines.val.length)
    (hk : l.length < 2 ^ 32) : ∃ a b, firm.Program.parts_in x (vec (l.map word)).deref = ok (a, b) ∧
      (∀ s, a.val.testBit s ↔ ∃ i ∈ l, PartIn c.plan (line c.plan i) s) ∧
      ∀ s, b.val.testBit s ↔ ∃ i ∈ l, Slots.Multiplies (line c.plan i) ∧ (line c.plan i).slot.elim 0 (·.val) = s := by
  have := h.small; have := h.lines_le
  have f := k.keep.firm
  have e : nats (vec (l.map word)).deref.val = l := by
    rw [deref_val, vec_val (by simpa using hk), nats_words fun x hx => by have := hl x hx; omega]
  have el (i) : line x.plan i = line c.plan i := by unfold line; rw [show x.plan.lines = _ from k.lines]
  obtain ⟨⟨a, b⟩, z, y1, y2⟩ := spec_imp_exists (Local.parts_in_spec (c := x) (fun y hy => (f.nodes y hy).2.2.2.1)
    (fun y hy => (f.numbers y hy).2.2) (vec (l.map word)).deref fun i hi => by
      have lt : i < x.plan.lines.val.length := by rw [show x.plan.lines = _ from k.lines]; exact hl i (e ▸ hi)
      obtain ⟨-, -, -, w, -, s⟩ := f.lines _ (mem_at lt)
      exact ⟨lt, s, fun a ha => w _ (by simp only [Full.lineWires, nats, List.mem_append, List.mem_map]; exact .inl (.inr ⟨a, ha, rfl⟩))⟩)
  simp only [e, el] at y1 y2
  exact ⟨a, b, z, fun s => (y1 s).trans (exists_congr fun i => and_congr_right fun hi => partIn_iff h k (hl i hi) s), y2⟩

end Refine.SeedEngineFirm.Builder.Code
