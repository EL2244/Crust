import Refine.SeedEngineFirm.Proof.Builder.CodeTests
/-! # A tally -/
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

open Full (levels least mapM_keeps mapM_snoc mapM_length settle)
open Full.Code (Among Keep range_eq nats_words snoc_vec')
open Full.Code.Counting (words_nil words_len cloneWords)
variable [M : Mode]

/-- One ring, on a program that stands at a stage after the program c at the start of the tally. -/
theorem test_eq (W : Words64) (hm : M.firm = true) (h : Firm c n) {l : List ℕ} (ha : Among c l) {after : ℕ} (hn : n < 2 ^ 31 ∧ after < 2 ^ 31)
    {R : Ring × Ring × ℕ} (hR : R ∈ rings c) (x : Program) (k : Stage c { x with slot := 0#usize } m (commitRound c.plan l after (rings c)))
    (h1 : max n after + 68 ≤ m) (hs : m + 2 ^ 19 < 2 ^ 32 - 2 ^ 22) : let a := test c.plan l after (rings c) R { x with slot := 0#usize }
    firm.Program.test x (draftOf c.plan l after R) (word after) (word (openRound c.plan l after (rings c)))
      (word (commitRound c.plan l after (rings c))) = ok a ∧ Stage c a.2 (m + 2 ^ 19) (commitRound c.plan l after (rings c)) := by
  obtain ⟨r1, r2, r3, r4⟩ := rounds_le hm h hn.1 ha after
  obtain ⟨r4, r5, r6⟩ := r4 R hR
  have hp := rings_pair hm h hR
  have hr := hp.1
  have sl := h.slots_le.1
  have b (r) : (∀ i ∈ bySlot c.plan l r, i < c.plan.lines.val.length) ∧ (bySlot c.plan l r).length < 2 ^ 32 :=
    ⟨fun i hi => ha.2 i (mem_bySlot hi), (bySlot_le h ha r).trans_lt (by omega)⟩
  obtain ⟨a1, b1, p1, x1, y1⟩ := parts_eq h x k (b R.1).1 (b R.1).2
  obtain ⟨a2, b2, p2, x2, y2⟩ := parts_eq h x k (b R.2.1).1 (b R.2.1).2
  have e0 : (if (draftOf c.plan l after R).single > 0#usize then do
        let i ← word (openRound c.plan l after (rings c)) - 1#usize
        let i1 ← i - (draftOf c.plan l after R).stands
        runs.least (draftOf c.plan l after R).single i1
      else alloc.vec.CloneVec.clone core.clone.CloneUsize (draftOf c.plan l after R).blocks) =
      ok (vec ((counts c.plan l after (rings c) R).map word)) := by
    have z := (sizes_le h ha hp).2
    have a := stands_le h ha after R
    unfold counts
    by_cases s : Single c.plan l R
    · have p := single_pos s
      have o := open_ge c.plan l after hR (fewest_single s).1
      have e1 : (word (openRound c.plan l after (rings c))).val = _ := word_val (by omega)
      have e2 : (word (singles c.plan l R)).val = _ := word_val (by omega)
      simp only [draftOf, if_pos s]
      rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv, e2]; exact p), sub_eq _ _ (by rw [e1]; simp; omega), bind_tc_ok, e1,
        sub_eq _ _ (by rw [word_val (by omega), word_val (by simp; omega)]; simp; omega), bind_tc_ok, Full.Code.leastCode_eq W _ _ (by omega), e2,
        word_val (n := stands ..) (by omega), word_val (n := openRound .. - _) (by simp; omega), word_val (by simp; omega)]
      rfl
    · simp only [draftOf, if_neg s, fewest, Build.Code.zero_word]
      rw [if_neg (by simp), cloneWords]
  have run : x.plan.run = c.plan.run := k.keep.rest.2.1
  unfold test firm.Program.test
  rw [e0]
  generalize counts c.plan l after (rings c) R = B at *
  generalize openRound c.plan l after (rings c) = o at *
  generalize commitRound c.plan l after (rings c) = v at *
  dsimp only
  generalize hw : (if c.plan.run = true then if B = [] then v - 1 else o - 1 - B.length else after) = w
  have hw' : w + B.length ≤ m ∧ (B ≠ [] → w + B.length ≤ v) := by
    rw [← hw]; by_cases z : B = [] <;> simp only [z, if_true, if_false, List.length_nil, ne_eq, not_true, not_false_eq_true, true_imp_iff,
      false_imp_iff, and_true] at r6 ⊢ <;> split <;> omega
  have lv : (vec (B.map word)).val = B.map word := vec_val (by simp; omega)
  have f1 : Stage { x with slot := 0#usize } (levels R.2.1 c.plan.parties.wide B w { x with slot := 0#usize }).2 (m + 4000 * B.length) v := by
    by_cases z : B = []
    · subst z; exact .refl k.keep.firm
    · exact stage_levels k.keep.firm hr _ (fun a y => (r5 a y).2) (by omega) ⟨hw'.1, hw'.2 z⟩
  have e1 := levels_eq W k.keep.firm hr (l := B) (w := w) (vec (B.map word)).deref (by rw [deref_val, lv]) r5 (by omega) hw'.1
  rw [k.keep.parties] at e1
  generalize levels R.2.1 c.plan.parties.wide B w { x with slot := 0#usize } = p at *
  have g1 := k.trans f1
  generalize hq : (fun s => decide (B ≠ [] ∧ ∃ i ∈ linesOf c.plan l R, Slots.Multiplies (line c.plan i) ∧ (line c.plan i).slot.elim 0 (·.val) = s)) = q
  have ql : ((List.range c.plan.terms.slots.val).filter q).length ≤ 16 := (List.length_filter_le ..).trans (by simpa using sl)
  have f2 := stage_lasts (T := v) g1.keep.firm hr (r := o) ((List.range c.plan.terms.slots.val).filter q) (fun z => by
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ z
      have := r6 (of_decide_eq_true (hq ▸ (List.mem_filter.1 hs).2 :)).1
      omega) (fun s hs => by have := List.mem_range.1 (List.mem_filter.1 hs).1; omega) (by omega)
  have e2 : (if decide (B = []) = true then ok (p.2, alloc.vec.Vec.new Last) else do
        let (lasts1, self3) ← firm.Program.lasts p.2 R.2.1 (word o) (b1 ||| b2)
        ok (self3, lasts1)) = let a := ((List.range c.plan.terms.slots.val).filter q).mapM (m := Makes) (last R.2.1 o) p.2; ok (a.2, vec a.1) := by
    by_cases z : B = []
    · rw [if_pos (decide_eq_true z), List.filter_eq_nil_iff.2 fun s _ => by simp [← hq, z], new_eq]; rfl
    · have := r6 z
      rw [if_neg (by simpa using z), lasts_eq W g1.keep.firm (by omega) hr (by omega) _ q fun s => by
        simp only [← hq, Local.or_bit, y1, y2, linesOf, List.mem_append, or_and_right, exists_or, decide_eq_true_eq, ne_eq, z, not_false_eq_true,
          true_and], g1.keep.terms, bind_tc_ok]
      rfl
  generalize ((List.range c.plan.terms.slots.val).filter q).mapM (m := Makes) (last R.2.1 o) p.2 = t at *
  have g2 := g1.trans f2
  obtain ⟨sd, e3, y3⟩ := spec_imp_exists (Local.sides_spec (c := t.2) (fun y hy => (g2.keep.firm.nodes y hy).2.2.2.1)
    (fun y hy => (g2.keep.firm.ties y hy).2) R.2.1)
  obtain ⟨e4, f3⟩ := blind_eq (T := v) W g2.keep.firm (by omega) hr (if B = [] then a1 ||| a2 else (a1 ||| a2) ||| 1#u32)
    (fun s => (∃ i ∈ linesOf c.plan l R, PartIn c.plan (line c.plan i) s) ∨ s = 0 ∧ B ≠ []) fun s => by
      have one : (1#u32).val.testBit s ↔ s = 0 := by rw [show (1#u32).val = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
      split <;> simp only [*, Local.or_bit, linesOf, List.mem_append, or_and_right, exists_or, ne_eq, not_true, and_false, or_false,
        not_false_eq_true, and_true]
  generalize blinds R.2.1 _ t.2 = rows at *
  have g3 := g2.trans f3
  obtain ⟨e5, f4⟩ := blind_eq (T := v) W g3.keep.firm (by omega) hr sd (GapPart c.plan R.2.1) fun s => (y3 s).trans (gapPart_iff h g2.keep ..)
  refine ⟨?_, (g3.trans f4).mono (by omega) hs⟩
  have e6 : (if x.plan.run = true then do let after1 ← word v - 1#usize; ok (true, true, after1) else ok (false, false, word after) :
      Result (Bool × Bool × Usize)) = ok (x.plan.run, x.plan.run, word (if c.plan.run = true then v - 1 else after)) := by
    rw [← run]
    cases x.plan.run
    · rfl
    · rw [if_pos rfl, sub_eq _ _ (by rw [word_val (by omega)]; simp; omega), word_val (by omega), bind_tc_ok]; rfl
  have e7 : (if decide (B = []) = true then ok (a1 ||| a2, word (if c.plan.run = true then v - 1 else after)) else do
        let weighed2 ← if x.plan.run = true then do let i4 ← word o - 1#usize; i4 - (vec (B.map word)).len else ok (word after)
        ok ((a1 ||| a2) ||| 1#u32, weighed2)) = ok (if B = [] then a1 ||| a2 else (a1 ||| a2) ||| 1#u32, word w) := by
    rw [← hw, run]
    by_cases z : B = []
    · simp only [z, decide_true, if_true]
    · have := r6 z
      simp only [z, decide_false, Bool.false_eq_true, if_false, words_len (show B.length < 2 ^ 32 by omega)]
      split
      · rw [sub_eq _ _ (by rw [word_val (by omega)]; simp; omega), bind_tc_ok, word_val (by omega),
          sub_eq _ _ (by rw [word_val (by omega), word_val (by simp; omega)]; simp; omega), word_val (by simp; omega), word_val (by omega),
          bind_tc_ok]
        rfl
      · rw [bind_tc_ok]
  simp only [draftOf, bind_tc_ok, p1, p2, unc, lift, e6, Local.empty_eq, words_nil (show B.length < 2 ^ 32 by omega)]
  refine Forms.bind_eq e7 (Forms.bind_eq e1 (Forms.bind_eq e2 ?_))
  simp only [unc, e3, e4, e5, bind_tc_ok, cloneWords]

theorem tests_keep (W : Words64) (hm : M.firm = true) (h : Firm c n) {l : List ℕ} (ha : Among c l) {after : ℕ} (hn : n < 2 ^ 31 ∧ after < 2 ^ 31)
    (h0 : c.slot = 0#usize) (L : List (Ring × Ring × ℕ)) (hL : L.length ≤ 4 ∧ ∀ R ∈ L, R ∈ rings c) :
    Stage c (L.mapM (m := Makes) (test c.plan l after (rings c)) c).2 (max n after + 68 + 2 ^ 19 * L.length) (commitRound c.plan l after (rings c)) :=
  mapM_keeps _ (fun k d => Stage c d (max n after + 68 + 2 ^ 19 * k) (commitRound c.plan l after (rings c))) L c
    ((Stage.refl h).mono (by omega) (by omega)) fun k hk d a => by
      have e : { d with slot := 0#usize } = d := by rw [← h0, ← a.keep.slot]
      have := (test_eq W hm h ha hn (hL.2 _ (List.getElem_mem hk)) d (e.symm ▸ a) (by omega) (by omega)).2
      rw [e] at this
      exact this.mono (by omega) (by omega)
theorem tallied_eq (W : Words64) (hm : M.firm = true) (h : Firm c n) (among : Slice Usize) (ha : Among c (nats among.val)) (after : Usize)
    (hn : n + 2 ^ 19 < 2 ^ 31 ∧ after.val < 2 ^ 31) : firm.Program.tallied c among after = ok (tallied (nats among.val) after.val c) := by
  obtain ⟨-, r2, r3, -⟩ := rounds_le hm h (by omega) ha after.val
  have e0 := drafts_eq W hm h among ha after hn
  obtain ⟨F, eF⟩ := Option.isSome_iff_exists.1 (firm_some h hm)
  have lF := (h.extra F eF).lengths.1
  unfold firm.Program.tallied tallied
  generalize nats among.val = l at *
  dsimp only
  generalize hq : (taking c.plan l (rings c) ≠ [] ∧ ∀ k ∈ tallies c.plan, k.commit.val + 1 < commitRound c.plan l after.val (rings c) ∨
    commitRound c.plan l after.val (rings c) + 1 < k.commit.val) = q
  have h0 : Firm (need { c with slot := 0#usize } q) n := (h.atSlot (by simp)).need q
  have sub : (taking c.plan l (rings c)).length ≤ 4 ∧ ∀ R ∈ taking c.plan l (rings c), R ∈ rings c :=
    ⟨List.length_filter_le .., fun R hR => (List.mem_filter.1 hR).1⟩
  have keeps := tests_keep W hm h0 (l := l) ha (after := after.val) (by omega) rfl
  have one := fun R hR x k => (test_eq (m := max n after.val + 68 + 2 ^ 21) W hm h0 (l := l) ha (after := after.val) (by omega) (R := R) hR x k
    (by omega) (by omega)).1
  simp only [show rings (need { c with slot := 0#usize } q) = rings c from rfl, Build.need_plan, Build.word_of_val] at keeps one
  generalize hv : commitRound c.plan l after.val (rings c) = v at *
  generalize taking c.plan l (rings c) = L at *
  have v0 : (word v).val = v := word_val (by omega)
  have lv : (vec (L.map (draftOf c.plan l after.val))).val = _ := vec_val (by simp; omega)
  have free : firm.Program.tallied_loop0 ⟨word (v - 1), word (v + 2)⟩ c.plan (decide (L ≠ [])) = ok (decide q) := by
    have v1 : (word (v - 1)).val = v - 1 := word_val (by omega)
    have v2 : (word (v + 2)).val = v + 2 := word_val (by omega)
    unfold firm.Program.tallied_loop0
    refine range_eq _ (fun k => decide (L ≠ [] ∧ ∀ t ∈ tallies c.plan, t.commit.val < v - 1 ∨ k ≤ t.commit.val)) _ _ _ _ (by omega)
      (decide_eq_decide.2 (and_iff_left fun t _ => by omega).symm) ?_ ?_
    · intro i it it' h1 h2 z
      simp only [firm.Program.tallied_loop0.body, z, bind_tc_ok, unc, Plans.commit_in_eq, core.option.Option.is_none]
      refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (Bool.eq_iff_iff.2 ?_)
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_map, ← Option.not_isSome_iff_eq_none, Option.isNone_iff_eq_none,
        Plans.commitIn_some, and_assoc, not_exists, not_and]
      exact and_congr_right' ⟨fun ⟨a, b⟩ t ht => by have := a t ht; have := b t ht; omega,
        fun a => ⟨fun t ht => by have := a t ht; omega, fun t ht => by have := a t ht; omega⟩⟩
    · intro it it' z
      simp only [firm.Program.tallied_loop0.body, z, bind_tc_ok, unc, v2, ← hq]
      exact congrArg (fun x => ok (ControlFlow.done x)) (decide_eq_decide.2 (and_congr_right' (forall₂_congr fun t _ => by omega)))
  obtain ⟨y, tests, ey⟩ : ∃ y, firm.Program.tallied_loop1 ⟨0#usize, (vec (L.map (draftOf c.plan l after.val))).len⟩ (need c q) after
      (vec (L.map (draftOf c.plan l after.val))) (word (openRound c.plan l after.val (rings c))) (word v) (alloc.vec.Vec.new Test) =
      ok (y, vec (L.mapM (m := Makes) (test c.plan l after.val (rings c)) (need { c with slot := 0#usize } q)).1) ∧
      { y with slot := 0#usize } = (L.mapM (m := Makes) (test c.plan l after.val (rings c)) (need { c with slot := 0#usize } q)).2 := by
    let f (k : ℕ) := (L.take k).mapM (m := Makes) (test c.plan l after.val (rings c)) (need { c with slot := 0#usize } q)
    have st (k) : Stage _ (f k).2 (max n after.val + 68 + 2 ^ 21) v := (keeps (L.take k) ⟨by simp; omega, fun R hR =>
      sub.2 R (List.mem_of_mem_take hR)⟩).mono (by simp; omega) (by omega)
    have zero (k) : { (if k = 0 then need c q else (f k).2) with slot := 0#usize } = (f k).2 := by
      split
      · subst k; rfl
      · rw [← show (f k).2.slot = 0#usize from (st k).keep.slot]
    refine ⟨if L.length = 0 then need c q else (f L.length).2, ?_, (zero _).trans (by simp only [f, List.take_length])⟩
    unfold firm.Program.tallied_loop1
    refine range_eq _ (fun k => (if k = 0 then need c q else (f k).2, vec (f k).1)) _ _ _ _ (by simp) (Prod.ext rfl (new_eq _)) ?_ ?_
    · intro i it it' _ hi z
      have hi : i.val < L.length := by simpa [lv] using hi
      have : Inhabited firm.Draft := ⟨draftOf c.plan l after.val L[i.val]⟩
      have ln : (f i.val).1.length = i.val := (mapM_length ..).trans (by simp; omega)
      simp only [firm.Program.tallied_loop1.body, z, bind_tc_ok, unc, Build.Code.at_map L _ (by omega) i hi]
      rw [one _ (sub.2 _ (List.getElem_mem hi)) _ ((zero _).symm ▸ st _), zero, bind_tc_ok, unc, Build.Code.push_map _ (by omega), bind_tc_ok,
        if_neg (Nat.succ_ne_zero _)]
      simp only [f, List.take_succ_eq_append_getElem hi, mapM_snoc]
    · intro it it' z
      simp only [firm.Program.tallied_loop1.body, z, bind_tc_ok, unc, alloc.vec.Vec.len_val, alloc.vec.Vec.length, lv, List.length_map, f,
        List.take_length]
  have e1 : y.plan.firm = some F := (congrArg (·.plan.firm) ey).trans ((keeps L sub).keep.rest.1.trans eF)
  have e2 : y.«name».1 = c.«name».1 := congrArg Prod.fst ((congrArg (·.«name») ey).trans (keeps L sub).keep.rest.2.2.1)
  rw [← ey]
  generalize vec (L.mapM (m := Makes) (test c.plan l after.val (rings c)) (need { c with slot := 0#usize } q)).1 = ts at *
  simp only [e0, bind_tc_ok, unc, Local.empty_eq, lv, sub_eq (word v) 1#usize (by simp [v0]; omega), add_eq (word v) 2#usize (by simp [v0]; omega), v0,
    show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl, List.map_eq_nil_iff, decide_eq_true_eq]
  refine Forms.bind_eq free ?_
  rw [need_eq, bind_tc_ok, decide_eq_true_eq]
  refine Forms.bind_eq tests ?_
  simp only [bind_tc_ok, unc, Full.Code.checksRule_eq, Local.extra_eq (c := { y with slot := c.slot }) e1, push_eq F.tallies _ (by omega),
    len_eq y.plan.regions, len_eq y.plan.nodes, len_eq c.plan.regions, len_eq c.plan.nodes, Build.need_plan, e2]
  generalize ht : (⟨c.«name».1, ts, word v, (word c.plan.regions.val.length, word y.plan.regions.val.length),
    (word c.plan.nodes.val.length, word y.plan.nodes.val.length), ruled 36⟩ : Tallied) = t
  have e3 : (onFirm (fun _ => { F with tallies := snoc F.tallies t }) { y with slot := c.slot }).plan.firm =
      some { F with tallies := snoc F.tallies t } := by simp only [onFirm, e1, Option.map_some]
  rw [Local.extra_eq e3, bind_tc_ok, unc, last_eq _ _ (by omega), bind_tc_ok, tallies, eF]
  dsimp only
  rw [Local.onFirm_same e3]
  exact congrArg (fun x => ok (_, x)) (Local.onFirm_congr (F := F) (by exact e1) rfl)
theorem tally_eq (W : Words64) (hm : M.firm = true) {c₀ : Program} (h₀ : Firm c₀ n) (u after : Usize) (hn : n + after.val + 2 ^ 19 < 2 ^ 31) :
    runs.Program.tally c₀ u after = ok (tally u after c₀) := by
  have h := h₀.settle
  have e0 := Full.Code.settle_eq h₀
  have hc : (settle c₀).growth.covered.val.length = (settle c₀).plan.lines.val.length := by
    have := h₀.lens.2.2.2.1; have := h₀.grown.1
    show (vec _).val.length = (vec _).val.length
    rw [vec_val (by simp; omega), vec_val (by simp; omega)]; simp; omega
  unfold runs.Program.tally tally
  generalize settle c₀ = c at *
  have l4 := h.lens.2.2.2.1
  have lt : ∀ i ∈ uncovered c u.val, i < c.plan.lines.val.length := fun i hi => (Full.Code.among_uncovered c).2 i (List.mem_filter.1 hi).1
  have ha : Among c (uncovered c u.val) := ⟨(Full.Code.among_uncovered c).1.filter _, lt⟩
  have key : runs.Program.tally_loop ⟨0#usize, c.plan.lines.len⟩ c.plan.terms c.plan.parties c.plan.nodes c.plan.steps c.plan.publics c.plan.lines
      c.plan.regions c.plan.ties c.plan.numbers c.plan.factors c.plan.factors_ready c.plan.own_wires c.plan.link c.plan.weighed c.plan.folds
      c.plan.run c.plan.checks c.plan.covered c.plan.rounds c.plan.firm c.plan.seals c.slot c.follows c.packs c.«name» c.growth c.wide c.hides
      c.refused u (vec []) = ok (c.«name», { c.growth with
        covered := vec (c.growth.covered.val.mapIdx fun i b => b || decide (i ∈ uncovered c u.val)) }, vec ((uncovered c u.val).map word)) := by
    unfold runs.Program.tally_loop
    refine range_eq _ (fun k => ({ c.growth with covered := vec (c.growth.covered.val.mapIdx fun i b => b || decide (i < k ∧ i ∈ uncovered c u.val)) },
      vec (((List.range k).filter (· ∈ uncovered c u.val)).map word))) _ _ _ _ (by simp) ?_ ?_ ?_
    · refine Prod.ext (congrArg (fun x => { c.growth with covered := x }) (vec_eq (List.ext_getElem (by simp) fun _ _ _ => by simp))) (by simp)
    · intro i it it' _ hi e
      have hi : i.val < c.plan.lines.val.length := by simpa using hi
      have e1 : (vec (c.growth.covered.val.mapIdx fun j b => b || decide (j < i.val ∧ j ∈ uncovered c u.val))).val = _ := vec_val (by simp; omega)
      have f : (((List.range i.val).filter (· ∈ uncovered c u.val)).map word).length ≤ i.val := by
        rw [List.length_map]; exact (List.length_filter_le ..).trans (by simp)
      have at' : (c.growth.covered.val.mapIdx fun j b => b || decide (j < i.val ∧ j ∈ uncovered c u.val))[i.val]! = c.growth.covered.val[i.val]! := by
        rw [getElem!_pos _ _ (by simp; omega), getElem!_pos c.growth.covered.val _ (by omega)]; simp
      have m : i.val ∈ uncovered c u.val ↔ (c.growth.covered.val[i.val]! = false ∧ c.plan.lines.val[i.val]!.«name» = c.«name».1) ∧
          standing c.plan i.val ≤ u.val := by
        simp only [uncovered, Full.uncovered, Full.everyLine, List.mem_filter, List.mem_range, hi, true_and, decide_eq_true_eq]; rfl
      have sv : ∀ p, (Array.to_slice (Array.make 1#usize [i] p : Array Usize 1#usize)).val = [i] := fun _ => rfl
      have sb := standing_most h (l := [i.val]) (by simpa using hi)
      have st (p) := Full.Code.Counting.stands_any (h.covered (l := c.growth.covered.val.mapIdx fun j b => b || decide (j < i.val ∧ j ∈ uncovered c u.val))
        (by simp)) (Array.to_slice (Array.make 1#usize [i] p : Array Usize 1#usize)) (by simpa [sv] using hi)
      have no (q : i.val ∉ uncovered c u.val) : ({ c.growth with covered := vec (c.growth.covered.val.mapIdx fun j b =>
          b || decide (j < i.val ∧ j ∈ uncovered c u.val)) }, vec (((List.range i.val).filter (· ∈ uncovered c u.val)).map word)) =
          (({ c.growth with covered := vec (c.growth.covered.val.mapIdx fun j b => b || decide (j < i.val + 1 ∧ j ∈ uncovered c u.val)) },
            vec (((List.range (i.val + 1)).filter (· ∈ uncovered c u.val)).map word)) : runs.Growth × _) := by
        refine Prod.ext (congrArg (fun x => { c.growth with covered := vec x }) (List.ext_getElem (by simp) fun j _ _ => ?_))
          (by simp [List.range_succ, q])
        simp only [List.getElem_mapIdx]; congr 2
        exact propext (and_congr_left fun z => ⟨by omega, fun y => by have : j ≠ i.val := fun e => q (e ▸ z); omega⟩)
      simp only [runs.Program.tally_loop.body, e, bind_tc_ok, unc, idx _ i (by rw [e1]; simp; omega), idx _ i hi, e1, at',
        idxMut _ i (by rw [e1]; simp; omega), lift]
      split
      · rw [no fun q => by simp_all]
      split
      swap
      · rw [no fun q => by simp_all]
      refine Forms.bind_eq (st _) ?_
      have s1 : ∀ p, most ((nats (Array.to_slice (Array.make 1#usize [i] p : Array Usize 1#usize)).val).map fun j =>
          Full.Code.Counting.standingAll c.plan (line c.plan j)) = standing c.plan i.val := fun _ => Nat.max_zero _
      simp only [s1, UScalar.le_equiv, word_val (show standing c.plan i.val < 2 ^ 32 by simp [most] at sb; omega)]
      split
      swap
      · rw [no fun q => by simp_all]
      have q : i.val ∈ uncovered c u.val := m.2 ⟨⟨by simp_all, ‹_›⟩, ‹_›⟩
      rw [push_eq _ _ (by rw [vec_val (by omega)]; omega), bind_tc_ok, snoc_vec' _ _ (by omega)]
      refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (Prod.ext (congrArg (fun x => { c.growth with covered := vec x })
        (List.ext_getElem (by simp) fun j _ _ => ?_)) (by simp [List.range_succ, q]))
      rw [List.getElem_set]
      split
      · subst_vars; simp [q]
      · simp only [List.getElem_mapIdx]; congr 2; exact propext (and_congr (by omega) Iff.rfl)
    · intro it it' e
      simp only [runs.Program.tally_loop.body, e, bind_tc_ok, unc, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
      have a1 : (fun i b => b || decide (i < c.plan.lines.val.length ∧ i ∈ uncovered c u.val)) = fun i b => b || decide (i ∈ uncovered c u.val) :=
        funext₂ fun i b => congrArg _ (decide_eq_decide.2 (and_iff_right_of_imp (lt i)))
      have a2 : (List.range c.plan.lines.val.length).filter (· ∈ uncovered c u.val) = uncovered c u.val := by
        rw [uncovered, Full.uncovered, List.filter_filter, Full.everyLine]
        exact List.filter_congr fun i hi => by simp [List.mem_range.1 hi]
      rw [a1, a2]
  have len := among_le ha
  have dv : nats (vec ((uncovered c u.val).map word)).deref.val = uncovered c u.val := by
    rw [deref_val, vec_val (by simp; omega), nats_words fun i hi => by have := lt i hi; omega]
  have h2 := h.covered (l := c.growth.covered.val.mapIdx fun i b => b || decide (i ∈ uncovered c u.val)) (by simp)
  have fin := tallied_eq W hm (h2.need (c.plan.run ∧ (IsAudit c.plan → tallies c.plan = [])))
    (vec ((uncovered c u.val).map word)).deref (by rw [dv]; exact ha) after (by omega)
  rw [dv] at fin
  simp only [e0, bind_tc_ok, new_eq, key, unc, Plans.is_audit_eq, Plans.tallies_eq, need_eq, Full.Code.sliceEmpty_eq, decide_eq_true_eq]
  split_ifs <;> exact (congrArg (firm.Program.tallied · _ _) (need_congr _ (by simp [*]))).trans fin

end Refine.SeedEngineFirm.Builder.Code
