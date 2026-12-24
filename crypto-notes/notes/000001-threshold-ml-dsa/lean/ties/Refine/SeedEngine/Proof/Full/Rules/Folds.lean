import Refine.SeedEngine.Proof.Full.Rules.Levels
import Refine.SeedEngine.Proof.Full.Rules.Counts
/-! # One ring of a check in a run -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes most bare told vec_val snoc_val word_val need_refused vec_nil le_most)
open Code
variable {c d : Program} {m n : ℕ} {X : Type} {C : Check.Checks X} {R : Ring × Ring × ℕ} {P Q : Plan} {f : Folds}

/-! ## Rounds -/
/-- The round whose coins weigh the rows of a ring. -/
def weighedAt (P : Plan) (among : List ℕ) (after : ℕ) (R : Ring × Ring × ℕ) : ℕ :=
  if counts P among after R = [] then verdictRound P among after - 1 else openRound P among after - 1 - (counts P among after R).length
theorem open_lt (P : Plan) (among : List ℕ) (after : ℕ) : openRound P among after < verdictRound P among after :=
  Nat.lt_succ_of_le (le_max_left ..)
theorem in_time {among : List ℕ} (after : ℕ) (hR : R ∈ rings) (hl : linesOf P among R ≠ []) :
    stands P among after R ≤ weighedAt P among after R ∧
    weighedAt P among after R + (counts P among after R).length < verdictRound P among after ∧
    (counts P among after R ≠ [] → weighedAt P among after R + (counts P among after R).length + 1 = openRound P among after) := by
  have o := open_lt P among after
  unfold weighedAt
  split <;> rename_i e
  · have : stands P among after R ≤ most ((rings.filter (linesOf P among · ≠ [])).map (stands P among after)) :=
      le_most (List.mem_map_of_mem (List.mem_filter.2 ⟨hR, by simpa using hl⟩))
    unfold verdictRound at *
    simp only [e, List.length_nil]
    exact ⟨by omega, by omega, fun x => absurd rfl x⟩
  · have few : fewest P among R ≠ [] := by
      unfold fewest counts at *
      split
      · rename_i s
        have a : 0 < singles P among R := by
          by_contra y
          exact s.2 (by unfold eights; exact if_neg fun z => by have := s.1; omega)
        exact List.length_pos_iff.1 (least_length .. ▸ depth_pos a 0)
      · rwa [if_neg ‹_›] at e
    have a : stands P among after R + (fewest P among R).length + 1 ≤ openRound P among after :=
      le_most (List.mem_map.2 ⟨R, hR, if_neg few⟩)
    have b : (counts P among after R).length ≤ openRound P among after - 1 - stands P among after R := by
      unfold fewest counts at *
      split <;> rename_i s
      · rw [if_pos s, least_length] at a
        rw [least_length]
        exact depth_le_levels (by omega)
      · rw [if_neg s] at a; omega
    omega
theorem le_stands {among : List ℕ} (after : ℕ) {i : ℕ} (hi : i ∈ linesOf P among R) :
    (∀ w ∈ lineWires (line P i), (node P w).ready.val ≤ stands P among after R) ∧
    ∀ u ∈ (line P i).public, (shown P u.val).ready.val ≤ stands P among after R := by
  have key {x} (hx : x ∈ (lineWires (line P i)).map (fun w => (node P w).ready.val) ++ (line P i).public.toList.map fun u => (shown P u.val).ready.val) :
      x ≤ stands P among after R := le_max_of_le_right ((le_most hx).trans (le_most (List.mem_map.2 ⟨i, hi, rfl⟩)))
  exact ⟨fun w hw => key (List.mem_append_left _ (List.mem_map_of_mem hw)),
    fun u hu => key (List.mem_append_right _ (List.mem_map.2 ⟨u, by simpa using hu, rfl⟩))⟩

/-! ## Rows -/
/-- The rules of FoldsOk on lines. -/
structure RowsOk (C : Check.Checks X) (P : Plan) (f : Folds) : Prop where
  small : (nats f.small.val).Sublist (Check.linesIn P C.small)
  whole : (nats f.whole.val).Sublist (Check.linesIn P C.whole)
  lines : ∀ i ∈ Check.order f, Check.LineOk C P i
  size : ((Check.order f).map fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) + Check.starLanes P i +
    Check.joined P i).sum < cap
  counts : Check.Counts C P f
/-- The lines of Q begin with those of P, up to names and marks. -/
def Lined (P Q : Plan) : Prop := P.lines.val.length ≤ Q.lines.val.length ∧ ∀ i < P.lines.val.length, Alike (line P i) (line Q i)
theorem linesIn_mono (hl : Lined P Q) {l : List ℕ} {r : Ring} (h : l.Sublist (Check.linesIn P r)) : l.Sublist (Check.linesIn Q r) := by
  have e : l.filter (fun i => (line Q i).ring = r) = l := List.filter_eq_self.2 fun i hi => by
    have := List.mem_filter.1 (h.subset hi)
    obtain ⟨_, _, y⟩ := hl.2 i (List.mem_range.1 this.1)
    rw [y]; exact this.2
  rw [← e]
  exact ((h.trans List.filter_sublist).trans (List.range_sublist.2 hl.1)).filter _
theorem RowsOk.lt (h : RowsOk C P f) {i : ℕ} (hi : i ∈ Check.order f) : i < P.lines.val.length :=
  (List.mem_append.1 hi).elim (fun y => List.mem_range.1 (List.mem_filter.1 (h.small.subset y)).1)
    fun y => List.mem_range.1 (List.mem_filter.1 (h.whole.subset y)).1
theorem RowsOk.mono (W : Wider P Q) (hl : Lined P Q) (h : RowsOk C P f) : RowsOk C Q f := by
  have star (i) (hi : i ∈ Check.order f) : Check.starLanes Q i = Check.starLanes P i := by
    obtain ⟨_, _, y⟩ := hl.2 i (h.lt hi)
    have r := (h.lines i hi).2.2
    unfold Check.starLanes
    rw [y]
    cases e : (line P i).form.star with
    | none => rfl
    | some a =>
      unfold Check.RowOk at r
      split at r
      · exact congrArg (·.val) (W.fields (reads_lt (w := a.2.val) r.2.2.1 (List.mem_append_right _ (by simp [starWires, e])))).2.1
      · rw [r.2.2.2.1] at e; cases e
  have same (i) (hi : i ∈ Check.order f) : Check.takes C Q i = Check.takes C P i ∧ Check.joined Q i = Check.joined P i ∧
      (line Q i).form = (line P i).form ∧ (line Q i).count = (line P i).count := by
    obtain ⟨_, _, y⟩ := hl.2 i (h.lt hi)
    unfold Check.takes Check.joined
    rw [y]; exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨linesIn_mono hl h.small, linesIn_mono hl h.whole, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨_, _, y⟩ := hl.2 i (h.lt hi)
    obtain ⟨x1, x2, x3⟩ := h.lines i hi
    unfold Check.LineOk
    rw [y]
    refine ⟨fun e he => let z := x1 e he; ⟨z.1, W.dotFits z.2.1, W.sideOk z.2.2.1, z.2.2.2⟩,
      fun a ha => let z := x2 a ha; ⟨z.1, z.2.1, W.isWire z.2.2⟩, ?_⟩
    unfold Check.RowOk at *
    dsimp only
    split at x3
    · exact ⟨W.terms ▸ x3.1, x3.2.1, W.formOk x3.2.2.1, fun a ha => W.isWire (x3.2.2.2.1 a ha), fun u hu => W.isShown (x3.2.2.2.2 u hu)⟩
    · obtain ⟨y1, y2, y3, y4, y5, y6, a, ha, y7⟩ := x3
      exact ⟨y1, y2, y3, y4, y5, y6, a, ha, W.terms ▸ W.isWire y7⟩
  · rw [List.map_congr_left fun i hi => by rw [star i hi, (same i hi).2.1, (same i hi).2.2.1, (same i hi).2.2.2]]
    exact h.size
  · have p : Check.smallProducts C Q f = Check.smallProducts C P f := congrArg List.sum (List.map_congr_left fun i hi => by
      rw [(same i (List.mem_append_left _ hi)).1, (same i (List.mem_append_left _ hi)).2.2.1])
    have g : Check.groups C Q f = Check.groups C P f := by rw [Check.groups, p, Check.groups]
    have s : Check.singles C Q f = Check.singles C P f := by
      unfold Check.singles
      rw [p, List.map_congr_left fun i hi => star i (List.mem_append_left _ hi),
        List.map_congr_left fun i hi => (same i (List.mem_append_left _ hi)).2.1,
        List.map_congr_left fun i hi => by rw [(same i (List.mem_append_right _ hi)).1, (same i (List.mem_append_right _ hi)).2.2.1]]
    have := h.counts
    unfold Check.Counts at *
    rwa [g, s, W.parties, W.run]
theorem foldsOk_mono [CommRing X] (W : Wider P Q) (hl : Lined P Q) (hr : P.run = true) (h : Check.FoldsOk C P f) : Check.FoldsOk C Q f := by
  have r := RowsOk.mono W hl ⟨h.small, h.whole, h.lines, h.size, h.counts⟩
  have hd {p kind count U} (x : Check.Handed C P p kind count U) : Check.Handed C Q p kind count U :=
    ⟨x.1.trans_le W.steps.length_le, W.step x.1 ▸ x.2⟩
  have no : ¬ Q.run = false := by simp [W.run, hr]
  refine ⟨r.small, r.whole, fun x => absurd x no, r.lines, r.size, r.counts, ⟨h.levels.1, fun x => absurd x no, fun l hl => ?_⟩, ?_,
    W.terms ▸ h.further⟩
  · have := h.levels.2.2 l hl
    rw [W.run, W.parties, W.step this.1.1]
    exact ⟨hd this.1, this.2⟩
  · have := h.last
    split at this
    · exact this
    · rw [W.run, W.parties, W.step this.2.2.1.1]
      exact ⟨this.1, W.isWire this.2.1, hd this.2.2.1, this.2.2.2⟩

/-! ## What stands on one ring -/
def OkIn (P : Plan) (f : Folds) : Prop := match f.ring with
  | .K => Check.FoldsOk Check.checkK P f
  | .P26 => Check.FoldsOk Check.checkP P f
  | _ => Check.FoldsOk Check.checkF P f
/-- The ring f of a check with its Verdict in round v, whose wires start at number a and whose regions at number b. -/
structure Made (P : Plan) (v a b : ℕ) (f : Folds) : Prop where
  ok : OkIn P f
  weighed : f.weighed.val + f.blocks.val.length < v
  rows : Check.order f ≠ [] ∧ ∀ i ∈ Check.order f, i < P.lines.val.length ∧ ((line P i).wire.isSome ∨ (line P i).public.isSome) ∧
    (∀ w ∈ lineWires (line P i), w < P.nodes.val.length ∧ (node P w).ready.val ≤ f.weighed.val) ∧
    ∀ u ∈ (line P i).public, u.val < P.publics.val.length ∧ (shown P u.val).ready.val ≤ f.weighed.val
  last : ∀ x ∈ f.last, Reads P x.1.val 0 .Mask ∧ a ≤ x.1.val ∧ (∀ s ∈ P.steps.val, x.1 ∉ spent s) ∧ x.2.val < P.steps.val.length ∧
    (step P x.2.val).round.val < v
  blinds : ∀ w ∈ f.blinds :: f.further.val, Reads P w.val b .Blind
theorem Made.mono {v a b : ℕ} (W : Wider P Q) (hl : Lined P Q) (hr : P.run = true)
    (hs : ∀ s ∈ Q.steps.val, s ∈ P.steps.val ∨ ∀ x ∈ spent s, P.nodes.val.length ≤ x.val) (h : Made P v a b f) : Made Q v a b f := by
  refine ⟨?_, h.weighed, ⟨h.rows.1, fun i hi => ?_⟩, fun x hx => ?_, fun w hw => (h.blinds w hw).mono W le_rfl⟩
  · have := h.ok
    unfold OkIn at *
    split at this <;> exact foldsOk_mono W hl hr this
  · obtain ⟨y1, y2, y3, y4⟩ := h.rows.2 i hi
    obtain ⟨_, _, y⟩ := hl.2 i y1
    rw [y]
    exact ⟨y1.trans_le hl.1, y2, fun w hw => ⟨(y3 w hw).1.trans_le W.nodes, W.ready (y3 w hw).1 ▸ (y3 w hw).2⟩,
      fun u hu => ⟨(y4 u hu).1.trans_le W.publics.length_le, W.shown (y4 u hu).1 ▸ (y4 u hu).2⟩⟩
  · obtain ⟨y1, y2, y3, y4, y5⟩ := h.last x hx
    refine ⟨y1.mono W le_rfl, y2, fun s hs' z => (hs s hs').elim (fun o => y3 s o z) fun o => ?_, y4.trans_le W.steps.length_le, W.step y4 ▸ y5⟩
    have := o _ z; have := y1.1; omega

/-- The places and wires of one ring, on a program d that has grown from c. -/
theorem folds_stage (h : Firm c n) {among : List ℕ}
    (ha : among.Sublist (everyLine c.plan) ∧ c.growth.covered.val.length = c.plan.lines.val.length) (after : ℕ)
    (hR : R ∈ rings) (hl : linesOf c.plan among R ≠ []) (s : Stage c d m (openRound c.plan among after)) (hm : max n after + 68 ≤ m)
    (hs : m + 60000 < 2 ^ 32 - 2 ^ 22) : let x := folds c.plan among after R d
    Stage d x.2 (m + 60000) (openRound c.plan among after) ∧ x.1.ring = R.2.1 ∧ (x.2.refused = false → Rest c ∧ Placed c ∧ c.plan.run = true →
      Made x.2.plan (verdictRound c.plan among after) c.plan.nodes.val.length c.plan.regions.val.length x.1) := by
  have ha' : among.Nodup ∧ ∀ i ∈ among, i < c.plan.lines.val.length :=
    ⟨List.nodup_range.sublist ha.1, fun i hi => List.mem_range.1 (ha.1.subset hi)⟩
  obtain ⟨r1, r2⟩ := h.rounds_small ha' after
  obtain ⟨l1, l2⟩ : (counts c.plan among after R).length ≤ 66 ∧ ∀ b ∈ counts c.plan among after R, 2 ≤ b ∧ b ≤ 8 := h.either_small ha' hR _
  obtain ⟨t1, t2, t3⟩ := in_time (P := c.plan) after hR hl
  obtain ⟨-, -, -, -, hr, hw⟩ := rings_ok hR
  obtain ⟨k1, k2⟩ := h.slots_le
  have k3 := h.terms.2.2.2.2.1
  have o := open_lt c.plan among after
  have sz := sizes_le h ha' hR
  have sm := h.small
  have ll := h.lines_le
  have rows {X : Type} {C : Check.Checks X} (x : Names C R) (r : Rest c ∧ Placed c ∧ c.plan.run = true) {f : Folds} (h1 : nats f.small.val = linesIn c.plan among R.1)
      (h2 : nats f.whole.val = linesIn c.plan among R.2.1) (h3 : nats f.blocks.val = counts c.plan among after R)
      (h4 : f.split = decide (Splits c.plan among R)) : RowsOk C c.plan f := by
    have mem (i) (hi : i ∈ Check.order f) : i ∈ among ∧ ((line c.plan i).ring = R.1 ∨ (line c.plan i).ring = R.2.1) := by
      unfold Check.order at hi
      rw [h1, h2] at hi
      rcases List.mem_append.1 hi with y | y <;> have := List.mem_filter.1 y
      exacts [⟨this.1, .inl (of_decide_eq_true this.2)⟩, ⟨this.1, .inr (of_decide_eq_true this.2)⟩]
    have ls (i) (hi : i ∈ Check.order f) := lineOk_of h x (ha'.2 i (mem i hi).1) (r.1.lines _ (mem_get (ha'.2 i (mem i hi).1))) (mem i hi).2
    exact ⟨by rw [h1, x.2.1]; exact ha.1.filter _, by rw [h2, x.2.2.1]; exact ha.1.filter _, ls,
      size_lt h (order_nodup hR ha'.1 h1 h2) fun i hi => ha'.2 i (mem i hi).1,
      counts_run x h1 h2 ls (fun i hi => h.starless (mem_get (ha'.2 i hi))) (by omega) h3 h4 r.2.2⟩
  unfold folds
  dsimp only
  rw [show (if counts c.plan among after R = [] then verdictRound c.plan among after - 1
    else openRound c.plan among after - 1 - (counts c.plan among after R).length) = weighedAt c.plan among after R from rfl]
  generalize counts c.plan among after R = l at *
  generalize weighedAt c.plan among after R = w at *
  obtain ⟨a1, q1⟩ := levels_stage (top := openRound c.plan among after) (q := 400) (.inl hw)
    (by have := room_le26 (whole_kind hw).1 (k := 14); omega) c.plan.parties.preparers w l.zipIdx d m s.firm s.core
    (by rw [List.length_zipIdx]; omega) fun b hb => by
      have := List.mem_zipIdx hb
      have := t3 (by rintro rfl; simp at hb)
      exact ⟨(l2 _ (List.fst_mem_of_mem_zipIdx hb)).2, by omega, by omega⟩
  rw [List.length_zipIdx] at a1
  change Stage d (levels _ _ l w d).2 _ _ at a1
  change List.Forall₂ (fun b p => IsLevel (levels _ _ l w d).2.plan _ _ _ _ _ _) _ (levels _ _ l w d).1 at q1
  generalize levels R.2.1 c.plan.parties.preparers l w d = x at *
  obtain ⟨a2, q2, q2'⟩ := last_stage (top := openRound c.plan among after) a1.firm a1.core (by omega) hw c.plan.parties.preparers l
    (round := openRound c.plan among after) (by omega) le_rfl
  generalize lastMask R.2.1 c.plan.parties.preparers l _ x.2 = y at *
  have t : (word ((if l = [] then 1 else 2) * c.plan.terms.n.val)).val ≤ 62 := (word_le _).trans (by split <;> omega)
  generalize word ((if l = [] then 1 else 2) * c.plan.terms.n.val) = count at *
  have W2 := (s.trans (a1.trans a2)).marks.wider
  obtain ⟨a3, q3, q4, q5⟩ := apart_stage (top := openRound c.plan among after) a2.firm a2.core (by omega) hr (slot := 0#usize) (copy := none) t
    (by rw [W2.terms]; exact k3) nofun
  generalize apart .Blind R.2.1 count 0#usize none y.2 = z at *
  have wr : (word y.2.plan.regions.val.length).val = _ := word_val (by have := a2.firm.room; omega)
  obtain ⟨a4, q6⟩ := copies_stage (top := openRound c.plan among after) hr (first := word y.2.plan.regions.val.length) t z.1 (Uses c.plan among R)
    y.2.plan.regions.val.length (List.range' 1 (c.plan.terms.slots.val - 1)) z.2 _ a3.firm a3.core (by rw [List.length_range']; omega)
    (fun j hj => by rw [a3.marks.wider.terms, W2.terms]; have := List.mem_range'_1.1 hj; omega) (wr.trans_lt q4) (by rw [wr]; exact q5) q4.le q3
  have bl := mapM_length (fun s => if Uses c.plan among R s then apart .Blind R.2.1 count (word s) (some (word y.2.plan.regions.val.length))
    else pure z.1) (List.range' 1 (c.plan.terms.slots.val - 1)) z.2
  rw [List.length_range'] at a4 bl
  generalize (List.range' 1 (c.plan.terms.slots.val - 1)).mapM (m := Makes) _ z.2 = b at *
  refine ⟨(((a1.trans a2).trans a3).trans a4).mono (by omega) hs, rfl, fun ok r => ?_⟩
  have all := (s.trans (((a1.trans a2).trans a3).trans a4)).marks
  have W := all.wider
  have run := W.run.trans r.2.2
  have m3 := (a3.trans a4).marks
  have wd (q : Ring) : nats (vec ((linesIn c.plan among q).map word)).val = linesIn c.plan among q :=
    nats_words (fun i hi => by have := ha'.2 i (List.mem_filter.1 hi).1; omega) (by
      have := List.length_filter_le (fun i => decide ((line c.plan i).ring = q)) among
      have := ha.1.length_le
      simp only [everyLine, List.length_range] at this
      unfold linesIn; omega)
  have lv : (vec (l.map word)).val = l.map word := vec_val (by simp; omega)
  have ln : nats (vec (l.map word)).val = l := nats_words (fun x hx => by have := l2 x hx; omega) (by omega)
  have pl : x.1.length = l.length := by simpa using q1.length_eq.symm
  have pv : (vec x.1).val = x.1 := vec_val (by omega)
  have bv : (vec b.1).val = b.1 := vec_val (by omega)
  have ww : (word w).val = w := word_val (by omega)
  have last := q2' (m3.refused ok)
  have fo {X : Type} [CommRing X] {C : Check.Checks X} (nm : Names C R) : Check.FoldsOk C b.2.plan ⟨R.2.1, vec ((linesIn c.plan among R.1).map word),
      vec ((linesIn c.plan among R.2.1).map word), word w, vec (l.map word), vec x.1, decide (Splits c.plan among R), y.1,
      word (if l = [] then 1 else 2), z.1, vec b.1, vec [], false⟩ := by
    have ro := (rows nm r (f := ⟨R.2.1, vec ((linesIn c.plan among R.1).map word), vec ((linesIn c.plan among R.2.1).map word), word w,
      vec (l.map word), vec x.1, decide (Splits c.plan among R), y.1, word (if l = [] then 1 else 2), z.1, vec b.1, vec [], false⟩) (wd _) (wd _) ln rfl).mono
      W all.lines
    have no : ¬ b.2.plan.run = false := by simp [run]
    refine ⟨ro.small, ro.whole, fun x => absurd x no, ro.lines, ro.size, ro.counts, ⟨by simp [lv, pv, pl], fun x => absurd x no, fun k hk => ?_⟩,
      ?_, by rw [bv, bl, W.terms]; omega⟩
    · have hk : k < l.length := by simpa [lv] using hk
      have := q1.get (i := k) (by simpa using hk) (by omega)
      simp only [List.get_eq_getElem, List.getElem_zipIdx, Nat.zero_add] at this
      obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := this.mono ((a2.trans a3).trans a4).marks.wider
      simp only [Check.blocks, ln, pv, ww, run, if_true, W.parties]
      rw [getElem!_pos l k hk, getElem!_pos (nats x.1) k (by simp [nats]; omega), show (nats x.1)[k]'(by simp [nats]; omega) = x.1[k].val by simp [nats]]
      exact ⟨⟨y1, y2, y3.trans nm.2.2.1.symm, y4, y5, y6⟩, y7⟩
    · dsimp only
      cases e : y.1 with
      | none => simpa [lv, e] using q2
      | some a =>
        have ne : l ≠ [] := q2.1 (by simp [e])
        obtain ⟨y1, -, -, -, y2⟩ := last a e
        obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := y2.mono m3.wider
        simp only [lv, ww, run, if_true, W.parties, List.length_map]
        exact ⟨by simpa using ne, nm.2.2.1 ▸ m3.wider.isWire y1, ⟨z1, z2, z3.trans nm.2.2.1.symm, z4, z5, z6⟩, by have := t3 ne; omega⟩
  refine ⟨?_, by simp only [ww, lv, List.length_map]; exact t2, ⟨by simp only [Check.order, wd]; exact hl, fun i hi => ?_⟩, fun a ha => ?_,
    fun v hv => ?_⟩
  · have := hR
    simp only [rings, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl
    exacts [fo namesK, fo namesF, fo namesP]
  · simp only [Check.order, wd] at hi
    have lt := ha'.2 i ((List.mem_append.1 hi).elim (fun e => (List.mem_filter.1 e).1) fun e => (List.mem_filter.1 e).1)
    obtain ⟨-, -, -, f1, f2, -⟩ := h.lines _ (mem_get lt)
    obtain ⟨s1, s2⟩ := le_stands after hi
    obtain ⟨_, _, e⟩ := all.lines.2 i lt
    rw [e, ww]
    exact ⟨lt.trans_le all.lines.1, r.2.1 i (ha.2 ▸ lt), fun v hv => ⟨(f1 v hv).trans_le W.nodes, W.ready (f1 v hv) ▸ (s1 v hv).trans t1⟩,
      fun u hu => ⟨(f2 u hu).trans_le W.publics.length_le, W.shown (f2 u hu) ▸ (s2 u hu).trans t1⟩⟩
  · obtain ⟨-, y2, y3, y4, y5⟩ := last a ha
    obtain ⟨z1, -, -, -, -, -, z7⟩ := y5.mono m3.wider
    refine ⟨y3.mono m3.wider le_rfl, (s.trans a1).marks.wider.nodes.trans y2, fun t ht u => (m3.fresh t ht).elim (fun o => y4 t o u) fun o => ?_,
      z1, z7 ▸ o⟩
    have := o _ u; have := y3.1; omega
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact q3.mono a4.marks.wider W2.regions
    · exact (q6 v (bv ▸ hv)).mono (.refl _) W2.regions

end Refine.SeedEngine.Batch.Full
