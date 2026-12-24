import Refine.SeedEngine.Proof.Full.Closed.Levels
import Refine.SeedEngine.Proof.Full.Rules.Counts
import Refine.SeedEngine.Statement.Run
/-! # The check in three rings -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Closed
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card Makes addNode addShown addStep addLine told bare knows one upto word_val vec_val snoc_val vec_nil
  need_refused le_most most_le afterOf ownersOf opening roundsOf)
variable {c d : Program} {n : ℕ}

/-- The rules on the check in one ring. -/
structure Folded (c : Program) (f : Folds) : Prop where
  ok : match f.ring with
    | .K => Check.FoldsOk Check.checkK c.plan f
    | .P26 => Check.FoldsOk Check.checkP c.plan f
    | _ => Check.FoldsOk Check.checkF c.plan f
  blinds : BlindsOk c.plan f
  flow : (∀ a ∈ f.last, Stays c a.1.val 0) ∧ ∀ w ∈ f.blinds :: f.further.val, From c.plan w.val .Blind
  fresh : ∀ a ∈ f.last, ∀ L ∈ c.plan.lines.val, a.1.val ∉ lineWires L

theorem line_same {P Q : Plan} (hl : Q.lines = P.lines) : line Q = line P := funext fun i => by rw [line, hl, line]
section
variable {X : Type} {C : Check.Checks X} {P Q : Plan} (W : Wider P Q) (hl : Q.lines = P.lines)
include W hl
theorem lineOk_mono {i : ℕ} (h : Check.LineOk C P i) : Check.LineOk C Q i := by
  unfold Check.LineOk Check.RowOk at h ⊢
  rw [line_same hl, W.terms]
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨fun y hy => let z := h1 y hy; ⟨z.1, W.dotFits z.2.1, W.sideOk z.2.2.1, z.2.2.2⟩,
    fun y hy => let z := h2 y hy; ⟨z.1, z.2.1, W.isWire z.2.2⟩, ?_⟩
  split
  · rename_i s hs
    rw [hs] at h
    exact ⟨h.1, h.2.1, W.formOk h.2.2.1, fun a ha => W.isWire (h.2.2.2.1 a ha), fun u hu => W.isShown (h.2.2.2.2 u hu)⟩
  · rename_i hs
    rw [hs] at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a, ha, a7⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a, ha, W.isWire a7⟩
omit hl in
theorem handed_mono {p kind count U} (h : Check.Handed C P p kind count U) : Check.Handed C Q p kind count U :=
  ⟨h.1.trans_le W.steps.length_le, by rw [W.step h.1]; exact h.2⟩
theorem foldsOk_mono [CommRing X] (ew : Q.weighed = P.weighed) (hs : ∀ L ∈ P.lines.val, L.form.star = none) {f} (h : Check.FoldsOk C P f) :
    Check.FoldsOk C Q f := by
  have el := line_same hl
  have et : Check.takes C Q = Check.takes C P := funext fun i => by rw [Check.takes, el, Check.takes]
  have ei : Check.linesIn Q = Check.linesIn P := funext fun r => by rw [Check.linesIn, el, hl, Check.linesIn]
  have ej : Check.joined Q = Check.joined P := funext fun i => by rw [Check.joined, el, Check.joined]
  have es : Check.starLanes Q = Check.starLanes P := funext fun i => by
    have : (line P i).form.star = none := by
      by_cases o : i < P.lines.val.length
      · exact hs _ (mem_get o)
      · rw [line, getElem!_neg P.lines.val i o]; rfl
    rw [Check.starLanes, el, Check.starLanes, this]; rfl
  refine ⟨ei ▸ h.small, ei ▸ h.whole, by rw [ei, W.run]; exact h.all, fun i hi => lineOk_mono W hl (h.lines i hi),
    by rw [el, es, ej]; exact h.size, ?_, ⟨h.levels.1, by rw [ew, W.run]; exact h.levels.2.1, fun l hl => ?_⟩, ?_, by rw [W.terms]; exact h.further⟩
  · have := h.counts
    unfold Check.Counts Check.groups Check.singles Check.smallProducts at this ⊢
    rwa [el, et, es, ej, W.parties, W.run]
  · obtain ⟨a, b⟩ := h.levels.2.2 l hl
    rw [W.parties, W.run, W.step a.1]
    exact ⟨handed_mono W a, b⟩
  · have := h.last
    split
    · rename_i hs; rwa [hs] at this
    · rename_i a hs
      rw [hs] at this
      obtain ⟨a1, a2, a3, a4⟩ := this
      rw [W.parties, W.run, W.step a3.1]
      exact ⟨a1, W.isWire a2, handed_mono W a3, a4⟩
end
theorem gapIn_same (e : Grown c d) (h : Firm c n) (r : Ring) : (∃ t, GapIn d.plan r t) ↔ ∃ t, GapIn c.plan r t :=
  exists_congr fun t => by
    unfold GapIn
    rw [e.same.1]
    exact and_congr_right fun ht => by rw [(e.holds.tie h ht).2.2.2]
theorem tests_gap (P : Plan) (r : Ring) : (∃ t, Tests P r t) ↔ ∃ t, GapIn P r t :=
  exists_congr fun t => and_congr_right fun _ => by
    unfold gapRing modOf ShortTie
    split <;> simp [eq_comm]
theorem Folded.mono (h : Firm c n) (g : Core c) (e : Grown c d) (hl : d.plan.lines = c.plan.lines) (ew : d.plan.weighed = c.plan.weighed) {f}
    (x : Folded c f) : Folded d f := by
  have st : ∀ L ∈ c.plan.lines.val, L.form.star = none := fun L y => h.starless y
  refine ⟨?_, ?_, ⟨fun a ha => (x.flow.1 a ha).mono g e, fun w hw => From.mono g e (x.blinds.2.2 w hw).1 (x.flow.2 w hw)⟩, hl ▸ x.fresh⟩
  · have := x.ok
    split <;> rename_i hr
    · rw [hr] at this; exact foldsOk_mono e.wider hl ew st this
    · rw [hr] at this; exact foldsOk_mono e.wider hl ew st this
    · split at this
      · contradiction
      · contradiction
      · exact foldsOk_mono e.wider hl ew st this
  · unfold BlindsOk
    rw [gapIn_same e h, e.wider.allTargets]
    exact ⟨x.blinds.1, x.blinds.2.1, fun w hw => e.wider.isWire (x.blinds.2.2 w hw)⟩
theorem eights_congr {P Q : Plan} (h1 : Q.lines = P.lines) (h2 : Q.parties = P.parties) (R) :
    eights Q (everyLine Q) R = eights P (everyLine P) R := by
  cases P
  cases Q
  dsimp only at h1 h2
  subst h1 h2
  rfl
theorem every_fits (P : Plan) : (everyLine P).Nodup ∧ ∀ i ∈ everyLine P, i < P.lines.val.length := ⟨List.nodup_range, fun _ => List.mem_range.1⟩
theorem mem_linesIn {P : Plan} {r : Ring} {i : ℕ} : i ∈ linesIn P (everyLine P) r ↔ i < P.lines.val.length ∧ (line P i).ring = r := by
  simp [linesIn, everyLine]

theorem check_spec {R : Ring × Ring × ℕ} (hR : R ∈ rings) {top : ℕ} (h : Good c n) (hn : n ≤ 2 ^ 31 + 2 ^ 22) (h1 : c.plan.weighed.val ≤ n)
    (h2 : (eights c.plan (everyLine c.plan) R).length ≤ top) (h3 : top ≤ 66) {S : List program.Unit} (hS : unitOf R.2.1 ∉ S)
    (nb : Streams (fun u y => u = .Blind → y ∈ S) c) : let d := check top c R
    Good d (n + 2 ^ 17) ∧ Grown c d ∧ (d.plan.own_wires = c.plan.own_wires ∧ d.plan.weighed = c.plan.weighed ∧ d.plan.link = c.plan.link) ∧
      Calm c d ∧ Streams (fun u y => u = .Blind → y ∈ unitOf R.2.1 :: S) d ∧
      (d.plan.folds = c.plan.folds ∧ linesIn c.plan (everyLine c.plan) R.1 ++ linesIn c.plan (everyLine c.plan) R.2.1 = [] ∨
        ∃ f, d.plan.folds.val = c.plan.folds.val ++ [f] ∧ f.ring = R.2.1 ∧ (d.refused = false → Folded d f)) := by
  have hw := (Code.rings_ok hR).2.2.2.2.2
  obtain ⟨hl, hb⟩ := Code.eights_small c.plan (everyLine c.plan) R
  obtain ⟨a1, a2, a3, a4, a5⟩ := levels_spec hw h hn c.plan.parties.wide hb hl h1 (fun _ => nofun) nb
  simp only [check]
  generalize levels R.2.1 c.plan.parties.wide (eights c.plan (everyLine c.plan) R) c.plan.weighed.val c = places at *
  obtain ⟨b1, b2, b3, b4⟩ := lastMask_spec hw a1.good (by omega) c.plan.parties.narrow (eights c.plan (everyLine c.plan) R)
    (round := c.plan.weighed.val + top + 1) (by omega) (fun _ => nofun) a3
  generalize lastMask R.2.1 c.plan.parties.narrow (eights c.plan (everyLine c.plan) R) (c.plan.weighed.val + top + 1) places.2 = last at *
  have q := a1.trans b1
  have qc := a2.trans b2
  generalize hE : eights c.plan (everyLine c.plan) R = l at *
  generalize hO : linesIn c.plan (everyLine c.plan) R.1 ++ linesIn c.plan (everyLine c.plan) R.2.1 = all at *
  generalize hr : (if l ≠ [] then 2 else if all = [] then 0 else 1) = rows
  generalize hT : (rows + if ∃ i, Tests c.plan R.2.1 i then 1 else 0) = tested
  have r2 : rows ≤ 2 := by rw [← hr]; split_ifs <;> omega
  have t3 : tested ≤ 3 := by rw [← hT]; split_ifs <;> omega
  have r0 : rows = 0 → all = [] := by
    rw [← hr]; split_ifs <;> first | exact fun _ => ‹_› | exact fun x => absurd x (by decide)
  split <;> rename_i t0
  · exact ⟨(q.mono (by omega) (by omega)).good, q.grown, ⟨q.still.2.1, q.still.2.2.1, q.still.2.2.2.1⟩, qc,
      fun ok G hG x => List.mem_cons_of_mem _ (b3 ok G hG x), .inl ⟨q.still.2.2.2.2, r0 (by omega)⟩⟩
  have tl : (allTargets c.plan).length ≤ 32 := Proof.listed_le _
  have tc : tested * (allTargets c.plan).length ≤ 96 := (Nat.mul_le_mul t3 tl).trans (by norm_num)
  have ec : (word (tested * (allTargets c.plan).length)).val = _ := word_val (by omega)
  have s1 : 1 ≤ c.plan.terms.slots.val ∧ c.plan.terms.slots.val ≤ 16 := ⟨h.1.terms.2.2.2.2.1, h.1.slots_le.1⟩
  generalize hS' : (if rows = 1 ∨ ∃ i, Tests c.plan R.2.1 i ∧ ∃ w ∈ sides c.plan i, 0 < (node c.plan w).slot.val
    then c.plan.terms.slots.val - 1 else 0) = slots
  have s2 : slots < c.plan.terms.slots.val ∧ (rows = 1 ∨ c.plan.terms.slots.val = 1 → slots + 1 = c.plan.terms.slots.val) := by
    rw [← hS']; split <;> rename_i x
    · omega
    · exact ⟨by omega, fun y => y.elim (fun y => absurd (.inl y) x) fun y => by omega⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := blinds_spec hw q.good (by omega) (count := word (tested * (allTargets c.plan).length)) (slots := slots) (by omega)
    (by rw [q.grown.wider.terms]; exact s2.1) hS b3
  generalize drawn .Blind .All R.2.1 (word (tested * (allTargets c.plan).length)) false last.2 = a at *
  generalize (List.range' 1 slots).mapM (m := Makes) (fun s => apart .Blind R.2.1 (word (tested * (allTargets c.plan).length)) (word s)
    (some (word (a.2.plan.regions.val.length - 1)))) a.2 = b at *
  have q' := q.trans d1
  have qc' := qc.trans d2
  generalize hf : (⟨R.2.1, vec ((linesIn c.plan (everyLine c.plan) R.1).map word), vec ((linesIn c.plan (everyLine c.plan) R.2.1).map word),
    c.plan.weighed, vec (l.map word), vec places.1, decide (Splits c.plan (everyLine c.plan) R), last.1, word tested, a.1, vec b.1, vec [], false⟩ : Folds) = f
  have fl := q'.good.1.lengths.2.2.2.2.1
  have g3 : (snoc b.2.plan.folds f).val = b.2.plan.folds.val ++ [f] := snoc_val _ (by omega)
  obtain ⟨g1, g2⟩ := retag_spec (q'.good.mono (m := n + 2 ^ 17) (by omega) (by omega)) b.2.plan.own_wires b.2.plan.weighed b.2.plan.link
    (f := snoc b.2.plan.folds f) (.inl rfl) (by rw [g3]; simp; omega) id
  refine ⟨g1, q'.grown.trans g2, ⟨q'.still.2.1, q'.still.2.2.1, q'.still.2.2.2.1⟩, qc', d3,
    .inr ⟨f, by rw [← q'.still.2.2.2.2]; exact g3, by rw [← hf], fun ok => ?_⟩⟩
  replace ok : b.2.refused = false := ok
  refine Folded.mono q'.good.1 (q'.core ok) g2 rfl rfl ?_
  obtain ⟨g0, r0', run, -⟩ := h.2 (q'.ok ok)
  have ll := h.1.lines_le
  have nl (r : Ring) : nats (vec ((linesIn c.plan (everyLine c.plan) r).map word)).val = linesIn c.plan (everyLine c.plan) r :=
    nats_words ((List.length_filter_le ..).trans_lt (by simp [everyLine]; omega)) fun x hx => by have := (mem_linesIn.1 hx).1; omega
  have nb : nats f.blocks.val = l := by rw [← hf]; exact nats_words (by omega) fun x hx => by have := hb x hx; omega
  have lb : f.blocks.val.length = l.length := by rw [← nb, nats, List.length_map]
  have vp : f.levels.val = places.1 := by rw [← hf]; exact vec_val (by omega)
  have vf : f.further.val = b.1 := by rw [← hf]; exact vec_val (by omega)
  have es : nats f.small.val = linesIn c.plan (everyLine c.plan) R.1 := by rw [← hf]; exact nl _
  have ew : nats f.whole.val = linesIn c.plan (everyLine c.plan) R.2.1 := by rw [← hf]; exact nl _
  have eo : Check.order f = all := by rw [Check.order, es, ew, hO]
  have el : f.last = last.1 := by rw [← hf]
  have er : f.ring = R.2.1 := by rw [← hf]
  have eg : f.weighed = c.plan.weighed := by rw [← hf]
  have eb : f.blocks.val = [] ↔ l = [] := by rw [← List.length_eq_zero_iff, lb, List.length_eq_zero_iff]
  have e2 := (b1.trans d1).grown
  have e3 := q'.grown
  have W := e3.wider
  have rb : b.2.plan.run = false := W.run.trans run
  have inl : ∀ i ∈ Check.order f, i < c.plan.lines.val.length ∧ ((line c.plan i).ring = R.1 ∨ (line c.plan i).ring = R.2.1) := fun i hi => by
    rwa [eo, ← hO, List.mem_append, mem_linesIn, mem_linesIn, ← and_or_left] at hi
  have key {X : Type} [CommRing X] (C : Check.Checks X) (x : Names C R) : Check.FoldsOk C b.2.plan f := by
    have k1 : ∀ i ∈ Check.order f, Check.LineOk C c.plan i := fun i hi => lineOk_of h.1 x (inl i hi).1 (r0'.lines _ (mem_get (inl i hi).1)) (inl i hi).2
    have k2 := size_lt h.1 (order_nodup hR List.nodup_range es ew) fun i hi => (inl i hi).1
    have k3 := counts_eights x es ew k1 (fun i hi => h.1.starless (mem_get (List.mem_range.1 hi)))
      ((Code.sizes_le h.1 (every_fits _) hR).trans_lt (by omega)) (nb.trans hE.symm) (by rw [← hf]) (by simp [run])
    have l0 := line_same qc'.1
    have ei : Check.linesIn b.2.plan = Check.linesIn c.plan := funext fun r => by rw [Check.linesIn, l0, qc'.1, Check.linesIn]
    have ej : Check.joined b.2.plan = Check.joined c.plan := funext fun i => by rw [Check.joined, l0, Check.joined]
    have et : Check.takes C b.2.plan = Check.takes C c.plan := funext fun i => by rw [Check.takes, l0, Check.takes]
    have ez : Check.starLanes b.2.plan = Check.starLanes c.plan := funext fun i => by
      have : (line c.plan i).form.star = none := by
        by_cases o : i < c.plan.lines.val.length
        · exact h.1.starless (mem_get o)
        · rw [line, getElem!_neg c.plan.lines.val i o]; rfl
      rw [Check.starLanes, l0, Check.starLanes, this]; rfl
    have s0 : nats f.small.val = Check.linesIn b.2.plan C.small := by rw [ei, es, x.2.1]; rfl
    have w0 : nats f.whole.val = Check.linesIn b.2.plan C.whole := by rw [ei, ew, x.2.2.1]; rfl
    refine ⟨s0 ▸ .refl _, w0 ▸ .refl _, fun _ => ⟨s0, w0⟩, fun i hi => lineOk_mono W qc'.1 (k1 i hi), by rw [l0, ez, ej]; exact k2, ?_,
      ⟨by rw [vp, lb, a4], fun _ => eg.trans q'.still.2.2.1.symm, fun i hi => ?_⟩, ?_, ?_⟩
    · unfold Check.Counts Check.groups Check.singles Check.smallProducts at k3 ⊢
      rwa [l0, et, ez, ej, W.parties, W.run]
    · rw [lb] at hi
      have y := (a5 (e2.refused ok) i hi).mono e2
      have z : (nats f.levels.val)[i]! = (places.1[i]!).val := by
        rw [vp]; simp [nats, List.getElem?_eq_getElem (a4 ▸ hi)]
      rw [z, Check.blocks, nb, rb, W.parties, eg]
      exact ⟨⟨y.1, y.2.1, x.2.2.1 ▸ y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1⟩, y.2.2.2.2.2.2⟩
    · rw [el]
      split <;> rename_i y <;> rw [y] at b4
      · exact eb.2 b4
      · have z := b4.2.2.2.1.mono d1.grown
        rw [rb, W.parties, z.2.2.2.2.2.2, x.2.2.1, lb, eg]
        exact ⟨mt eb.1 b4.1, d1.grown.wider.isWire b4.2.1, ⟨z.1, z.2.1, x.2.2.1 ▸ z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1⟩, by omega⟩
    · rw [vf, d4, W.terms, eo]
      refine ⟨s2.1, fun y _ _ => s2.2 ?_⟩
      by_cases z : l = []
      · exact .inl (by rw [← hr, if_neg (not_not.2 z), if_neg y])
      · refine .inr (g0.parties.2.2.2.2.2.2.resolve_right fun x => z ?_)
        rw [← hE, eights, if_neg fun u => by simp [(x.resolve_right nofun).1] at u]
  have et : f.tested.val = tested := by rw [← hf]; exact word_val (by omega)
  have ei : f.blinds = a.1 := by rw [← hf]
  refine ⟨?_, ⟨?_, by omega, ?_⟩, ⟨fun y hy => ?_, ?_⟩, fun y hy L hL hw => ?_⟩
  · rw [er]
    simp only [rings, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    exacts [key _ namesK, key _ namesF, key _ namesP]
  · rw [et, ← hT, ← hr, er, eo, el, gapIn_same e3 h.1, tests_gap]
    congr 1
    cases x : last.1 <;> rw [x] at b4
    · simp [b4]
    · simp [b4.1]
  · rw [et, er, ei, vf, W.allTargets, ← ec]
    exact fun w hw => (d5 ok w hw).1
  · rw [el, Option.mem_def] at hy
    rw [hy] at b4
    exact (b4.2.2.1 (d1.ok ok)).mono (b1.core (d1.ok ok)) d1.grown
  · rw [ei, vf]
    exact fun w hw => (d5 ok w hw).2
  · rw [el, Option.mem_def] at hy
    rw [hy] at b4
    have := (h.1.lines L (qc'.1 ▸ hL)).2.2.2.1 _ hw
    have := a1.grown.wider.nodes
    have := b4.2.2.2.2
    omega

theorem checked_spec (h : Good c n) (hn : n ≤ 2 ^ 31 + 2 ^ 21) (h1 : c.plan.weighed.val ≤ n) (nb : NoBlind c) (hf : c.plan.folds.val = []) :
    let d := checked c
    Good d (n + 2 ^ 20) ∧ Grown c d ∧
      (d.plan.own_wires = c.plan.own_wires ∧ d.plan.weighed = c.plan.weighed ∧ d.plan.link = c.plan.link ∧ d.plan.lines = c.plan.lines) ∧
      (∀ s ∈ d.plan.steps.val, s ∈ c.plan.steps.val ∨ s.form = none) ∧ (d.plan.folds.val.map (·.ring)).Sublist [.K, .F, .P26] ∧
      (∀ L ∈ d.plan.lines.val, ∃ f ∈ d.plan.folds.val,
        f.ring = if L.ring = .Bit ∨ L.ring = .K then .K else if ShortRing L.ring then .P26 else .F) ∧
      (d.refused = false → ∀ f ∈ d.plan.folds.val, Folded d f) := by
  have le (R) (hR : R ∈ rings) : (eights c.plan (everyLine c.plan) R).length ≤ most (rings.map fun R => (eights c.plan (everyLine c.plan) R).length) :=
    le_most (List.mem_map_of_mem (f := fun R => (eights c.plan (everyLine c.plan) R).length) hR)
  have h3 : most (rings.map fun R => (eights c.plan (everyLine c.plan) R).length) ≤ 66 := most_le fun x hx => by
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hx
    exact (Code.eights_small ..).1
  unfold checked
  generalize most _ = top at *
  simp only [rings, List.foldl_cons, List.foldl_nil]
  obtain ⟨i1, g1, s1, c1, b1, f1⟩ := check_spec namesK.1 h (by omega) h1 (le _ namesK.1) h3 (S := []) (by simp)
    fun ok G hG x => by rcases nb ok G hG with e | e <;> rw [e] at x <;> cases x
  generalize check top c (.Bit, .K, 256) = d1 at *
  obtain ⟨i2, g2, s2, c2, b2, f2⟩ := check_spec namesF.1 i1 (by omega) (by rw [s1.2.1]; omega)
    (by rw [eights_congr c1.1 g1.wider.parties]; exact le _ namesF.1) h3 (by simp [unitOf]) b1
  generalize check top d1 (.Residue, .F, 11) = d2 at *
  have c12 := c1.trans c2
  obtain ⟨i3, g3, s3, c3, -, f3⟩ := check_spec namesP.1 i2 (by omega) (by rw [s2.2.1, s1.2.1]; omega)
    (by rw [eights_congr c12.1 (g1.trans g2).wider.parties]; exact le _ namesP.1) h3 (by simp [unitOf]) b2
  generalize check top d2 (.Short, .P26, 26) = d3 at *
  have c13 := c12.trans c3
  have u2 : d1.plan.folds.val ⊆ d2.plan.folds.val := by rcases f2 with ⟨e, -⟩ | ⟨y, e, -⟩ <;> simp [e]
  have u3 : d2.plan.folds.val ⊆ d3.plan.folds.val := by rcases f3 with ⟨e, -⟩ | ⟨y, e, -⟩ <;> simp [e]
  refine ⟨i3.mono (by omega) (by omega), g1.trans (g2.trans g3), ⟨s3.1.trans (s2.1.trans s1.1), s3.2.1.trans (s2.2.1.trans s1.2.1),
    s3.2.2.trans (s2.2.2.trans s1.2.2), c13.1⟩, c13.2, ?_, fun L hL => ?_, fun ok f m => ?_⟩
  · rcases f1 with ⟨e1, -⟩ | ⟨x, e1, r1, -⟩ <;> rcases f2 with ⟨e2, -⟩ | ⟨y, e2, r2, -⟩ <;> rcases f3 with ⟨e3, -⟩ | ⟨z, e3, r3, -⟩ <;> simp [*]
  · have pr := (i3.1.lines L hL).1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
    have out {P : Plan} (e : d3.plan.lines = P.lines) {a b : Ring} (x : linesIn P (everyLine P) a ++ linesIn P (everyLine P) b = []) :
        d3.plan.lines.val[i].ring ≠ a ∧ d3.plan.lines.val[i].ring ≠ b := by
      have mem : i ∈ linesIn P (everyLine P) d3.plan.lines.val[i].ring := mem_linesIn.2 ⟨e ▸ hi, by rw [← line_same e, ← Proof.line_eq hi]⟩
      rw [List.append_eq_nil_iff] at x
      exact ⟨fun y => (by rw [y, x.1] at mem; cases mem), fun y => (by rw [y, x.2] at mem; cases mem)⟩
    split <;> rename_i a
    · rcases f1 with ⟨-, m⟩ | ⟨x, e, r, -⟩
      · exact absurd a (not_or.2 (out c13.1 m))
      · exact ⟨x, u3 (u2 (by simp [e])), r⟩
    split <;> rename_i b
    · rcases f3 with ⟨-, m⟩ | ⟨x, e, r, -⟩
      · exact absurd b (not_or.2 (out c3.1 m))
      · exact ⟨x, by simp [e], r⟩
    · rcases f2 with ⟨-, m⟩ | ⟨x, e, r, -⟩
      · have := out (c2.trans c3).1 m
        rcases pr.served with (e | e | e | e) | e
        exacts [absurd (.inl e) a, absurd e this.1, absurd (.inr e) a, absurd e this.2, absurd e b]
      · exact ⟨x, u3 (by simp [e]), r⟩
  · have ok2 := g3.refused ok
    have ok1 := g2.refused ok2
    have old1 (f) (m : f ∈ d1.plan.folds.val) : Folded d1 f := by
      rcases f1 with ⟨e, -⟩ | ⟨x, e, -, r⟩ <;> rw [e, hf] at m
      · cases m
      · exact List.mem_singleton.1 m ▸ r ok1
    have old2 (f) (m : f ∈ d2.plan.folds.val) : Folded d2 f := by
      have k (f) (m) := (old1 f m).mono i1.1 (i1.2 ok1).1 g2 c2.1 s2.2.1
      rcases f2 with ⟨e, -⟩ | ⟨x, e, -, r⟩ <;> rw [e] at m
      · exact k f m
      · exact (List.mem_append.1 m).elim (k f) fun y => List.mem_singleton.1 y ▸ r ok2
    have k (f) (m) := (old2 f m).mono i2.1 (i2.2 ok2).1 g3 c3.1 s3.2.1
    rcases f3 with ⟨e, -⟩ | ⟨x, e, -, r⟩ <;> rw [e] at m
    · exact k f m
    · exact (List.mem_append.1 m).elim (k f) fun y => List.mem_singleton.1 y ▸ r ok

end Refine.SeedEngine.Batch.Full.Closed
