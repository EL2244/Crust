import Refine.SeedEngineFirm.Proof.Builder.Closes.Flow
/-! # Owners, searches and the other rules of a firm batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Closing
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word vec snoc most need head told bare opening afterOf word_val vec_val snoc_val need_refused le_most most_le)
open Full (Firm Core Rest Even Own Wider fixedOf mem_get mem_vec of_snoc everyLine filed plainUse spent lineWires)
open Full.Closed (Good NoBlind Tied)
variable {c d e x : Program} {n m : ℕ}

variable {G : firm.Firm} {b : Usize} {k : Tallied}

theorem head_unique {p : ℕ → Prop} {j : ℕ} (hj : j < 32) (h : ∀ i, p i ↔ i = j) : ((List.range 32).filter fun i => p i).headD 32 = j := by
  rw [show (List.range 32).filter (fun i => p i) = [j] from (List.filter_congr fun i _ => decide_eq_decide.2 (h i)).trans
    ((List.filter_eq j).trans (by rw [List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 hj)]; rfl))]
  rfl
theorem filter_steps (P : Plan) (p : Step → Prop) : ((List.range P.steps.val.length).filter fun i => p (step P i)).length =
    (P.steps.val.filter fun t => p t).length := by
  conv_rhs => rw [show P.steps.val = (List.range P.steps.val.length).map (step P) from List.ext_getElem (by simp) fun i hi _ => by
    simp [Batch.Proof.step_eq hi], List.filter_map, List.length_map]
  rfl

variable (s : Staged c d x G b k m)
include s
theorem Staged.old {w : ℕ} (hw : w < d.plan.nodes.val.length) : node (final d x G b k) w = node d.plan w := s.grown.node hw
theorem Staged.wider : Wider d.plan (final d x G b k) := s.after.trans s.settles.wider
theorem Staged.sums : summed (final d x G b k) = summed c.plan ∧ summed d.plan = summed c.plan := by
  simp [final, SeedEngineFirm.summed, s.firm.1, s.firm.2.2.1]
theorem Staged.owning : let P := final d x G b k
    ∃ l, owned P = l ++ (dealers P).zipIdx.flatMap (fun a => let i := P.lines.val.length - 2 * (dealers P).length + 2 * a.2
      [(i, a.1.owner.val), (i + 1, a.1.owner.val)]) ∧
    l.map (·.1) = (List.range P.lines.val.length).filter (IsClaim <| line P ·) ∧ ∀ a ∈ l, ∀ j, KnowsAll P (line P a.1) j ↔ j = a.2 := by
  intro P
  have h := s.first.1.1
  have := s.good.2.1
  have hl := h.lines_le
  have el : P.lines = d.plan.lines := s.still.1
  have ed : dealers P = dealers d.plan := by rw [dealers, show P.link = d.plan.link from s.still.2.2.2.1]; rfl
  have few := s.few
  have ln (i) : line P i = line d.plan i := by unfold line; rw [el]
  have one (i) (hi : i ∈ (everyLine d.plan).filter (IsClaim <| line d.plan ·)) : let j := ((List.range 32).filter (KnowsAll d.plan (line d.plan i) ·)).headD 32
      j < 32 ∧ ∀ y, KnowsAll P (line d.plan i) y ↔ y = j := by
    obtain ⟨i1, i2⟩ := List.mem_filter.1 hi
    have hL : line d.plan i ∈ d.plan.lines.val := mem_get (List.mem_range.1 i1)
    obtain ⟨j, j1, j2⟩ := s.first.2.2.2.1.2.1 _ hL (of_decide_eq_true i2)
    have lt : j < 32 := j1.1.trans_le (by have := h.terms; unfold Valid at this; omega)
    have u : ∀ y, KnowsAll d.plan (line d.plan i) y ↔ y = j := fun y => ⟨j2 y, fun e => e ▸ j1⟩
    rw [head_unique lt u]
    refine ⟨lt, fun y => Iff.trans (and_congr (by rw [s.wider.terms]) (forall₂_congr fun w hw => s.wider.knows ?_)) (u y)⟩
    exact (h.lines _ hL).2.2.2.1 w (by simp [lineWires, hw])
  refine ⟨((everyLine d.plan).filter (IsClaim <| line d.plan ·)).map fun i => (i, ((List.range 32).filter (KnowsAll d.plan (line d.plan i) ·)).headD 32),
    ?_, by simp only [List.map_map, el, ln]; exact List.map_id _, fun a ha y => ?_⟩
  · have f : ((everyLine d.plan).filter (IsClaim <| line d.plan ·)).length ≤ d.plan.lines.val.length :=
      (List.length_filter_le ..).trans (by simp [everyLine])
    rw [show owned P = (vec (owners d.plan)).val.map fun a => (a.1.val, a.2.val) from rfl, vec_val (by
      simp [owners, List.length_flatMap]; omega), owners, List.map_append, List.map_map, List.map_flatMap, el, ed]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      have := List.mem_range.1 (List.mem_filter.1 hi).1
      exact Prod.ext (word_val (by omega)) (word_val ((one i hi).1.trans (by norm_num)))
    · refine List.flatMap_congr fun a ha => ?_
      have := (List.mem_zipIdx' ha).1
      simp only [List.map_cons, List.map_nil]
      rw [word_val (by omega), word_val (by omega)]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [ln]; exact (one i hi).2 y
theorem Staged.search (S : Sound c n) (ok : c.refused = false) (reach : ∀ j < 4, reach (final d x G b k) j ≤ streamEnd j) :
    Searchable (final d x G b k) := by
  obtain ⟨-, -, q3, q4, q5, q6, q9, q7, q8⟩ := s.first.2.2.2.1
  obtain ⟨gd, rd, -⟩ := s.first.1.2 s.ok
  obtain ⟨e1, e2⟩ := s.sums
  have W := s.wider
  have en : (final d x G b k).numbers = d.plan.numbers := s.grown.same.2.1
  have et : (final d x G b k).ties = d.plan.ties := s.grown.same.1
  have own (i j) : OwnsTie (final d x G b k) i j ↔ OwnsTie d.plan i j := by unfold OwnsTie; rw [en]
  have sum (a) (ha : a ∈ summed c.plan) : SumOk (final d x G b k) a :=
    ((S.rest ok).summed a ha).wider (s.before.trans W) (by rw [et, s.first.2.2.2.2.same.1]) (S.ruled ok).1.nodes
  have sum' (a) (ha : a ∈ summed c.plan) : SumOk d.plan a :=
    ((S.rest ok).summed a ha).wider s.before (by rw [s.first.2.2.2.2.same.1]) (S.ruled ok).1.nodes
  rw [e2] at q6 q7 q8 q9
  refine ⟨⟨(congrArg (·.val) s.grown.same.2.2).trans q3, fun L hL => q4 L (s.still.1 ▸ hL), fun w hw => ?_⟩, fun i hi => ?_,
    e1.symm ▸ ⟨?_, q7, fun a ha => ?_, fun p hp e => ?_⟩, reach⟩
  · replace hw : w < d.plan.own_wires.val := s.still.2.1 ▸ hw
    have lt : w < d.plan.nodes.val.length := (s.link.1 ▸ hw).trans_le s.before.nodes
    obtain ⟨y1, y2, y3⟩ := q5 w hw
    unfold Takes
    rw [s.old lt]
    refine ⟨y1, fun a e => ?_, by simpa [firmBits, s.firm.2.2.1, final] using y3⟩
    rw [s.old (((s.first.1.1.wire lt).2.2.2.2.2 a e).2)]; exact y2 a e
  · rw [et] at hi
    rw [sides, et, e1]
    exact ⟨(rd.ties i hi).1, by simpa only [own] using q6 i hi⟩
  · obtain ⟨F, eF⟩ := firm_some S.firm
    simpa [SeedEngineFirm.summed, eF] using (S.firm.extra F eF).summed.2
  · obtain ⟨y1, y2, y3, y4, y5, y6⟩ := sum a ha
    refine ⟨y1, y2, fun j hj => ?_, y3, s.drawnFrom y3.1 ?_, y5, y6⟩
    · rw [W.step (sum' a ha).2.1.1]; exact q9 a ha j ((own ..).1 hj)
    · exact s.after.from (sum' a ha).2.2.1.1 (gd.nodes _ (sum' a ha).2.2.1.1) (sum' a ha).2.2.2.1
  · have old : p < d.plan.steps.val.length := by
      by_contra o
      obtain ⟨T, hT, y⟩ := s.inner.1
      replace hp : p < (d.plan.steps.val ++ T).length := hT ▸ hp
      rw [step, show (final d x G b k).steps.val = _ from hT, getElem!_pos (d.plan.steps.val ++ T) p hp, List.getElem_append_right (by omega)] at e
      rcases (y _ (List.getElem_mem _)).2.2.1 with z | z <;> cases e.symm.trans z.1
    rw [W.step old] at e
    have sub : ((summed c.plan).map (·.place.val)).Subperm ((List.range d.plan.steps.val.length).filter fun i => (step d.plan i).kind = .Sum) :=
      List.subperm_of_subset (by
        rw [show (fun a : Summed => a.place.val) = (fun p : Place => p.val) ∘ (·.place) from rfl, ← List.map_map]
        exact q7.map fun _ _ => UScalar.eq_of_val_eq) fun i hi => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
        exact List.mem_filter.2 ⟨List.mem_range.2 (sum' a ha).2.1.1, decide_eq_true (sum' a ha).2.1.2.1⟩
    have := (sub.perm_of_length_le (by rw [filter_steps d.plan (·.kind = .Sum), q8, List.length_map])).symm.subset
      (List.mem_filter.2 ⟨List.mem_range.2 old, decide_eq_true e⟩)
    obtain ⟨a, ha, y⟩ := List.mem_map.1 this
    exact ⟨a, ha, y⟩
theorem Staged.batchOk (S : Sound c n) (ok : c.refused = false) (hr : c.plan.run = false) (tn : c.plan.ties.val = [] ↔ c.plan.numbers.val = [])
    (sh : Shared (final d x G b k)) (few : k.tests.val.length ≤ 3 ∧ k.commit.val + 1 < 256)
    (ready : (∀ y ∈ x.plan.nodes.val, y.ready.val < k.commit.val + 1) ∧ ∀ u ∈ x.plan.publics.val, u.ready.val < k.commit.val + 1)
    (reach : ∀ j < 4, reach (final d x G b k) j ≤ streamEnd j) : BatchOk (final d x G b k) := by
  obtain ⟨⟨h, g⟩, hm, okx, -⟩ := s.good
  obtain ⟨g, -, run, -⟩ := g okx
  have U := S.rest ok
  have W := s.before.trans s.wider
  have K := U.kind.wider W
  have run' : (final d x G b k).run = false := run
  have D := sh.draw
  obtain ⟨l, p⟩ := s.placed
  have fx : (G.span, G.audit, G.locks) ∈ fixedOf x.plan := by simp [fixedOf, s.firm.2.2.2]
  refine ⟨⟨⟨D.terms, D.lengths, sh.framed.nodes, D.bits⟩, D.units, fun H hH => ?_, D.copies, D.apart, D.order, D.second⟩,
    s.flowOk tn sh.framed few.2, s.linkOk tn, s.dealt tn, ⟨k, s.tallied, s.tally.2.2.1, few.1, (length_final few.2).symm, fun t ht => s.early ht, ?_⟩,
    by rw [length_final few.2]; exact ready, ⟨by simpa [run'] using K.locks, fun q hq j e1 e2 => ((g.steps q hq).2.2.2.2.2.2 _ fx).2 j e1 e2⟩,
    ⟨fun y => ?_, fun q y => ?_, fun r => ?_, ?_⟩, K.narrow run', fun t ht j hj => ?_, s.owning, s.search S ok reach⟩
  · obtain ⟨r, hr, rfl⟩ := Full.Closed.region_mem hH
    obtain ⟨p1, p2, -⟩ := p r (l ▸ hr)
    refine ⟨?_, (D.regions _ hH).1, by rw [Batch.Proof.cap_eq]; omega, (D.regions _ hH).2.2⟩
    rw [p1, (g.regions.regions r (l ▸ hr)).2.2.2 run]; rfl
  · rw [s.tally.2.2.2, show (final d x G b k).own_wires = d.plan.own_wires from s.still.2.1, s.link.1]
    exact s.before.nodes
  · cases hr.symm.trans (S.modes.2 ((fixed_parts W.firm).2.1.1 y))
  · cases hr.symm.trans (U.bare q (by simpa [IsBare, final, s.firm.1] using y)).1
  · simp [appended, final, U.appended hr G s.firm.1]
  · refine s.wide.2.2.imp id fun ⟨w, hw, j, e⟩ => ?_
    have := (s.first.2.2.2.1.2.2.2.2.1 w (s.link.1 ▸ hw)).2.2 j ((s.before.fields hw).1.trans e)
    simpa [firmBits, s.firm.2.2.1, final] using this.1
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ht
    rw [Batch.Proof.step_eq hq] at hj
    exact (((g.steps q hq).2.2.2.2.2.2 _ fx).1 j hj).resolve_left (by simp [run])

end Refine.SeedEngineFirm.Builder.Closing
