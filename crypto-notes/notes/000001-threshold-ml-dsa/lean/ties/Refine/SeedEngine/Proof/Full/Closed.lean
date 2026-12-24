import Refine.SeedEngine.Proof.Full.Closed.Stages
import Refine.SeedEngine.Proof.Full.Rules.Plain
import Refine.SeedEngine.Statement.Closes
/-! # The plan that finish gives keeps the rules of a batch -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Closed
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card Makes addNode addShown addStep addLine told bare knows one upto word_val vec_val snoc_val vec_nil
  need_refused le_most most_le afterOf ownersOf opening roundsOf)
variable {c d : Program} {n : ℕ}

theorem ending_ok (h : (ending d).refused = false) : d.refused = false ∧ d.plan.folds.val ≠ [] :=
  let a := (need_refused ..).1 h; ⟨a.1, a.2.2⟩
theorem Tied.ending (t : Tied d) : LinkOk (ending d).plan :=
  ⟨t.ok.link, t.ok.lengths, t.ok.ties, t.ok.numbers, fun x hx => let e := t.ok.dealers x hx
    ⟨e.numbers, e.moduli, e.sums, e.depth, e.list, e.rows⟩⟩
theorem foldsOk_ending {R : Type} [CommRing R] {C : Check.Checks R} {f} (h : Check.FoldsOk C d.plan f) : Check.FoldsOk C (ending d).plan f :=
  ⟨h.small, h.whole, h.all, h.lines, h.size, h.counts, h.levels, h.last, h.further⟩
theorem operands_lt {P : Plan} {w : ℕ} (h : NodeOk P w) {a} (ha : a ∈ operands (node P w).op) : a < w := by
  have k := h.2.2.2.2
  cases e : (node P w).op <;> rw [e] at k ha <;> simp only [operands, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at ha
  case Xor => rcases ha with rfl | rfl; exacts [k.2.1.1.1, k.2.2.1.1]
  case Not => exact ha ▸ k.2.1.1
  case And => exact ha ▸ k.2.1.1.1
  case Flip => exact ha ▸ k.2.1.1.1
  case Low => exact ha ▸ k.2.1
  case Sum => obtain ⟨x, hx, rfl⟩ := ha; exact (k.2.2 x hx).1.1
  case Pick => obtain ⟨x, hx, rfl⟩ := ha; exact (k.2.2.2.2.2.2.1 x hx).1
  case Concat => obtain ⟨x, hx, rfl⟩ := ha; exact (k.2.2 x hx).1.1
theorem roundsOf_facts (h : Firm d n) (hw : d.plan.weighed.val ≤ n) : roundsOf d ≤ n ∧ ∀ t ∈ d.plan.steps.val, t.round.val ≤ roundsOf d :=
  ⟨max_le hw (most_le fun x hx => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact (h.steps s hs).1),
    fun t ht => le_max_of_le_right (le_most (List.mem_map_of_mem ht))⟩
section
variable (h : Good d n) (ok : d.refused = false)
include h ok
theorem ending_from {w u} (hw : w < d.plan.nodes.val.length) (a : From d.plan w u) : DrawnFrom (ending d).plan w u := by
  obtain ⟨G, a, h1, h2⟩ := a
  obtain ⟨g, -, -, s⟩ := h.2 ok
  have lt := (drawn_lt (g.nodes w hw) h1).1
  exact ⟨G, a, .inl h1, (ending_stream h.1 lt).trans ((s _ (mem_get lt)).symm.trans h2)⟩
theorem ending_stays {w r} (a : Stays d w r) : StandsBy (ending d).plan w r :=
  ⟨a.1.lt, a.2.1, (has_iff.1 a.1.1).2.1, fun G x e => (a.2.2 G x (e.resolve_right (h.1.secondless (mem_get a.1.lt) G x))).imp
    (ending_from h ok a.1.lt) (ending_from h ok a.1.lt)⟩
end

section
variable (s : Staged c d) (ok : (ending d).refused = false) (tn : c.plan.ties.val = [] ↔ c.plan.numbers.val = [])
include s
theorem Staged.isSome : d.plan.link.isSome ↔ d.plan.ties.val ≠ [] := by
  have := congrArg Option.isSome s.link
  rw [Option.isSome_map] at this
  rw [this, s.grown.same.1]
  split <;> simp [*]
include ok tn
theorem Staged.tied' {l} (hl : l ∈ d.plan.link) : Tied d ∧ l.after.val + 4 ≤ d.plan.weighed.val := by
  have e := s.link
  rw [Option.mem_def.1 hl] at e
  split at e
  · cases e
  · rename_i a
    obtain ⟨t, b⟩ := s.tied (ending_ok ok).1 a (mt tn.2 a)
    exact ⟨t, by rw [show l.after.val = _ from Option.some.inj e]; exact b⟩
theorem Staged.readers : ReadersOk (ending d).plan := by
  obtain ⟨h, g⟩ := s.good
  obtain ⟨g, r, b, -⟩ := g (ending_ok ok).1
  have hw := s.weighed
  refine ⟨fun x hx => ?_, by unfold cap; show d.plan.weighed.val < _; omega, fun l hl => ?_, b⟩
  · show x.1 < d.plan.nodes.val.length
    simp only [Batch.readers, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with ((⟨w, hw, ⟨a, ha, rfl⟩ | rfl⟩ | ⟨L, hL, ⟨p, hp, rfl | rfl⟩ | ⟨a, ha, rfl⟩⟩) | ⟨t, ht, a, ha, rfl⟩) |
      ⟨l, hl, a, ⟨y, hy, b, hb, rfl⟩ | ⟨x, hx, t, ht, ha⟩, rfl⟩
    · exact (operands_lt (g.nodes w hw) ha).trans hw
    · exact hw
    · exact (h.lines L hL).2.2.2.1 _ (by simp only [lineWires, formWires, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inl ⟨p, hp, by simp⟩))))
    · exact (h.lines L hL).2.2.2.1 _ (by simp only [lineWires, formWires, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl (.inl ⟨p, hp, by simp⟩))))
    · refine (h.lines L hL).2.2.2.1 _ ?_
      simp only [lineWires, formWires, nats, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      rcases ha with ((ha | ha) | ha) | ⟨y, hy, ha⟩
      exacts [.inl (.inl (.inl (.inr ⟨a, ha, rfl⟩))), .inl (.inl (.inr ⟨a, ha, rfl⟩)), .inl (.inr ⟨a, ha, rfl⟩),
        .inr ⟨y, hy, ha.imp (congrArg _) (congrArg _)⟩]
    · exact (g.masks.2 t ht a (by simpa [spent] using ha)).1
    · exact (h.numbers y hy).2.2 b hb
    · have hl : d.plan.link = some l := Option.mem_toList.1 hl
      have e := (s.tied' ok tn hl).1.ok.dealers x (by rw [dealers, hl]; exact hx)
      have b := (e.sums t ht).2.2
      rcases ha with rfl | rfl
      exacts [b.1.1, b.2.1.1]
  · have := (s.tied' ok tn hl).2
    unfold cap; omega
theorem Staged.runOk {K} (ev : Even K d) (gd : guards d.plan &&& preparers d.plan = guards d.plan) : RunOk (ending d).plan := by
  obtain ⟨h, g⟩ := s.good
  obtain ⟨k, hf⟩ := ending_ok ok
  obtain ⟨g, r, b, -⟩ := g k
  obtain ⟨S, st⟩ := ending_settles h
  obtain ⟨r1, r2⟩ := roundsOf_facts h s.weighed.2.le
  have ck : (ending d).plan.checks.val = [] := (g.batch b).2.1
  refine ⟨g.plain h S rfl ⟨by omega, r2⟩ (by rw [if_neg (by rw [show (ending d).plan.run = false from b]; simp)]; exact ⟨ck, hf⟩)
    ⟨by rw [ck]; nofun, s.rings⟩ ev.ending rfl gd, g.drawOk h S b st, s.readers ok tn, ⟨fun a => ?_, fun f hf => ?_⟩, ?_, fun f hf => (s.folded k f hf).blinds, b⟩
  · rcases g.parties.2.2.2.2.2.2 with e | e | e
    · exact e
    · exact absurd (e.1.symm.trans a) (by simp)
    · cases e
  · rw [Batch.allFolds, ck, List.flatMap_nil, List.append_nil] at hf
    have := (s.folded k f hf).ok
    have m := s.rings.subset (List.mem_map_of_mem hf)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with e | e | e <;> rw [e] at this ⊢ <;> exact foldsOk_ending this
  · split <;> rename_i e
    · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 e
      exact ⟨(s.tied' ok tn hl).1.ending, s.isSome.1 e⟩
    · exact not_not.1 (mt s.isSome.2 e)
theorem Staged.flowOk : FlowOk (ending d).plan := by
  obtain ⟨k, hf⟩ := ending_ok ok
  have h := s.good.1
  obtain ⟨g, r, b, -⟩ := s.good.2 k
  have fr := @ending_from _ _ s.good k
  have st := @ending_stays _ _ s.good k
  obtain ⟨S, -⟩ := ending_settles h
  refine ⟨⟨s.weighed.1, ?_⟩, fun w hw G a e j hj => ?_, fun w hw e => ?_, fun p hp a ha => ?_,
    ⟨g.masks.1, fun t ht a ha => let y := g.masks.2 t ht a.1 (List.mem_append_right _ (List.mem_map_of_mem ha)); fr y.1 (y.2.resolve_right fun ⟨b, e, _⟩ => h.lowless (mem_get y.1) b e)⟩,
    fun t ht f hf => ⟨s.forms k t ht f hf, ?_⟩, fun L hL => ⟨fun w hw => st ((s.lines k L hL).1 w ?_), (s.lines k L hL).2⟩, fun f hf => ?_,
    fun l hl => ?_⟩
  · have := (roundsOf_facts h s.weighed.2.le).1
    rw [rounds, show (ending d).plan.rounds = filed d.plan (roundsOf d) from rfl, filed_val _ (by omega), List.length_map, List.length_range']
    exact le_max_left ..
  · rw [(S.wider.parts (drawn_lt (g.nodes w hw) e).1).2.1]
    exact g.owned w hw G a e j hj
  · obtain ⟨t, ht, y, z⟩ := g.shown w hw e
    refine ⟨t, ht, ?_, z⟩
    simpa [nats, gives] using y
  · have m : step d.plan p ∈ d.plan.steps.val := mem_get hp
    have y := g.masks.2 _ m a (List.mem_append_left _ (Option.mem_toList.2 ha))
    refine ⟨.inl (fr y.1 (y.2.resolve_right fun ⟨b, e, _⟩ => h.lowless (mem_get y.1) b e)), fun p' hp' e => ?_⟩
    by_contra ne
    have := (List.nodup_flatMap.1 g.masks.1).2
    rw [List.pairwise_iff_getElem] at this
    have a1 : a ∈ spent d.plan.steps.val[p] := by rw [Proof.step_eq (P := d.plan) hp]; exact List.mem_append_left _ (Option.mem_toList.2 ha)
    have a2 : a ∈ spent d.plan.steps.val[p'] := by rw [Proof.step_eq (P := d.plan) hp']; exact List.mem_append_left _ (Option.mem_toList.2 e)
    rcases Nat.lt_or_gt_of_ne ne with o | o
    exacts [this p' p hp' hp o a2 a1, this p p' hp hp' o a1 a2]
  · have i := (g.batch b).2.2.2 t ht
    obtain ⟨L, y1, y2, y3, y4, -⟩ := r.forms t ht f hf i
    exact ⟨L, y1, y2, y3, y4, i⟩
  · rw [Build.reads_none (h.starless hL)] at hw
    simpa [lineWires, nats, List.map_flatMap, or_assoc] using hw
  · have F := s.folded k f hf
    exact ⟨fun a ha => st (F.flow.1 a ha), fun w hw => fr (F.blinds.2.2 w hw).1 (F.flow.2 w hw)⟩
  · obtain ⟨t, b⟩ := s.tied' ok tn hl
    obtain ⟨a1, a2, a3, a4⟩ := t.flow l hl
    refine ⟨b, a1, a2, fun i hi w hw => st (a3 i hi w hw), fun x hx => ?_⟩
    obtain ⟨b1, b3, b4, b5, b6⟩ := (a4 x hx).flow
    exact ⟨fun w hw => ⟨st (b1 w hw).1, fr (b1 w hw).1.1.lt (b1 w hw).2⟩, fun w hw => st (b3 w hw), fun w hw => st (b4 w hw), b5, b6.2.1, b6.2.2⟩
theorem Staged.binds : Binds (ending d).plan := by
  obtain ⟨k, -⟩ := ending_ok ok
  obtain ⟨g, r, b, -⟩ := s.good.2 k
  refine ⟨s.covers, fun t ht f hf => r.forms t ht f hf ((g.batch b).2.2.2 t ht), ?_, fun f hf => (s.folded k f hf).fresh⟩
  cases e : d.plan.link with
  | some l => exact (s.tied' ok tn e).1.dealt
  | none =>
    have t : c.plan.ties.val = [] := s.grown.same.1 ▸ not_not.1 (mt s.isSome.2 (by simp [e]))
    have x : dealers (ending d).plan = [] := by rw [dealers, show (ending d).plan.link = none from e]; rfl
    have y : (ending d).plan.numbers.val = [] := (congrArg (·.val) s.grown.same.2.1).trans (tn.1 t)
    simp [x, y]
end

/-- Ties need numbers, and numbers need ties. -/
theorem ties_numbers (h : Firm c n) (h0 : (∃ i, Tests c.plan .F i) ↔ ∃ j, Deals c.plan j 0) (h1 : (∃ i, Tests c.plan .P26 i) ↔ ∃ j, Deals c.plan j 1) :
    c.plan.ties.val = [] ↔ c.plan.numbers.val = [] := by
  refine ⟨fun e => List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_, fun e => by_contra fun t => ?_⟩
  · have none (r i) : ¬ Tests c.plan r i := fun y => by simpa [e] using y.1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h.numbers x hx).1 with m | m
    · exact (h0.2 ⟨_, x, hx, rfl, m⟩).elim (none _)
    · exact (h1.2 ⟨_, x, hx, rfl, m⟩).elim (none _)
  · have none (j m) : ¬ Deals c.plan j m := fun ⟨_, y, _⟩ => by simp [e] at y
    have p := List.length_pos_of_ne_nil t
    by_cases z : ShortTie c.plan 0
    · exact (h1.1 ⟨0, p, (if_pos z).symm⟩).elim fun j => none j 1
    · exact (h0.1 ⟨0, p, (if_neg z).symm⟩).elim fun j => none j 0

theorem closes : Closes := fun c n h P e => by
  unfold finish at e
  split at e
  swap
  · cases e
  rename_i a
  obtain ⟨ok0, hr, t0, t1, ok, -⟩ := a
  obtain rfl := Option.some.inj e
  have tn := ties_numbers h.firm.1 t0 t1
  have s := staged h ok0 hr
  have ev := h.even.linked.weigh.checked
  unfold closed at ok ⊢
  generalize checked _ = d at *
  have k := s.grown
  have W := k.wider
  obtain ⟨S, -⟩ := ending_settles s.good.1
  have ek : guarding d.plan = guarding c.plan := ev.kind
  have eg : guards d.plan = guards c.plan := by
    have := congrArg (Option.elim · 0 fun x => x.1.val) ek
    unfold guards; cases x : d.plan.seals <;> cases y : c.plan.seals <;> simpa [guarding, x, y] using this
  refine ⟨s.runOk ok tn ev (by rw [eg, W.preparers]; exact h.ordered.guarded ok0), s.flowOk ok tn, s.binds ok tn, ⟨W.terms, W.parties, s.own⟩,
    ⟨k.nodes, W.steps, W.publics, k.lines, k.same⟩, ⟨W.regions.trans S.wider.regions, fun r hr => ?_⟩, fun t ht => ?_, s.link, ek⟩
  · exact ⟨(ending_stream s.good.1 (hr.trans_le W.regions)).trans (k.streams r hr), ((W.trans S.wider).parts hr).2.1⟩
  · obtain ⟨a, b⟩ := k.later t ht
    exact ⟨fun w hw => a w ((List.mem_append.1 hw).elim (fun y => List.mem_append_left _ (List.mem_append_left _ y))
      fun y => List.mem_append_right _ (List.mem_append_left _ y)), b⟩

end Refine.SeedEngine.Batch.Full.Closed

theorem Refine.SeedEngine.Batch.Full.closes_holds : Refine.SeedEngine.Batch.Full.Closes := Refine.SeedEngine.Batch.Full.Closed.closes
