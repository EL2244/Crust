import Refine.SeedEngine.Proof.Program.Closed.Settle
import Refine.SeedEngine.Proof.Program.Closed.Passes
import Refine.SeedEngine.Statement.Program
/-! # The plan that finish gives keeps the rules of a batch -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c d : Program} {n : ℕ}

theorem owned_iff (y : Family) (j : ℕ) : Owned y j ↔ Owns y j := by cases y <;> rfl
theorem settle_ok (h : (settle d).refused = false) : d.refused = false ∧ d.plan.folds.val ≠ [] :=
  let a := (need_refused ..).1 h; ⟨a.1, a.2.2⟩
theorem Tied.settle (t : Tied d) : LinkOk (settle d).plan :=
  ⟨t.ok.link, t.ok.lengths, t.ok.ties, t.ok.numbers, fun x hx => let e := t.ok.dealers x hx
    ⟨e.numbers, e.moduli, e.sums, e.depth, e.list, e.rows⟩⟩
theorem foldsOk_settle {R : Type} [CommRing R] {C : Check.Checks R} {f} (h : Check.FoldsOk C d.plan f) : Check.FoldsOk C (settle d).plan f :=
  ⟨h.small, h.whole, h.all, h.lines, h.size, h.counts, h.levels, h.last, h.further⟩
theorem wideOk_settle {k : ℕ} {f} (h : Check.WideOk d.plan f k) : Check.WideOk (settle d).plan f k :=
  ⟨⟨h.ring.ring, h.ring.lines, h.ring.size, h.ring.blocks, h.ring.last⟩, h.small, h.lines, h.counts, h.levels, h.last, h.further⟩
theorem operands_lt {P : Plan} {w : ℕ} (h : NodeOk P w) {a} (ha : a ∈ operands (node P w).op) : a < w := by
  have k := h.2.2.2.2
  cases e : (node P w).op <;> rw [e] at k ha <;> simp only [operands, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at ha
  case Xor => rcases ha with rfl | rfl; exacts [k.2.1.1.1, k.2.2.1.1]
  case Not => exact ha ▸ k.2.1.1
  case And => exact ha ▸ k.2.1.1.1
  case Flip => exact ha ▸ k.2.1.1.1
  case Sum => obtain ⟨x, hx, rfl⟩ := ha; exact (k.2.2 x hx).1.1
  case Concat => obtain ⟨x, hx, rfl⟩ := ha; exact (k.2.2 x hx).1.1
  case Low => exact ha ▸ k.2.1
  case Pick => obtain ⟨x, hx, rfl⟩ := ha; exact (k.2.2.2.2.2.2.1 x hx).1
/-- The masks of places with no further masks are distinct. -/
theorem masks_nodup {l : List Step} (h : ∀ s ∈ l, s.also.val = []) (u : ∀ p < l.length, ∀ a ∈ l[p]!.mask, ∀ p' < l.length, l[p']!.mask = some a → p' = p) :
    (l.flatMap fun s => s.mask.toList ++ s.also.val.map (·.1)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun s hs => by rw [h s hs]; cases s.mask <;> simp, List.pairwise_iff_getElem.2 fun i j hi hj lt a x y => ?_⟩
  simp only [h _ (List.getElem_mem hi), h _ (List.getElem_mem hj), List.map_nil, List.append_nil, Option.mem_toList] at x y
  have := u i hi a (by rw [getElem!_pos l i hi]; exact x) j hj (by rw [getElem!_pos l j hj]; exact y)
  omega
theorem Sound.simple (h : Sound d n) (g : Regular (settle d).plan) : Simple (settle d).plan := by
  refine ⟨h.modes.2.2.1, fun s hs => ?_, fun L hL => ⟨(h.lines L hL).2.1, (h.lines L hL).2.2.1⟩, fun x hx l p e => ?_, h.picks⟩
  · obtain ⟨-, a, b, e, -⟩ := h.steps s hs
    obtain ⟨p, hp, rfl⟩ := mem_get hs
    refine ⟨a, Option.eq_none_iff_forall_not_mem.2 fun x hx => ?_, b, e⟩
    have := ((g.steps p hp).2.2.2.2.2.2.2.2.2.1 x hx).1
    rw [show (step (settle d).plan p).dot = none from a] at this
    cases this
  · have := (h.nodes x hx).2.2.2.2
    rw [e] at this; exact this

/-- What the rules on readers and on order need of a program after its checks. -/
structure Based (d : Program) : Prop where
  inv : Sound d (2 ^ 31 + 2 ^ 23) ∧ Core d ∧ Rest d
  weighed : 1 ≤ d.plan.weighed.val ∧ d.plan.weighed.val < 2 ^ 31 + 2 ^ 22
  tied : ∀ l ∈ d.plan.link, Tied d ∧ l.after.val + 4 ≤ d.plan.weighed.val
  forms : ∀ s ∈ d.plan.steps.val, ∀ f ∈ s.form, s.round.val ≤ d.plan.weighed.val
  lines : ∀ L ∈ d.plan.lines.val, (∀ w ∈ reads L.form ++ L.wire.toList.map (·.val), Stays d w d.plan.weighed.val) ∧
    ∀ u ∈ L.public, ∃ s ∈ d.plan.steps.val, s.kind = .Open ∧ s.public = some u ∧ s.round.val ≤ d.plan.weighed.val
  flow : ∀ f ∈ d.plan.folds.val, (∀ a ∈ f.last, Stays d a.1.val 0) ∧
    ∀ w ∈ f.blinds :: f.further.val, w.val < d.plan.nodes.val.length ∧ From d.plan w.val .Blind
section
variable (s : Based d)
include s
theorem Based.readers : ReadersOk (settle d).plan := by
  obtain ⟨h, g, r⟩ := s.inv
  have hw := s.weighed
  refine ⟨fun x hx => ?_, by rw [Proof.cap_eq]; show d.plan.weighed.val < _; omega, fun l hl => ?_,
    h.modes.2.2.1⟩
  · show x.1 < d.plan.nodes.val.length
    simp only [Batch.readers, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Option.mem_toList] at hx
    rcases hx with ((⟨w, hw, ⟨a, ha, rfl⟩ | rfl⟩ | ⟨L, hL, ⟨p, hp, rfl | rfl⟩ | ⟨a, ((ha | ha) | ha) | ⟨y, hy, -⟩, rfl⟩⟩) | ⟨t, ht, a, ha | ⟨y, hy, -⟩, rfl⟩) |
      ⟨l, hl, a, ⟨y, hy, b, hb, rfl⟩ | ⟨x, hx, t, ht, ha⟩, rfl⟩
    · exact (operands_lt (g.nodes w hw) ha).trans hw
    · exact hw
    · exact (h.lines L hL).2.2.2.2.1 _ (mem_reads (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)))
    · exact (h.lines L hL).2.2.2.2.1 _ (mem_reads (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)))
    · exact (h.lines L hL).2.2.2.2.1 _ (mem_reads (List.mem_append_right _ (List.mem_map.2 ⟨a, by simpa using ha, rfl⟩)))
    · exact ((r.lines L hL).1 _ (List.mem_append_right _ (List.mem_map.2 ⟨a, by simpa using ha, rfl⟩))).1
    · simp [(h.lines L hL).2.2.1] at ha
    · simp [(h.lines L hL).2.1] at hy
    · exact (h.steps t ht).2.2.2.2 a ha
    · simp [(h.steps t ht).2.2.2.1] at hy
    · exact (h.numbers y hy).2.2 b hb
    · have e := (s.tied _ hl).1.ok.dealers x (by rw [dealers, show d.plan.link = some l from hl]; exact hx)
      have b := (e.sums t ht).2.2
      rcases ha with rfl | rfl
      exacts [b.1.1, b.2.1.1]
  · have := (s.tied _ hl).2
    rw [Proof.cap_eq]; omega

theorem Based.flowOk (R : Regular (settle d).plan) : FlowOk (settle d).plan := by
  obtain ⟨h, g, r⟩ := s.inv
  refine ⟨⟨s.weighed.1, ?_⟩, fun w hw G a e j hj => ?_, fun w hw e => (g.shown w hw e).imp fun _ a => ⟨a.1, .inl a.2.1, a.2.2⟩, fun p hp a ha => ?_,
    ⟨masks_nodup (fun t ht => (h.steps t ht).2.2.2.1) fun p hp a ha => (g.masks p hp a ha).2, fun t ht => by simp [(h.steps t ht).2.2.2.1]⟩,
    fun t ht f hf => ⟨s.forms t ht f hf, (r.forms t ht f hf).imp fun L a => let y := (h.simple R).steps t ht; ⟨a.1, a.2.1,
      (h.lines L a.1).2.1.trans y.1.symm, (vec_eq (h.lines L a.1).2.2.1).trans (vec_eq y.2.2.1).symm, y.2.1⟩⟩,
    fun L hL => ⟨fun w hw => settle_stays h g ((s.lines L hL).1 w (by simpa [(h.lines L hL).2.1, (h.lines L hL).2.2.1, nats] using hw)), (s.lines L hL).2⟩, fun f hf => ?_, fun l hl => ?_⟩
  · rw [rounds, settle_rounds h (s.weighed.2.le.trans (by norm_num))]
    rw [List.length_map, List.length_range']
    exact le_max_left ..
  · have := (g.nodes w hw).2.2.2.2
    rw [show (node d.plan w).op = _ from e] at this
    rw [settle_region h this.1, ← owned_iff]
    exact g.owned w hw G a e j hj
  · exact ⟨(g.masks p hp a ha).1.imp (settle_from h g ((h.steps _ (get_mem hp)).2.2.2.2 a ha)) id, (g.masks p hp a ha).2⟩
  · have F := s.flow f hf
    exact ⟨fun a ha => settle_stays h g (F.1 a ha), fun w hw => settle_from h g (F.2 w hw).1 (F.2 w hw).2⟩
  · obtain ⟨t, b⟩ := s.tied _ hl
    obtain ⟨a1, a2, a3, a4⟩ := t.flow l hl
    refine ⟨b, a1, a2, fun i hi w hw => settle_stays h g (a3 i hi w hw), fun x hx => ?_⟩
    obtain ⟨b1, b3, b4, b5, b6⟩ := a4 x hx
    exact ⟨fun w hw => ⟨settle_stays h g (b1 w hw).1, settle_from h g (b1 w hw).1.1.1 (b1 w hw).2⟩,
      fun w hw => settle_stays h g (b3 w hw), fun w hw => settle_stays h g (b4 w hw),
      b5, b6.2.1, b6.2.2⟩

end

section
variable (s : Staged c d) (ok : (settle d).refused = false) (tn : c.plan.ties.val = [] ↔ c.plan.numbers.val = [])
include s
theorem Staged.isSome : d.plan.link.isSome ↔ d.plan.ties.val ≠ [] := by
  have := congrArg Option.isSome s.link
  rw [Option.isSome_map] at this
  rw [this, s.kept.same.1]
  split <;> simp [*]
include ok tn
theorem Staged.tied' {l} (hl : l ∈ d.plan.link) : Tied d ∧ l.after.val + 4 ≤ d.plan.weighed.val := by
  have e := s.link
  rw [Option.mem_def.1 hl] at e
  split at e
  · cases e
  · rename_i a
    obtain ⟨t, b⟩ := s.tied (settle_ok ok).1 a (mt tn.2 a)
    exact ⟨t, by rw [show l.after.val = _ from Option.some.inj e]; exact b⟩

theorem Staged.based : Based d := let k := (settle_ok ok).1
  ⟨⟨s.inv.1, s.inv.2 k⟩, s.weighed, fun _ => s.tied' ok tn, s.forms k, s.lines k, fun f hf => let F := s.folded k f hf
    ⟨F.flow.1, fun w hw => ⟨(F.blinds.2.2 w hw).1, F.flow.2 w hw⟩⟩⟩
theorem Staged.readers : ReadersOk (settle d).plan := (s.based ok tn).readers

theorem Staged.runOk : RunOk (settle d).plan := by
  obtain ⟨h, g⟩ := s.inv
  obtain ⟨k, hf⟩ := settle_ok ok
  obtain ⟨g, r⟩ := g k
  refine ⟨⟨settle_regular h g (s.weighed.2.le.trans (by norm_num)) hf s.rings (s.bits k) (s.kind.2 k), s.even.covered,
    fun t ht => congrArg (·.val) (s.even.steps t ht).1, fun F hF => ⟨(s.even.folds F hF).2 trivial, (s.even.folds F hF).1⟩,
    by simp [show (settle d).plan.checks.val = [] from h.modes.2.2.2]⟩, settle_draw h g (s.zoned k), s.readers ok tn, ⟨fun a => ?_, fun f hf => ?_⟩, ?_, fun f hf => ?_, h.modes.2.2.1⟩
  · exact (s.even.flat trivial).resolve_right fun e => absurd (e.symm.trans a) (by simp)
  · replace hf : f ∈ (settle d).plan.folds.val := by simpa [allFolds, show (settle d).plan.checks.val = [] from h.modes.2.2.2] using hf
    have := s.checks k f hf
    have np : f.ring ≠ .P26 := fun e => by
      obtain ⟨_, -, -, x⟩ := s.rings
      simpa [e] using x.subset (List.mem_map_of_mem (f := (·.ring)) hf)
    generalize f.ring = ring at this np ⊢
    cases ring <;> first | exact absurd rfl np | exact foldsOk_settle this | exact wideOk_settle this | exact ⟨foldsOk_settle this.1, this.2⟩
  · split <;> rename_i e
    · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 e
      exact ⟨(s.tied' ok tn hl).1.settle, s.isSome.1 e⟩
    · exact not_not.1 (mt s.isSome.2 e)
  · obtain ⟨a, b⟩ := (s.folded k f hf).blinds
    refine ⟨?_, b⟩
    rw [a]
    congr 1
    refine if_congr ?_ rfl rfl
    have res (t : ℕ) (ht : t < d.plan.ties.val.length) : gapRing (modOf (settle d).plan t) = .F := by
      rw [modOf, if_neg, gapRing, if_pos rfl]
      rintro ⟨w, hw, e⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? hw)
      exact nomatch (r.ties _ (get_mem ht) x hx).2.symm.trans e
    exact ⟨fun y => ⟨0, List.length_pos_iff.2 y.2, (res 0 (List.length_pos_iff.2 y.2)).trans y.1.symm⟩,
      fun ⟨t, ht, e⟩ => ⟨e.symm.trans (res t ht), List.ne_nil_of_length_pos (Nat.zero_lt_of_lt ht)⟩⟩

theorem Staged.flowOk : FlowOk (settle d).plan := (s.based ok tn).flowOk (s.runOk ok tn).plain.toRegular

theorem Staged.binds : Binds (settle d).plan := by
  obtain ⟨k, -⟩ := settle_ok ok
  refine ⟨s.covers k, (s.inv.2 k).2.forms, ?_, fun f hf => (s.folded k f hf).fresh⟩
  cases e : d.plan.link with
  | some l => exact (s.tied' ok tn e).1.dealt
  | none =>
    have t : c.plan.ties.val = [] := s.kept.same.1 ▸ not_not.1 (mt s.isSome.2 (by simp [e]))
    have x : dealers (settle d).plan = [] := by rw [dealers, show (settle d).plan.link = none from e]; rfl
    have y : (settle d).plan.numbers.val = [] := (congrArg (·.val) s.kept.same.2.1).trans (tn.1 t)
    simp [x, y]
end

theorem finish_some {P} (e : P ∈ finish c) : c.refused = false ∧ (c.plan.ties.val = [] ↔ c.plan.numbers.val = []) ∧
    (closed c).refused = false ∧ P = (closed c).plan := by
  unfold finish at e
  split at e
  · rename_i a
    exact ⟨a.1, a.2.1, a.2.2.1, (Option.some.inj e).symm⟩
  · cases e

theorem finish_ok (h : Built c n) {P} (e : P ∈ finish c) :
    RunOk P ∧ FlowOk P ∧ Binds P ∧ Keeps c P ∧ ((∀ x ∈ c.plan.nodes.val, PlainRing x.ring) → c.plan.seals = none → OnFields P) := by
  obtain ⟨-, tn, ok, rfl⟩ := finish_some e
  have s := staged h
  have pl := h.plainClosed
  unfold closed at ok ⊢
  generalize checked (weigh (linked (opening c))) = d at *
  have k := s.kept
  have hs := s.inv.1
  refine ⟨s.runOk ok tn, s.flowOk ok tn, s.binds ok tn, ⟨⟨k.ext.fixed.1, k.ext.fixed.2, s.own⟩,
    ⟨k.nodes, k.ext.lists.1, k.ext.lists.2.1, k.ext.lists.2.2.1, k.same.1, k.same.2.1, k.same.2.2⟩, ⟨?_, fun r hr => ?_⟩, k.later, s.link,
    seals_of_kind s.kind.1⟩, fun hp hu => ?_⟩
  · rw [settle_length hs]; exact k.ext.regions.1
  · rw [settle_region hs (hr.trans_le k.ext.regions.1)]; exact k.ext.regions.2 r hr
  · obtain ⟨a, b⟩ := pl hp
    refine ⟨(s.runOk ok tn).plain, ⟨a.1, a.2, a.3, a.4, fun G hG => ?_, b⟩, hs.simple (s.runOk ok tn).plain.toRegular, plain_of_kind s.kind.1 hu⟩
    obtain ⟨r, hr, rfl⟩ := mem_get hG
    rw [settle_length hs] at hr
    rw [show (settle d).plan.regions.val[r]! = _ from settle_region hs hr]
    exact (a.5 _ (get_mem hr) :)

end Refine.SeedEngine.Batch.Build
