import Refine.SeedEngineFirm.Proof.Builder.Closes.Ends
/-! # The flow and the link of a firm batch -/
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

open Full (From)
variable {G : firm.Firm} {b : Usize} {k : Tallied}

theorem ties_numbers (h : Firm c n) (h0 : (∃ i, Full.Tests c.plan .F i) ↔ ∃ j, Full.Deals c.plan j 0)
    (h1 : (∃ i, Full.Tests c.plan .P26 i) ↔ ∃ j, Full.Deals c.plan j 1) : c.plan.ties.val = [] ↔ c.plan.numbers.val = [] := by
  refine ⟨fun e => List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_, fun e => by_contra fun t => ?_⟩
  · have none (r i) : ¬ Full.Tests c.plan r i := fun z => by simpa [e] using z.1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h.numbers y hy).1 with a | a
    · exact (h0.2 ⟨_, y, hy, rfl, a⟩).elim (none _)
    · exact (h1.2 ⟨_, y, hy, rfl, a⟩).elim (none _)
  · have none (j a) : ¬ Full.Deals c.plan j a := fun ⟨_, y, _⟩ => by simp [e] at y
    have p := List.length_pos_of_ne_nil t
    by_cases z : Full.ShortTie c.plan 0
    · exact (h1.1 ⟨0, p, (if_pos z).symm⟩).elim fun j => none j 1
    · exact (h0.1 ⟨0, p, (if_neg z).symm⟩).elim fun j => none j 0

variable (s : Staged c d x G b k m)
include s
theorem Staged.drawnFrom {w u} (hw : w < x.plan.nodes.val.length) (a : From x.plan w u) : DrawnFrom (final d x G b k) w u := by
  obtain ⟨H, a, h1, h2⟩ := a
  obtain ⟨g, -, -, p⟩ := s.good.1.2 s.good.2.2.1
  have lt := (Full.drawn_lt (g.nodes w hw) h1).1
  exact ⟨H, a, .inl h1, (s.stream lt).trans ((p _ (mem_get lt)).symm.trans h2)⟩
theorem Staged.stands {w r} (a : Full.Closed.Stays { x with plan.firm := d.plan.firm } w r) : StandsBy (final d x G b k) w r :=
  ⟨a.1.lt, a.2.1, (Full.has_iff.1 a.1.1).2.1, fun H y e => (a.2.2 H y (e.resolve_right (s.good.1.1.secondless (mem_get a.1.lt) H y))).imp
    (s.drawnFrom a.1.lt) (s.drawnFrom a.1.lt)⟩
theorem Staged.same : x.plan.ties = c.plan.ties ∧ x.plan.numbers = c.plan.numbers ∧ x.plan.factors = c.plan.factors :=
  (s.first.2.2.2.2.trans s.grown).same
theorem Staged.isSome : x.plan.link.isSome ↔ x.plan.ties.val ≠ [] := by
  have := congrArg Option.isSome s.link.2.2.1
  rw [Option.isSome_map] at this
  rw [s.still.2.2.2.1, this, s.same.1]
  split <;> simp [*]
omit s in
theorem length_final (few : k.commit.val + 1 < 256) : rounds (final d x G b k) = k.commit.val + 1 := by
  rw [rounds, show (final d x G b k).rounds = filed x.plan (k.commit.val + 1) from rfl, Full.filed_val _ (by omega), List.length_map,
    List.length_range']
variable (tn : c.plan.ties.val = [] ↔ c.plan.numbers.val = [])
include tn
theorem Staged.tied {l} (hl : l ∈ x.plan.link) : Tied { x with plan.firm := d.plan.firm } ∧ l.after.val + 4 ≤ x.plan.weighed.val := by
  have e := s.link.2.2.1
  rw [← s.still.2.2.2.1, Option.mem_def.1 hl] at e
  split at e
  · cases e
  · rename_i a
    obtain ⟨t, y⟩ := s.link.2.2.2 a (mt tn.2 a)
    exact ⟨t.mono s.first.1.1 (s.first.1.2 s.ok).1 s.grown s.still.2.2.2.1, by
      rw [show l.after.val = _ from Option.some.inj e, s.still.2.2.1]; exact y⟩
theorem Staged.linkOk : let P := final d x G b k
    if P.link.isSome then LinkOk P ∧ P.ties.val ≠ [] else P.ties.val = [] ∧ P.numbers.val = [] := by
  intro P
  split <;> rename_i e
  · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 e
    have t := (s.tied tn hl).1
    exact ⟨⟨t.ok.link, t.ok.lengths, t.ok.ties, t.ok.numbers, fun y hy => let z := t.ok.dealers y hy
      ⟨z.numbers, z.moduli, z.sums, z.depth, z.list, z.rows⟩⟩, s.isSome.1 e⟩
  · have t : x.plan.ties.val = [] := not_not.1 (mt s.isSome.2 e)
    exact ⟨t, (congrArg (·.val) s.same.2.1).trans (tn.1 (s.same.1 ▸ t))⟩
theorem Staged.dealt : let P := final d x G b k
    ((dealers P).map (·.owner)).Nodup ∧ (∀ y ∈ P.numbers.val, ∃ a ∈ dealers P, a.owner = y.owner) ∧
      ∀ a ∈ dealers P, ∀ l, l ∈ nats a.numbers.val ↔ l < P.numbers.val.length ∧ (numbersAt P l).owner = a.owner := by
  intro P
  cases e : x.plan.link with
  | some l => exact (s.tied tn e).1.dealt
  | none =>
    have y := s.linkOk tn
    dsimp only at y
    rw [if_neg (by rw [show (final d x G b k).link = none from e]; simp)] at y
    have z : dealers P = [] := by rw [dealers, show P.link = none from e]; rfl
    simp [z, show P.numbers.val = [] from y.2]
theorem Staged.flowOk (fr : Framed (final d x G b k)) (few : k.commit.val + 1 < 256) : FlowOk (final d x G b k) := by
  obtain ⟨⟨h, g⟩, -, okx, -⟩ := s.good
  obtain ⟨g, r, run, -⟩ := g okx
  obtain ⟨gd, rd, rund, -⟩ := s.first.1.2 s.ok
  have ew : (final d x G b k).weighed = d.plan.weighed := s.still.2.2.1
  obtain ⟨w1, w2, w3, w4⟩ := s.weighed
  refine ⟨by rw [ew, length_final few]; omega, fun w hw H a e j hj => ?_, fun w hw e => ?_, fun p hp a ha => ?_, ⟨g.masks.1, fun t ht a ha => ?_⟩,
    fun t ht f hf => ⟨?_, ?_⟩, fun L hL => ?_, fun f hf => ?_, fun l hl => ?_⟩
  · rw [(s.settles.wider.parts (Full.drawn_lt (g.nodes w hw) e).1).2.1]
    exact g.owned w hw H a e j hj
  · obtain ⟨t, ht, y, z⟩ := g.shown w hw e
    refine ⟨t, ht, ?_, z⟩
    simpa [nats, Full.gives] using y
  · have mem : step x.plan p ∈ x.plan.steps.val := mem_get hp
    have y := g.masks.2 _ mem a (List.mem_append_left _ (Option.mem_toList.2 ha))
    refine ⟨y.2.imp (s.drawnFrom y.1) fun ⟨j, e, z, _⟩ => ⟨⟨j, e⟩, z.trans_lt ((h.steps _ mem).2.2.2.1 okx)⟩, fun p' hp' e => ?_⟩
    by_contra ne
    have := (List.nodup_flatMap.1 g.masks.1).2
    rw [List.pairwise_iff_getElem] at this
    have a1 : a ∈ spent x.plan.steps.val[p] := by rw [Batch.Proof.step_eq (P := x.plan) hp]; exact List.mem_append_left _ (Option.mem_toList.2 ha)
    have a2 : a ∈ spent x.plan.steps.val[p'] := by rw [Batch.Proof.step_eq (P := x.plan) hp']; exact List.mem_append_left _ (Option.mem_toList.2 e)
    rcases Nat.lt_or_gt_of_ne ne with o | o
    exacts [this p' p hp' hp o a2 a1, this p p' hp hp' o a1 a2]
  · have y := g.masks.2 t ht a.1 (List.mem_append_right _ (List.mem_map_of_mem ha))
    refine s.drawnFrom y.1 (y.2.resolve_right fun ⟨j, e, _⟩ => ?_)
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨-, z⟩, -⟩ := fr.steps p hp
    obtain ⟨_, _, o⟩ := (z a (by rwa [← Batch.Proof.step_eq hp])).2.2.2.2.1
    cases e.symm.trans o
  · rw [ew]
    exact (s.newer ht).elim (w4 t) fun y => by rw [y.1.1] at hf; cases hf
  · have i := (g.batch run).2.2.2 t ht
    obtain ⟨L, y1, y2, y3, y4, -⟩ := r.forms t ht f hf i
    exact ⟨L, y1, y2, y3, y4, i⟩
  · have hL : L ∈ d.plan.lines.val := s.still.1 ▸ hL
    have F := rd.lines L hL
    rw [ew, Build.reads_none (s.first.2.2.2.1.2.2.2.1 L hL)]
    refine ⟨fun w hw => ?_, fun u hu => ?_⟩
    · have hw : w ∈ lineWires L := by simpa [lineWires, nats, List.map_flatMap, or_assoc] using hw
      exact s.stands ((Full.Closed.Stays.of gd (s.first.2.1 s.ok) (F.1 w hw).1 ((F.1 w hw).2.trans w2)).mono gd s.grown)
    · have := F.2.2.2
      split at this
      · obtain ⟨t, ht, e1, e2⟩ := ((this.2.2.2.2 u hu).told (.inr rund)).2
        exact ⟨t, s.grown.wider.steps.subset ht, e1, e2, w4 t ht⟩
      · rw [this.2.2.2.2.1] at hu; cases hu
  · rw [show (final d x G b k).folds = d.plan.folds from s.still.2.2.2.2, s.link.2.1] at hf; cases hf
  · obtain ⟨t, y⟩ := s.tied tn hl
    obtain ⟨a1, a2, a3, a4⟩ := t.flow l hl
    refine ⟨y, a1, a2, fun i hi w hw => s.stands (a3 i hi w hw), fun z hz => ?_⟩
    obtain ⟨b1, b3, b4, b5, b6⟩ := (a4 z hz).flow
    exact ⟨fun w hw => ⟨s.stands (b1 w hw).1, s.drawnFrom (b1 w hw).1.1.lt (b1 w hw).2⟩, fun w hw => s.stands (b3 w hw),
      fun w hw => s.stands (b4 w hw), b5, b6.2.1, b6.2.2⟩

end Refine.SeedEngineFirm.Builder.Closing
