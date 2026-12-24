import Refine.SeedEngineFirm.Proof.Builder.Tally.Defs
/-! # Pre stands as a plan grows, and gives TallyOk at the end -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec upto Binary)
open Full (Wider Lined spent plainUse)
variable {P Q : Plan} {k : Tallied} {t : Test} {«name» : Usize}
theorem partIn_wider (W : Wider P Q) (e : Q.numbers = P.numbers) (x : Linked P) {L L' : Line} (a : Full.Alike L L')
    (h : ∀ w ∈ L.parts.val, w.val < P.nodes.val.length) (s : ℕ) : PartIn Q L' s ↔ PartIn P L s := by
  obtain ⟨_, _, rfl⟩ := a
  unfold PartIn
  rw [e]
  exact or_congr_right (or_congr (exists_congr fun w => and_congr_right fun hw => by rw [(W.fields (h w hw)).2.2.2.2.1])
    (and_congr_right fun _ => exists_congr fun y => and_congr_right fun hy => exists_congr fun b => and_congr_right fun hb => by
      rw [(W.fields (x.2 y hy b hb)).2.2.2.2.1]))
theorem gapPart_wider (W : Wider P Q) (e : Q.ties = P.ties) (x : Linked P) (ring : Ring) (s : ℕ) : GapPart Q ring s ↔ GapPart P ring s := by
  have s1 : sides Q = sides P := funext fun i => by unfold sides; rw [e]
  unfold GapPart GapIn modOf
  rw [e, s1]
  refine exists_congr fun i => ⟨fun y => ?_, fun y => ?_⟩ <;> have lt := x.1 i y.1.1
  all_goals
    have a : (∃ w ∈ (sides P i).head?, (node Q w).ring = .Short) ↔ ∃ w ∈ (sides P i).head?, (node P w).ring = .Short :=
      exists_congr fun w => and_congr_right fun hw => by rw [(W.fields (lt w (List.mem_of_mem_head? hw))).1]
    have b : (∃ w ∈ sides P i, (node Q w).slot.val = s) ↔ ∃ w ∈ sides P i, (node P w).slot.val = s :=
      exists_congr fun w => and_congr_right fun hw => by rw [(W.fields (lt w hw)).2.2.2.2.1]
    simp only [a, b] at y ⊢
    exact y
theorem lineOk_wider (W : Wider P Q) {L : Line} (x : Slots.LineOk P L) : Slots.LineOk Q L := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  refine ⟨x1, fun d hd => let z := x2 d hd; ⟨W.dotFits z.1, W.sideOk z.2.1, z.2.2⟩,
    fun a ha => let z := x3 a ha; ⟨W.isWire z.1, by rw [(W.fields z.1.1).2.2.2.2.1, W.terms]; exact z.2.1, z.2.2⟩, ?_⟩
  split at x4
  · exact ⟨W.terms ▸ x4.1, W.formOk x4.2.1, x4.2.2.1, fun a ha => W.isWire (x4.2.2.2.1 a ha), fun u hu => let z := x4.2.2.2.2 u hu
      ⟨z.1.trans_le W.publics.length_le, W.shown z.1 ▸ z.2⟩⟩
  · obtain ⟨y1, y2, y3, y4, y5, a, ha, y6⟩ := x4
    exact ⟨y1, y2, y3, y4, y5, a, ha, W.terms ▸ W.isWire y6⟩
theorem Rows.mono (W : Wider P Q) (hl : Lined P Q) (hn : P.run = true → ∀ i ∈ Slots.order t, (line Q i).«name» = (line P i).«name»)
    (hw : P.run = false → Q.weighed = P.weighed) (x : Rows P «name» t) : Rows Q «name» t := by
  have al (i) (hi : i ∈ Slots.order t) := hl.2 i (x.lines i hi).1
  have sm {i} (hi : i ∈ nats t.small.val) : i ∈ Slots.order t := List.mem_append_left _ hi
  have wh {i} (hi : i ∈ nats t.whole.val) : i ∈ Slots.order t := List.mem_append_right _ hi
  have same (i) (hi : i ∈ Slots.order t) : (line Q i).ring = (line P i).ring ∧ (line Q i).slot = (line P i).slot ∧
      (line Q i).count = (line P i).count ∧ (line Q i).form = (line P i).form ∧ (line Q i).dot = (line P i).dot ∧
      (line Q i).parts = (line P i).parts ∧ Check.joined Q i = Check.joined P i ∧ Check.starLanes Q i = Check.starLanes P i := by
    obtain ⟨_, _, y⟩ := al i hi
    unfold Check.joined Check.starLanes
    rw [y]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    cases e : (line P i).form.star with
    | none => rfl
    | some a => exact congrArg (·.val) (W.fields ((x.stand i hi).2.1 a.2.val (by simp [rowWires, reads, starWires, e])).1).2.1
  have mul (i) (hi : i ∈ Slots.order t) : Slots.Multiplies (line Q i) ↔ Slots.Multiplies (line P i) := by
    unfold Slots.Multiplies; rw [(same i hi).2.2.2.1, (same i hi).2.2.2.2.1]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ⟨(x.lines i hi).1.trans_le hl.1, ?_⟩, ?_, ⟨x.counts.1, x.counts.2.1, fun a ⟨i, hi, b⟩ =>
    x.counts.2.2.1 a ⟨i, hi, (same i (sm hi)).2.2.2.1 ▸ b⟩, x.counts.2.2.2⟩, ⟨x.lasts.1, x.lasts.2.1, fun a i hi b =>
    (same i hi).2.1 ▸ x.lasts.2.2 a i hi ((mul i hi).1 b)⟩, fun a b i hi => mt (mul i hi).1 (x.flat a (W.parties ▸ b) i hi), fun a ha => ?_,
    x.order, fun i hi => ?_, fun a => have b := W.run.symm.trans a; (x.batch b).trans (hw b).symm⟩
  · obtain ⟨y1, y2, w, y3, y4⟩ := x.small i hi
    rw [(same i (sm hi)).1, (same i (sm hi)).2.1]
    exact ⟨y1, y2, w, y3.trans_le W.nodes, (W.fields y3).1.trans y4⟩
  · rw [(same i (wh hi)).1, (same i (wh hi)).2.2.2.2.1, (same i (wh hi)).2.2.2.2.2.1]; exact x.whole i hi
  · obtain ⟨_, _, y⟩ := al i hi
    rw [y]; exact lineOk_wider W (x.lines i hi).2
  · rw [List.map_congr_left fun i hi => by
      rw [(same i hi).2.2.1, (same i hi).2.2.2.1, (same i hi).2.2.2.2.2.2.1, (same i hi).2.2.2.2.2.2.2]]
    exact x.size
  · have on {l : List ℕ} (h : ∀ i ∈ l, i ∈ Slots.order t) {f g : ℕ → ℕ} (e : ∀ i ∈ Slots.order t, f i = g i) :
        ((l.filter fun i => (line Q i).slot.elim 0 (·.val) = a.slot.val).map f).sum =
          ((l.filter fun i => (line P i).slot.elim 0 (·.val) = a.slot.val).map g).sum := by
      rw [List.filter_congr fun i hi => by rw [(same i (h i hi)).2.1], List.map_congr_left fun i hi => e i (h i (List.mem_of_mem_filter hi))]
    have := x.ends a ha
    unfold EndsAt at *
    dsimp only at *
    rwa [on (fun _ => sm) fun i hi => by rw [(same i hi).2.2.1, (same i hi).2.2.2.1],
      on (fun _ => sm) fun i hi => by rw [(same i hi).2.2.2.2.2.2.1, (same i hi).2.2.2.2.2.2.2],
      on (fun _ => wh) fun i hi => by rw [(same i hi).2.2.1, (same i hi).2.2.2.1]]
  · obtain ⟨y1, y2, y3⟩ := x.stand i hi
    refine ⟨fun r => have b := W.run.symm.trans r; (hn b i hi).trans (y1 b), ?_⟩
    obtain ⟨_, _, y⟩ := al i hi
    rw [y]
    refine ⟨fun w hw => ⟨(y2 w hw).1.trans_le W.nodes, W.ready (y2 w hw).1 ▸ (y2 w hw).2⟩, fun u hu => ?_⟩
    obtain ⟨z1, z2, z3⟩ := y3 u hu
    unfold Told
    rw [W.shown z1]
    exact ⟨z1.trans_le W.publics.length_le, z2, z3.imp id fun ⟨s, hs, z⟩ => ⟨s, W.steps.subset hs, z⟩⟩
theorem rowPart_wider (W : Wider P Q) (hl : Lined P Q) (e : Q.numbers = P.numbers) (x : Linked P) (y : Rows P «name» t) (s : ℕ) :
    RowPart Q t s ↔ RowPart P t s := exists_congr fun i => and_congr_right fun hi => or_congr_left
  (partIn_wider W e x (hl.2 i (y.lines i hi).1) (fun w hw => ((y.lines i hi).2.2.2.1 w hw).1.1) s)
theorem Linked.wider (W : Wider P Q) (e : Q.ties = P.ties ∧ Q.numbers = P.numbers) (x : Linked P) : Linked Q := by
  unfold Linked sides at *
  rw [e.1, e.2]
  exact ⟨fun i hi w hw => (x.1 i hi w hw).trans_le W.nodes, fun y hy b hb => (x.2 y hy b hb).trans_le W.nodes⟩
theorem Added.level {a b commit B C} (x : Added P «name» a b commit t B C) {p : ℕ} (hp : p ∈ nats t.levels.val) :
    ∃ count round, Leveled P a p t.ring count round := by
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hp
  exact ⟨_, _, getElem!_pos (nats t.levels.val) l hl ▸ x.levels.2 l (by simpa [nats, x.levels.1] using hl)⟩
theorem Added.wires {a b commit B C} (x : Added P «name» a b commit t B C) : ∀ w ∈ wiresOf P t, a ≤ w.val ∧ w.val < P.nodes.val.length := by
  have bl {l Part} (y : Blinds P «name» a b t.ring l Part) {w} (hw : some w ∈ l) : a ≤ w.val ∧ w.val < P.nodes.val.length := by
    obtain ⟨s, hs, e⟩ := List.getElem_of_mem hw
    exact let z := (y.2.2 s hs).2 w e; ⟨z.2.2.1, z.1.1⟩
  intro w hw
  simp only [wiresOf, List.mem_append, List.mem_flatMap, List.mem_filterMap, id, exists_eq_right, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with (⟨p, hp, hw⟩ | ⟨y, hy, hw⟩) | hw | hw
  · obtain ⟨_, _, z⟩ := x.level hp
    exact z.2.2 w (List.mem_append.2 hw)
  · obtain ⟨_, -, -, -, -, -, z1, -, z2⟩ := x.lasts y hy
    rcases hw with rfl | rfl
    exacts [⟨z1.2.2.1, z1.1.1⟩, ⟨z2.2.2.1, z2.1.1⟩]
  exacts [bl x.rows hw, bl x.gap hw]
theorem wiresOf_wider (W : Wider P Q) {a b commit B C} (x : Added P «name» a b commit t B C) : wiresOf Q t = wiresOf P t := by
  unfold wiresOf
  rw [List.flatMap_congr fun p hp => by obtain ⟨_, _, z⟩ := x.level hp; rw [W.step z.1.1.1]]
theorem Pre.mono (W : Wider P Q) (hl : Lined P Q) (hs : Spares P Q) (e : Q.ties = P.ties ∧ Q.numbers = P.numbers)
    (hn : P.run = true → ∀ i ∈ k.tests.val.flatMap Slots.order, (line Q i).«name» = (line P i).«name»)
    (hw : P.run = false → Q.weighed = P.weighed) (x : Pre P k) : Pre Q k := by
  obtain ⟨r1, r2, r3, r4⟩ := x.ranges
  refine ⟨x.commit, x.rings, ⟨r1, r2.trans W.regions, r3.trans W.nodes, fun r a b => ?_⟩, fun w hw G i o => x.drawn w hw G i ?_,
    x.linked.wider W e, fun t ht => ?_⟩
  · rw [(W.parts (b.trans_le r2)).2.2.2.2.2.1]; exact r4 r a b
  · exact (W.op (hw.trans_le r3)).symm.trans o
  · obtain ⟨y1, y2, y3⟩ := x.tests t ht
    exact ⟨y1.mono W hl (fun r i hi => hn r i (List.mem_flatMap.2 ⟨t, ht, hi⟩)) hw,
      y2.wider W hs (rowPart_wider W hl e.2 x.linked y1) (gapPart_wider W e.1 x.linked _), wiresOf_wider W y2 ▸ y3⟩
theorem Pre.mark (x : Pre P k) (r : U64) : Pre P { k with rule := r } := { x with }
/-- The rules of Slots, in a ring C that takes the small lines. -/
theorem testOk_of {R T : Type} [CommRing R] (C : Field R T) (f : Framed P) (e : P.parties.wide = P.parties.preparers) (x : Rows P «name» t)
    {a b commit B D} (y : Added P «name» a b commit t B D) (h1 : t.ring = C.whole) (h2 : packOf t.ring = C.pack)
    (h3 : ∀ i ∈ nats t.small.val, C.narrow (line P i).ring) : Slots.TestOk C P t := by
  have p : preparers P < 2 ^ P.terms.n.val := Nat.left_le_or.trans_lt f.parties.1
  have bl {l Part} (y : Blinds P «name» a b t.ring l Part) : (l = [] ∨ l.length = P.terms.slots.val) ∧ ∀ a, some a ∈ l → IsWire P a.val C.whole 1 :=
    ⟨y.2.1, fun w hw => let ⟨s, hs, e⟩ := List.getElem_of_mem hw; h1 ▸ ((y.2.2 s hs).2 w e).1⟩
  refine ⟨⟨f.terms, p, e ▸ p, fun w hw => ⟨(f.nodes w hw).2.1, (f.nodes w hw).2.2.1⟩⟩, h1,
    fun i hi => ⟨(x.lines i (List.mem_append_left _ hi)).1, h3 i hi, (x.small i hi).2.1⟩,
    fun i hi => ⟨(x.lines i (List.mem_append_right _ hi)).1, h1 ▸ x.whole i hi⟩, fun i hi => (x.lines i hi).2, x.size, h1 ▸ x.counts,
    ⟨y.levels.1, fun l hl => ?_⟩, ⟨x.lasts.1, x.lasts.2.1, x.lasts.2.2, fun z hz => ?_⟩, fun z hz => ?_, List.forall_mem_cons.2 ⟨bl y.rows, List.forall_mem_singleton.2 (bl y.gap)⟩⟩
  · obtain ⟨⟨⟨z1, z2, z3, z4⟩, -⟩, -⟩ := y.levels.2 l hl
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, s1, -, -, -, -, s2⟩ := f.steps _ z1
    simp only [z2] at s2
    obtain ⟨⟨_, o, _, -, s2, -⟩, -⟩ := s2
    exact ⟨z1, o, s2, h1 ▸ z3 ▸ z4 ▸ s1 o s2⟩
  · obtain ⟨_, -, -, ⟨⟨z1, z2, z3, z4⟩, -⟩, -, z5, z6, -, z7⟩ := y.lasts z hz
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, s1, -, -, -, s2⟩ := f.steps _ z1
    simp only [z2] at s2
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 s2.1.2.2
    exact ⟨z5, h1 ▸ z6.1, h1 ▸ z7.1, z1, u, hu, h1 ▸ z3 ▸ z4 ▸ (s1 u hu).1⟩
  · have := x.ends z hz
    rw [h2] at this
    exact this
theorem Pre.done (x : Pre P k) (f : Framed P) (e : P.parties.wide = P.parties.preparers) (hr : ∀ y ∈ P.nodes.val, FirmRing (firmBits P) y.ring)
    (hu : ∀ G ∈ P.regions.val, if P.run then G.stream = .RunMask ∨ G.stream = .RunBlind else plainUse G.stream = G.stream)
    (hc : k.commit.val < rounds P) : TallyOk P k := by
  have stream {r u} (h : r < P.regions.val.length) (e : plainUse (region P r).stream = u) :
      (u = .Mask → (region P r).stream = if P.run then .RunMask else .Mask) ∧ (u = .Blind → (region P r).stream = if P.run then .RunBlind else .Blind) := by
    have := hu _ (Full.mem_get h)
    change if P.run then (region P r).stream = _ ∨ (region P r).stream = _ else plainUse (region P r).stream = (region P r).stream at this
    split at this <;> rename_i o <;> simp only [o, if_true, if_false, Bool.false_eq_true]
    · rcases this with z | z <;> rw [z] at e ⊢ <;> subst e <;> simp [plainUse]
    · rw [← this, e]; exact ⟨id, id⟩
  have blind {ring s} {w : Wire} (y : Drew P k.«name» k.wires.1.val k.regions.1.val ring .Blind s w.val) (lt : w.val < k.wires.2.val) :
      IsBlind P k w s := by
    obtain ⟨-, y1, -, G, i, y2, y3, y4, y5, y6⟩ := y
    exact ⟨y1, G, i, y2, y3, x.drawn _ lt G i y2, (stream y4 y5).2 rfl, congrArg (·.val) y6⟩
  have bits {t n} (ht : t ∈ k.tests.val) (z : t.ring = .L n) : n = word (firmBits P) ∧ 1 ≤ firmBits P := by
    obtain ⟨y1, y2, -⟩ := x.tests t ht
    have g : t.gap.val = [] := y2.gap.1.2 fun s ⟨i, hi, _⟩ => by have := hi.2; rw [z, gapRing] at this; split at this <;> cases this
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (y1.order.2.2.resolve_right (not_not.2 g))
    have p : RowPart P t ((line P i).slot.elim 0 (·.val)) := ⟨i, hi, .inl (.inl rfl)⟩
    have lt : (line P i).slot.elim 0 (·.val) < t.rows.val.length := by
      rw [y2.rows.2.1.resolve_left fun o => y2.rows.1.1 o _ p]
      have := (y1.lines i hi).2.2.2.2
      split at this <;> rename_i o <;> rw [o]
      exacts [this.1, f.terms.2.2.2.2.1]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((y2.rows.2.2 _ lt).1.2 p)
    have iw := ((y2.rows.2.2 _ lt).2 w hw).1
    have := hr _ (Full.mem_get iw.1)
    rw [show P.nodes.val[w.val]!.ring = .L n from iw.2.1.trans z] at this
    simp only [FirmRing, PlainRing, ShortRing, reduceCtorEq, or_self, false_and, false_or, program.Ring.L.injEq] at this
    obtain ⟨_, a, rfl, b⟩ := this
    exact ⟨Build.word_eq b, b ▸ a⟩
  obtain ⟨ne, n, sub⟩ := x.rings
  refine ⟨⟨x.commit, hc⟩, ⟨ne, ?_⟩, x.ranges, fun t ht => ?_⟩
  · by_cases o : .L n ∈ k.tests.val.map (·.ring)
    · obtain ⟨t, ht, z⟩ := List.mem_map.1 o
      exact (bits ht z).1 ▸ sub
    · rcases List.sublist_append_iff.1 (show List.Sublist _ (([.K, .F, .P26] : List Ring) ++ [.L n]) from sub) with ⟨l, r, z1, z2, z3⟩
      rcases List.sublist_singleton.1 z3 with rfl | rfl
      · rw [z1, List.append_nil]; exact z2.trans (List.sublist_append_left _ [_])
      · exact absurd (z1 ▸ by simp) o
  obtain ⟨y1, y2, y3⟩ := x.tests t ht
  have on {l Part} (y : Blinds P k.«name» k.wires.1.val k.regions.1.val t.ring l Part) (m : ∀ w, some w ∈ l → some w ∈ t.rows.val ++ t.gap.val) :
      BlindsOn P k l Part := ⟨y.1, fun s hs => ⟨(y.2.2 s hs).1, fun w hw => blind ((y.2.2 s hs).2 w hw) (y3 w (List.mem_append_right _
        (List.mem_filterMap.2 ⟨_, m w (hw ▸ List.getElem_mem hs), rfl⟩)))⟩⟩
  refine ⟨?_, ⟨y2.weighed, y1.batch⟩, ⟨y1.order.1, y1.order.2.1⟩, fun i hi => let z := y1.stand i hi
    ⟨z.1, fun w hw => (z.2.1 w hw).2, fun u hu => (z.2.2 u hu).2⟩, fun l hl => ⟨e ▸ (y2.levels.2 l hl).1, (y2.levels.2 l hl).2.1⟩, fun a ha => ?_,
    ⟨on y2.rows fun _ => List.mem_append_left _, on y2.gap fun _ => List.mem_append_right _, y1.order.2.2⟩, y1.flat,
    fun w hw => ⟨(y2.wires w hw).1, y3 w hw⟩⟩
  · have m := sub.subset (List.mem_map_of_mem ht)
    have s (i) (hi : i ∈ nats t.small.val) := (y1.small i hi).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m | m
    · exact .inl (testOk_of _ f e y1 y2 m (m ▸ rfl) (m ▸ s :))
    · exact .inr (.inl (testOk_of _ f e y1 y2 m (m ▸ rfl) (m ▸ s :)))
    · exact .inr (.inr (.inl (testOk_of _ f e y1 y2 m (m ▸ rfl) (m ▸ s :))))
    · obtain ⟨rfl, b⟩ := bits ht m
      refine .inr (.inr (.inr ⟨b, testOk_of _ f e y1 y2 m (m ▸ rfl) fun i hi => ?_⟩))
      obtain ⟨j, z⟩ : Binary (line P i).ring := (m ▸ s i hi :)
      obtain ⟨w, lt, o⟩ := (y1.small i hi).2.2
      have := hr _ (Full.mem_get lt)
      rw [show P.nodes.val[w]!.ring = .Z j from o.trans z] at this
      simp only [FirmRing, PlainRing, ShortRing, reduceCtorEq, or_self, false_and, false_or, or_false, program.Ring.Z.injEq] at this
      obtain ⟨_, a, rfl, b⟩ := this
      exact ⟨_, z, a, b⟩
  · obtain ⟨r, z1, z2, z3, rfl, -, ⟨-, z4, -, G, i, z5, -, z6, z7, -⟩, z8, z9⟩ := y2.lasts a ha
    exact ⟨z3, z1, z2, UScalar.eq_of_val_eq z4, ⟨G, i, .inl z5, (stream z6 z7).1 rfl⟩, z8,
      blind z9 (y3 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩))))⟩

end Refine.SeedEngineFirm.Builder
