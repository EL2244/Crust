import Refine.SeedEngineFirm.Proof.BuiltRules.Calls
/-! # The places and blinds of a check -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Tidy
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec snoc need told bare addNode addShown addStep Makes word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Unturned plainUse gives mem_get get_left get_right prefix_get addRow addNodes drawnIn apart maskedIn maskedStep toldStep
  mem_vec lone slotOf)
open Honest (checkPlaces)
variable {c d e : Program} {m n : ℕ} {ring : Ring}

/-- The place of a level, from number a on, whose mask lies in slot 0. -/
def Level (a : ℕ) (P : Plan) (p : ℕ) : Prop := (a ≤ p ∧ p < P.steps.val.length) ∧ ∀ w ∈ (step P p).mask, At P 0#usize w.val
/-- The blind w draws the first piece of region f or of a copy of it. -/
def Piece (f : ℕ) (P : Plan) (w : Wire) : Prop := w.val < P.nodes.val.length ∧ ∃ G, (node P w.val).op = .Drawn G 0#usize ∧ f ≤ G.val ∧
  G.val < P.regions.val.length ∧ Blind (region P G.val) ∧ (G.val = f ∨ ∃ i ∈ (region P G.val).copy, i.val = f) ∧
  region P G.val = { region P f with slot := (region P G.val).slot, copy := (region P G.val).copy }
def Pieces (P : Plan) (l : List (Option Wire)) : Prop := ∃ f, ∀ w, some w ∈ l → Piece f P w
/-- The places of a test have numbers from a on. -/
def TestAt (a : ℕ) (P : Plan) (t : Test) : Prop := (∀ p ∈ t.levels.val, Level a P p.val) ∧
  (∀ x ∈ t.lasts.val, a ≤ x.place.val ∧ x.place.val < P.steps.val.length) ∧ Pieces P t.rows.val ∧ Pieces P t.gap.val
theorem Level.up {a p} (x : Level a d.plan p) (u : Up d e) : Level a e.plan p :=
  ⟨⟨x.1.1, x.1.2.trans_le u.steps.length_le⟩, fun w hw => (x.2 w (u.step x.1.2 ▸ hw)).up u⟩
theorem Piece.up {f w} (x : Piece f d.plan w) (u : Up d e) (ok : e.refused = false) : Piece f e.plan w := by
  obtain ⟨x1, G, x2, x3, x4, x5, x6, x7⟩ := x
  have y := u.regions.2 ok _ x4 x5
  have z := u.regions.2 ok f (by omega) (by rw [x7] at x5; exact x5)
  exact ⟨x1.trans_le u.nodes.1, G, (u.nodes.2 _ x1).1.trans x2, x3, x4.trans_le u.regions.1, y ▸ x5, y ▸ x6, by rw [y, z]; exact x7⟩
theorem Pieces.up {l} (x : Pieces d.plan l) (u : Up d e) (ok : e.refused = false) : Pieces e.plan l :=
  let ⟨f, y⟩ := x; ⟨f, fun w hw => (y w hw).up u ok⟩
theorem TestAt.up {a t} (x : TestAt a d.plan t) (u : Up d e) (ok : e.refused = false) : TestAt a e.plan t :=
  ⟨fun p hp => (x.1 p hp).up u, fun p hp => ⟨(x.2.1 p hp).1, (x.2.1 p hp).2.trans_le u.steps.length_le⟩, x.2.2.1.up u ok, x.2.2.2.up u ok⟩
theorem TestAt.places {a P} {k : Tallied} (x : ∀ t ∈ k.tests.val, TestAt a P t) : ∀ p ∈ checkPlaces k, a ≤ p ∧ p < P.steps.val.length := fun p hp => by
  obtain ⟨t, ht, hp⟩ := List.mem_flatMap.1 hp
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exacts [((x t ht).1 q hq).1, (x t ht).2.1 q hq]
theorem slot_zero (h : d.slot = 0#usize) (r : Ring) : slotOf d r = 0#usize := by unfold slotOf; split; exacts [rfl, h]

theorem neat_level (u : Few d m) (h : d.slot = 0#usize) (hm : m + 200 < 2 ^ 32) (U b r) : let x := Full.level ring U b r d
    Neat d x.2 (m + 200) [] ∧ x.2.slot = 0#usize ∧ Level d.plan.steps.val.length x.2.plan x.1.val := by
  obtain ⟨a1, a2, -, a3⟩ := (Neat.refl u).maskedIn (bare (word r) .Kept ring (word (2 * b - 2)) U) .All 0#u32 0#u32 (copies_zero _)
    (fun _ => ⟨formAt_none rfl, nofun⟩) hm
  have := u.1; have := u.2.1
  have v : (Full.level ring U b r d).1.val = d.plan.steps.val.length := word_val (by omega)
  refine ⟨a1, h, ?_⟩
  rw [v]
  change Level _ (maskedIn ..).2.plan _
  unfold Level At step node
  rw [a2, a3, Build.getElem!_snoc]
  refine ⟨by simp, ?_⟩
  rintro _ ⟨⟩
  rw [word_val (by omega), List.append_assoc]
  exact ⟨by simp [Full.drawnNodes_length], (congrArg Node.slot (get_right _ _ 0)).trans (slot_zero h _)⟩
theorem neat_last (u : Few d m) (hm : m + 240 < 2 ^ 32) (r s) : let x := last ring r s d
    Neat d x.2 (m + 240) [] ∧ x.2.slot = d.slot ∧ d.plan.steps.val.length ≤ x.1.place.val ∧ x.1.place.val < x.2.plan.steps.val.length := by
  have a := (Neat.refl u).apart (.inr (.inl rfl)) ring 1#usize (word s) none (by omega)
  obtain ⟨b1, b2⟩ := a.told { bare (word r) .Open ring 1#usize d.plan.parties.narrow with slot := word s } ⟨rfl, rfl, vec_nil⟩
    (fun _ => formAt_none rfl) (by omega)
  have := u.2.1
  have v : (last ring r s d).1.place.val = d.plan.steps.val.length := word_val (n := d.plan.steps.val.length) (by omega)
  refine ⟨b1.apart (.inr (.inr rfl)) ring 1#usize (word s) none (by omega), rfl, v.ge, v.trans_lt ?_⟩
  exact lt_of_lt_of_eq (by simp; rfl) (congrArg List.length b2).symm
theorem neat_blinds (u : Few d m) (hs : d.plan.terms.slots.val ≤ 16) (hm : m + 1280 < 2 ^ 32) (Part) : let x := blinds ring Part d
    Neat d x.2 (m + 1280) [] ∧ x.2.slot = d.slot ∧ (x.2.refused = false → Pieces x.2.plan (vec x.1).val) := by
  rw [blinds_eq]
  have l : (List.range (if ∃ s, Part s then d.plan.terms.slots.val else 0)).length ≤ 16 := by rw [List.length_range]; split <;> omega
  generalize List.range (if ∃ s, Part s then d.plan.terms.slots.val else 0) = z at *
  have := u.2.2.2.2
  generalize hf : d.plan.regions.val.length = f at *
  have wf : (word f).val = f := word_val (by omega)
  obtain ⟨y1, y2, y3⟩ := neat_mapM (c := d) (blindAt ring Part f) 80 (fun e => e.slot = d.slot ∧ f ≤ e.plan.regions.val.length ∧
    (f < e.plan.regions.val.length → region e.plan f = Full.apartRegion e .Blind ring 1#usize (region e.plan f).slot none))
    (fun y e => ∀ w ∈ y, Piece f e.plan w) (fun _ _ _ a ok x w hw => (x w hw).up a ok) z d m (.refl d) u ⟨rfl, hf.ge, fun x => by omega⟩ (by omega)
    fun i _ e k _ v j hk => by
      unfold blindAt
      split
      swap
      · exact ⟨(Neat.refl v).mono (by omega), j, fun _ => nofun⟩
      have := v.1; have := v.2.2.2.2
      generalize hc : (if f < e.plan.regions.val.length then some (word f) else none) = copy
      have er : (apart .Blind ring 1#usize (word i) copy e).2.plan.regions.val = e.plan.regions.val ++ [Full.apartRegion e .Blind ring 1#usize (word i) copy] :=
        snoc_val _ (by omega)
      have en : (apart .Blind ring 1#usize (word i) copy e).2.plan.nodes.val = e.plan.nodes.val ++ [Full.apartNode e ring 1#usize (word i)] :=
        snoc_val (v := e.plan.nodes) _ (by omega)
      have first : region (apart .Blind ring 1#usize (word i) copy e).2.plan f =
          Full.apartRegion e .Blind ring 1#usize (region (apart .Blind ring 1#usize (word i) copy e).2.plan f).slot none := by
        unfold region
        rw [er]
        by_cases o : f < e.plan.regions.val.length
        · rw [get_left _ o]; exact j.2.2 o
        · obtain rfl : f = e.plan.regions.val.length := by omega
          rw [Build.getElem!_snoc, ← hc, if_neg o]; rfl
      have new : region (apart .Blind ring 1#usize (word i) copy e).2.plan (word e.plan.regions.val.length).val =
          Full.apartRegion e .Blind ring 1#usize (word i) copy := by unfold region; rw [er, word_val (by omega), Build.getElem!_snoc]
      refine ⟨(Neat.refl v).apart (.inr (.inr rfl)) _ _ _ _ hk, ⟨j.1, by rw [er]; simp; omega, fun _ => first⟩, fun _ => ?_⟩
      rintro _ ⟨⟩
      have wv : (apart .Blind ring 1#usize (word i) copy e).1.val = e.plan.nodes.val.length := word_val (n := e.plan.nodes.val.length) (by omega)
      have wr : (word e.plan.regions.val.length).val = _ := word_val (by omega)
      refine ⟨by rw [wv, en]; simp, word e.plan.regions.val.length, by unfold node; rw [wv, en, Build.getElem!_snoc]; rfl, wr.symm ▸ j.2.1,
        by rw [wr, er]; simp, by rw [new]; rfl, ?_, by rw [new, first]; rfl⟩
      rw [new, wr, ← hc]
      split
      exacts [.inr ⟨_, rfl, wf⟩, .inl (by omega)]
  exact ⟨y1.mono (by omega), y2.1, fun ok => ⟨f, fun w hw => y3 ok _ (mem_vec hw) w rfl⟩⟩
theorem neat_test (u : Few d m) (h : d.slot = 0#usize) {P lines after all R} (hs : d.plan.terms.slots.val ≤ 16 ∧ P.terms.slots.val ≤ 16)
    (hl : (counts P lines after all R).length ≤ 33) (hm : m + 20000 < 2 ^ 32) : let x := test P lines after all R d
    Neat d x.2 (m + 20000) [] ∧ x.2.slot = 0#usize ∧ (x.2.refused = false → TestAt d.plan.steps.val.length x.2.plan x.1) := by
  unfold test Full.levels
  dsimp only
  generalize counts P lines after all R = l at *
  generalize (if P.run then _ else after) = w
  obtain ⟨a1, a2, a3⟩ := neat_mapM (c := d) (fun b : ℕ × ℕ => Full.level R.2.1 P.parties.wide b.1 (w + 1 + b.2)) 200 (·.slot = 0#usize)
    (fun p e => Level d.plan.steps.val.length e.plan p.val) (fun _ _ _ a _ x => x.up a) l.zipIdx d m (.refl d) u h (by simp; omega)
    fun _ _ e k s v j hk => let ⟨x1, x2, x3⟩ := neat_level v j hk ..; ⟨x1, x2, fun _ => ⟨⟨s.steps.length_le.trans x3.1.1, x3.1.2⟩, x3.2⟩⟩
  rw [List.length_zipIdx] at a1
  generalize l.zipIdx.mapM (m := Makes) _ d = x at *
  generalize hF : (List.range P.terms.slots.val).filter _ = F
  have f1 : F.length ≤ 16 := hF ▸ (List.length_filter_le ..).trans (by simpa using hs.2)
  obtain ⟨b1, b2, b3⟩ := neat_mapM (c := d) (last R.2.1 (openRound P lines after all)) 240 (·.slot = 0#usize)
    (fun y e => d.plan.steps.val.length ≤ y.place.val ∧ y.place.val < e.plan.steps.val.length)
    (fun _ _ _ a _ x => ⟨x.1, x.2.trans_le a.steps.length_le⟩) F x.2 _ a1.up a1.few a2 (by omega)
    fun _ _ e k s v j hk => let ⟨x1, x2, x3, x4⟩ := neat_last v hk ..; ⟨x1, x2.trans j, fun _ => ⟨s.steps.length_le.trans x3, x4⟩⟩
  generalize F.mapM (m := Makes) _ x.2 = y at *
  have s2 := a1.then b1
  generalize (fun s => (∃ i ∈ linesOf P lines R, PartIn P (line P i) s) ∨ s = 0 ∧ l ≠ []) = B
  obtain ⟨c1, c2, c3⟩ := neat_blinds (ring := R.2.1) s2.few (s2.up.run.2.1 ▸ hs.1) (by omega) B
  generalize blinds R.2.1 B y.2 = z at *
  obtain ⟨d1, d2, d3⟩ := neat_blinds (ring := R.2.1) c1.few ((s2.then c1).up.run.2.1 ▸ hs.1) (by omega) (GapPart P R.2.1)
  generalize blinds R.2.1 (GapPart P R.2.1) z.2 = v at *
  refine ⟨((s2.then c1).then d1).mono (by omega), d2.trans (c2.trans b2), fun ok => ?_⟩
  have k3 := d1.up.refused ok
  have k2 := c1.up.refused k3
  exact ⟨fun p hp => (a3 (b1.up.refused k2) p (mem_vec hp)).up ((b1.then c1).then d1).up, fun p hp => let q := b3 k2 p (mem_vec hp)
    ⟨q.1, q.2.trans_le (c1.then d1).up.steps.length_le⟩, (c3 k3).up d1.up ok, d3 ok⟩
/-- A check with levels folds. -/
theorem test_folds {P lines after all R} (h : (test P lines after all R d).1.blocks.val ≠ []) : P.parties.folds := by
  have : counts P lines after all R ≠ [] := fun e => h (by simp [test, e])
  have : eights P lines R ≠ [] := by unfold counts at this; split at this; exacts [‹Single ..›.2.2, this]
  unfold eights at this
  dsimp only at this
  split at this
  exacts [‹_ ∧ _›.1, absurd rfl this]
theorem mapM_mem {α β : Type} (f : α → Makes β) : ∀ (l : List α) (c : Program), ∀ y ∈ (l.mapM (m := Makes) f c).1, ∃ x d, y = (f x d).1
  | [], _, _, h => nomatch h
  | x :: l, c, y, h => by
    rw [Full.mapM_cons'] at h
    exact (List.mem_cons.1 h).elim (⟨x, c, ·⟩) (mapM_mem f l _ y)
/-- **The check** adds places, wires and one tally. -/
theorem neat_tallied (h : Firm c n) {lines : List ℕ} (hl : lines.Nodup ∧ ∀ i ∈ lines, i < c.plan.lines.val.length) {after : ℕ}
    (hs : n + after + 2 ^ 19 < 2 ^ 32 - 2 ^ 22) : let d := (tallied lines after c).2
    Neat c d (n + 80000) [] ∧ ∃ k, tallies d.plan = tallies c.plan ++ [k] ∧ (∀ t ∈ k.tests.val, t.blocks.val ≠ [] → c.plan.parties.folds) ∧
      (d.refused = false → ∀ t ∈ k.tests.val, TestAt c.plan.steps.val.length d.plan t) := by
  have A : Aside _ (tests c lines after).2 := (tests_moves h hl hs (.refl _)).aside
  have sl := h.slots_le.1
  have len : (taking c.plan lines (rings c)).length ≤ 4 := taking_length
  have b : Neat c (before c lines after) n [] := ((Neat.refl (few_of h)).same (e := { c with slot := 0#usize })).need _
  obtain ⟨a1, -, a3⟩ := neat_mapM (c := c) (test c.plan lines after (rings c)) 20000 (·.slot = 0#usize)
    (fun t e => TestAt c.plan.steps.val.length e.plan t) (fun _ _ _ a ok x => x.up a ok) (taking c.plan lines (rings c)) _ n b.up b.few rfl (by omega)
    fun R hR e k s v j hk => by
      obtain ⟨x1, x2, x3⟩ := neat_test v j ⟨s.run.2.1 ▸ sl, sl⟩ (Sized.counts_small h hl (taking_sub.subset hR) ..).1 hk
      have := s.steps.length_le
      exact ⟨x1, x2, fun ok => let ⟨y1, y2, y3⟩ := x3 ok; ⟨fun p hp => ⟨⟨this.trans (y1 p hp).1.1, (y1 p hp).1.2⟩, (y1 p hp).2⟩,
        fun p hp => ⟨this.trans (y2 p hp).1, (y2 p hp).2⟩, y3⟩⟩
  change Neat _ (tests c lines after).2 _ _ at a1
  change (tests c lines after).2.refused = false → ∀ t ∈ (tests c lines after).1, TestAt _ (tests c lines after).2.plan t at a3
  obtain ⟨F, eF⟩ := firm_some h
  have l := (h.extra F eF).lengths.1
  rw [tallied_eq]
  refine ⟨(((b.then a1).same (e := { (tests c lines after).2 with slot := c.slot })).onFirm _).mono (by omega), newTally c lines after, ?_,
    fun t ht => ?_, fun ok t ht => a3 ok t (mem_vec ht)⟩
  · simp [tallies, onFirm, show (tests c lines after).2.plan.firm = some F from A.firm.1.trans eF, eF, snoc_val (v := F.tallies) _ (by omega)]
  · obtain ⟨R, e, rfl⟩ := mapM_mem _ _ _ t (mem_vec ht)
    exact test_folds

end Refine.SeedEngineFirm.Builder.Tidy
