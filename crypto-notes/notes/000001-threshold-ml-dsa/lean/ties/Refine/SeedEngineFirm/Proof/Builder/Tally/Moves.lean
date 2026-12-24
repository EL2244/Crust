import Refine.SeedEngineFirm.Proof.Builder.Tally.Defs
/-! # Levels, places of Open and blinds of a check of a firm program -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec bare told Makes word_val vec_nil)
open Full (Firm Core Marks Appends Newer Wider Checks apart level levels apartRegion spent room)
variable {c d : Program} {m a top : ℕ} {A : Ring → Prop} {ring : Ring}
theorem Drew.lower {P : Plan} {«name» a b a' b' u s w} (x : Drew P «name» a b ring u s w) (h1 : a' ≤ a) (h2 : b' ≤ b) : Drew P «name» a' b' ring u s w :=
  let ⟨x1, x2, x3, G, i, x4, x5, x6⟩ := x; ⟨x1, x2, h1.trans x3, G, i, x4, h2.trans x5, x6⟩
theorem level_moves (h : Firm d m) (hw : Checks ring) (hA : A ring) {b round : ℕ} (hb : b ≤ 8) (h1 : round ≤ m) (h2 : round ≤ top)
    (hs : m + 3620 < 2 ^ 32 - 2 ^ 22) : let x := level ring d.plan.parties.wide b round d
    Moves A a top d x.2 (m + 3620) ∧ Leveled x.2.plan d.plan.nodes.val.length x.1.val ring (2 * b - 2) round := by
  have g := fun (g : d.refused = false → Core d) => Full.level_stage (top := top) h g hs hw
    (by have := Full.room_wire hw.wire.1 14; omega) d.plan.parties.wide hb h1 h2
  have r := Full.room_wire hw.wire.1 14
  have f := (h.level hs hw.wire.1 d.plan.parties.wide (b := b) (round := round) hb (by omega) (by omega)).1
  have e1 : (word (2 * b - 2)).val = 2 * b - 2 := word_val (by omega)
  have e2 : (word round).val = round := word_val (by omega)
  have r' := Full.room_mono ring (show (word (2 * b - 2)).val ≤ 14 by omega)
  have rm := h.room
  intro x
  have x2 : x.2 = (Full.maskedIn (bare (word round) .Kept ring (word (2 * b - 2)) d.plan.parties.wide) .All 0#u32 0#u32 d).2 := rfl
  have x1 : x.1.val = d.plan.steps.val.length := word_val (by omega)
  replace g : (d.refused = false → Core d) → x.2.refused = false → Core x.2 := fun y => (g y).1.core
  replace f : Firm x.2 (m + 3620) := f
  rw [x1]
  rw [x2] at *
  generalize hy : bare (word round) .Kept ring (word (2 * b - 2)) d.plan.parties.wide = y at *
  have y1 : y.ring = ring ∧ y.count = word (2 * b - 2) := hy ▸ ⟨rfl, rfl⟩
  have hm : m + room y.ring y.count.val < 2 ^ 32 := by rw [y1.1, y1.2]; omega
  obtain ⟨ap, -, er, -⟩ := Full.maskedIn_appends h y .All 0#u32 0#u32 hm
  obtain ⟨-, -, -, len, reg⟩ := Full.drawnIn_appends h .Mask .All y.ring y.count 0#u32 false hm
  obtain ⟨-, two, -, get⟩ := Full.found_facts h .Mask .All y.ring 0#u32
  obtain ⟨-, -, m3⟩ := Full.maskedStep_lists h y 0#u32
  have ln := (Full.masked_nodes h y .All 0#u32 0#u32 hm (i := 0) (by omega)).1
  have mk := ((Marks.refl h.under).maskedIn y .All 0#u32 0#u32 (by omega) fun G hG => by have := h.region_len hG; omega).1.firm f
  have st : step _ d.plan.steps.val.length = Full.maskedStep d y 0#u32 := ap.step_new 0
  rw [Full.listed_zero] at two get m3 ln
  refine ⟨⟨f, mk, ⟨_, _, _, ap, Full.newer_masked h _ _ (hy ▸ rfl), fun s hs => ?_, fun z hz => ?_⟩, fun k => g fun _ => k, fun i h3 h4 j hj => ?_⟩,
    ⟨⟨by rw [ap.lengths.2.2.1]; simp, ?_⟩, ?_⟩, ?_⟩
  · rw [List.mem_singleton.1 hs]
    subst hy
    exact ⟨⟨rfl, e2.trans_le h2⟩, hA, .inl ⟨rfl, rfl⟩, m3, vec_nil, rfl, rfl, rfl, rfl⟩
  · simp only [Full.drawnNodes, Full.shownNodes, Full.slotsOf_zero, List.mapIdx_cons, List.mapIdx_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    exacts [⟨y1.1 ▸ hA, rfl, .inr ⟨_, _, rfl⟩⟩, ⟨y1.1 ▸ hA, rfl, .inl rfl⟩]
  · unfold region at hj reg
    rw [er] at h4 hj
    rw [(reg i (by omega)).1, show i = Full.spot d .Mask .All y.ring 0#u32 + 0 by simp at two; omega,
      (get 0 (by omega)).2 (by simp at two; omega)] at hj
    cases hj
  all_goals rw [st]; subst hy
  · exact ⟨rfl, rfl, e1⟩
  · exact ⟨rfl, rfl, rfl⟩
  · refine ⟨e2, fun w hw => ?_⟩
    simp only [Full.maskedStep, Full.listed_zero, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl <;> rw [word_val (by simp; omega), ln] <;> simp
theorem levels_moves (s : Moves A a top c d m) (hw : Checks ring) (hA : A ring) {l : List ℕ} {w : ℕ} (hb : ∀ b ∈ l, b ≤ 8)
    (h1 : w + l.length ≤ m) (h2 : l ≠ [] → w + l.length ≤ top) (hs : m + 3620 * l.length < 2 ^ 32 - 2 ^ 22) :
    let x := levels ring c.plan.parties.wide l w d
    Moves A a top d x.2 (m + 3620 * l.length) ∧ (Core d → x.2.refused = false → List.Forall₂
      (fun b p => Leveled x.2.plan c.plan.nodes.val.length p.val ring (2 * b.1 - 2) (w + 1 + b.2)) l.zipIdx x.1) := by
  have y := mapM_moves (A := A) (a := a) (top := top) (c := c) (fun b : ℕ × ℕ => level ring c.plan.parties.wide b.1 (w + 1 + b.2)) 3620
    (fun _ => True) (fun b p P => Leveled P c.plan.nodes.val.length p.val ring (2 * b.1 - 2) (w + 1 + b.2))
    (fun _ _ _ _ _ k x => x.wider k.wider) l.zipIdx d m s trivial (by rwa [List.length_zipIdx]) fun b hb' e k hk s' _ hs' => by
      have := List.mem_zipIdx hb'
      have := h2 (by rintro rfl; simp at hb')
      obtain ⟨x1, x2⟩ := level_moves (a := a) (top := top) s'.firm hw hA (hb _ (List.fst_mem_of_mem_zipIdx hb')) (round := w + 1 + b.2)
        (by omega) (by omega) hs'
      rw [s'.wider.parties] at x1 x2
      exact ⟨x1, trivial, fun _ _ => ⟨x2.1, x2.2.1, fun v hv => ⟨s'.wider.nodes.trans (x2.2.2 v hv).1, (x2.2.2 v hv).2⟩⟩⟩
  rw [List.length_zipIdx] at y
  exact ⟨y.1, y.2.2⟩
theorem apart_moves (h : Firm d m) (hw : Checks ring) (hA : A ring) {u : Use} (hu : u = .Mask ∨ u = .Blind) {s : ℕ}
    (h1 : s < d.plan.terms.slots.val) {copy : Option Usize} (h2 : ∀ i ∈ copy, a ≤ i.val ∧ i.val < d.plan.regions.val.length ∧ u = .Blind ∧
      region d.plan i.val = apartRegion d u ring 1#usize (region d.plan i.val).slot none) (hs : m + 258 < 2 ^ 32 - 2 ^ 22) :
    let x := apart u ring 1#usize (word s) copy d
    Moves A a top d x.2 (m + 258) ∧ Drew x.2.plan d.«name».1 d.plan.nodes.val.length d.plan.regions.val.length ring u s x.1.val := by
  have r : room ring (1#usize).val ≤ 256 := Full.room_wire hw.wire.1 1
  have sl := h.slots_le.1
  have rm := h.room
  have ws : (word s).val = s := word_val (by omega)
  have f := h.apart (m := m + 258) hs u hw.wire.1 (count := 1#usize) (slot := word s) (copy := copy) (by omega) (by simp) (by omega)
    fun i hi => (h2 i hi).2.1
  obtain ⟨ap, e1, e2, -⟩ := Full.apart_appends h u ring 1#usize (word s) copy
  have mk := ((Marks.refl h.under).apart (.inr hu) ring 1#usize (word s) copy (by omega)).firm f
  intro x
  have new : region x.2.plan d.plan.regions.val.length = apartRegion d u ring 1#usize (word s) copy := by
    unfold region; rw [e2]; exact Full.get_right _ _ 0
  have wr : (word d.plan.regions.val.length).val = _ := word_val (by omega)
  have lr : x.2.plan.regions.val.length = d.plan.regions.val.length + 1 := by rw [e2]; simp
  have nd : node x.2.plan x.1.val = Full.apartNode d ring 1#usize (word s) := by rw [e1]; exact ap.node_new 0
  refine ⟨⟨f, mk, ⟨_, _, _, ap, Full.newer_nil d, by simp, fun z hz => List.mem_singleton.1 hz ▸ ⟨hA, rfl, .inr ⟨_, _, rfl⟩⟩⟩, fun g ok => ?_,
    fun i h3 h4 j hj => ?_⟩, ⟨by rw [e1, ap.lengths.1]; simp, by rw [nd]; rfl, by rw [nd]; rfl⟩, by rw [nd]; exact ws, e1.ge, _, _,
    by rw [nd]; rfl, wr.ge, by omega, by rw [wr, new]; rcases hu with rfl | rfl <;> rfl, by rw [wr, new]; rfl⟩
  · refine (g.apart h u hw.wire.1 1#usize (word s) copy (by omega) (by unfold cap; simp) (by omega)
      (fun i hi => ⟨(h2 i hi).2.1, by rw [(h2 i hi).2.2.2]; rfl⟩) ok fun i hi => ⟨?_, fun _ => (h2 i hi).2.2.2⟩).1
    rw [(h2 i hi).2.2.1]; nofun
  · obtain rfl : i = d.plan.regions.val.length := by omega
    rw [new] at hj
    exact (h2 j hj).1
theorem last_moves (h : Firm d m) (hw : Checks ring) (hA : A ring) {round s : ℕ} (h1 : s < d.plan.terms.slots.val) (h2 : round ≤ m)
    (h3 : round ≤ top) (hs : m + 520 < 2 ^ 32 - 2 ^ 22) : let x := last ring round s d
    Moves A a top d x.2 (m + 520) ∧ x.1.slot.val = s ∧
      (Core d → Opens x.2.plan d.«name».1 d.plan.nodes.val.length d.plan.regions.val.length ring round x.1) := by
  obtain ⟨a1, q1⟩ := apart_moves (a := a) (top := top) h hw hA (.inl rfl) h1 (copy := none) nofun (by omega)
  have ap := (Full.apart_appends h .Mask ring 1#usize (word s) none).1
  have sl := h.slots_le.1
  have ws : (word s).val = s := word_val (by omega)
  have e2 : (word round).val = round := word_val (by omega)
  unfold last
  dsimp only
  generalize apart .Mask ring 1#usize (word s) none d = x at *
  generalize hy : ({ bare (word round) .Open ring 1#usize d.plan.parties.narrow with slot := word s } : Step) = y
  have f := a1.firm.told (m := m + 262) (s := y) (by omega) (by subst hy; simp [bare])
    (by subst hy; exact ⟨by simp only [bare]; omega, by simp only; omega, by simp [bare], rfl⟩)
  obtain ⟨ap', e1, -⟩ := Full.told_appends a1.firm y
  have mk := ((Marks.refl a1.firm.under).told y (hy ▸ ⟨rfl, vec_nil⟩) (by omega)).firm f
  have st : step _ x.2.plan.steps.val.length = Full.toldStep x.2 y := ap'.step_new 0
  have rm := a1.firm.room
  have a2 : Moves A a top x.2 (told y x.2).2 (m + 262) := by
    refine ⟨f, mk, ⟨_, _, _, ap', Full.newer_told a1.firm _ (hy ▸ ⟨rfl, rfl, vec_nil, rfl⟩), fun t ht => ?_, by simp⟩, fun g ok => ?_,
      fun i h3 h4 => absurd h4 (not_lt.2 h3)⟩
    · rw [List.mem_singleton.1 ht, a1.wider.parties]
      subst hy
      exact ⟨⟨rfl, e2.trans_le h3⟩, hA, .inr ⟨rfl, rfl⟩, vec_nil, vec_nil, rfl, rfl, rfl, rfl⟩
    · have p := hw.plainly a1.firm g (word round) (kind := .Open) (count := 1#usize) d.plan.parties.narrow (.inr rfl) (by unfold cap; simp)
        fun _ => ⟨_, q1.1.1, q1.1.2.1⟩
      subst hy
      exact g.told a1.firm { p with slot := by rw [a1.wider.terms]; exact ws.trans_lt h1, packed := nofun } ok
        (.inr (.inl ⟨rfl, fun _ => hw.wire.2⟩))
  have W := (a1.trans a2).wider
  obtain ⟨a3, q3⟩ := apart_moves (a := a) (top := top) a2.firm hw hA (.inr rfl) (W.terms ▸ h1) (copy := none) nofun (by omega)
  have nm : (told y x.2).2.«name» = d.«name» := (a1.trans a2).marks.fixed.1
  have l1 : x.2.plan.steps.val.length < (told y x.2).2.plan.steps.val.length := by rw [ap'.lengths.2.2.1]; exact Nat.lt_succ_self _
  have sp : Core d → ∀ t ∈ (told y x.2).2.plan.steps.val, x.1 ∉ spent t := fun g t ht z => by
    rw [ap'.steps, ap.steps, List.append_nil] at ht
    rcases List.mem_append.1 ht with ht | ht
    · have := (g.masks.2 t ht _ z).1; have := q1.2.2.1; omega
    · rw [List.mem_singleton.1 ht] at z; subst hy; simp [spent, Full.toldStep, bare] at z
  have hd : Handed (told y x.2).2.plan (told y x.2).1.1.val .Open ring 1 d.plan.parties.narrow s ∧
      (step (told y x.2).2.plan (told y x.2).1.1.val).round.val = round := by
    rw [e1, Handed, IsPlace, word_val (by omega), st]
    subst hy
    exact ⟨⟨⟨l1, rfl, rfl, rfl⟩, rfl, rfl, ws⟩, e2⟩
  generalize told y x.2 = z at *
  refine ⟨((a1.trans a2).trans a3).mono (by omega) hs, ws, fun g => ?_⟩
  have W' := a3.wider
  simp only [Opens, ws, W'.parties, W.parties, W'.terms, W.terms, W'.step hd.1.1.1]
  refine ⟨Handed.wider W' hd.1, hd.2, h1, (q1.wider a2.wider).wider W', fun t ht o => (a3.marks.fresh t ht).elim (sp g t · o) fun v => ?_,
    (nm ▸ q3).lower W.nodes W.regions⟩
  have := v _ o; have := (q1.wider a2.wider).1.1; omega
theorem lasts_moves (s : Moves A a top c d m) (hw : Checks ring) (hA : A ring) {round : ℕ} {l : List ℕ}
    (h1 : ∀ i ∈ l, i < c.plan.terms.slots.val) (h2 : round ≤ m) (h3 : round ≤ top) (hs : m + 520 * l.length < 2 ^ 32 - 2 ^ 22) :
    let x := l.mapM (m := Makes) (last ring round) d
    Moves A a top d x.2 (m + 520 * l.length) ∧ (Core d → x.2.refused = false → List.Forall₂ (fun i y => y.slot.val = i ∧
      Opens x.2.plan c.«name».1 c.plan.nodes.val.length c.plan.regions.val.length ring round y) l x.1) := by
  have y := mapM_moves (A := A) (a := a) (top := top) (c := c) (last ring round) 520 (fun _ => True) (fun i y P => y.slot.val = i ∧
      Opens P c.«name».1 c.plan.nodes.val.length c.plan.regions.val.length ring round y)
    (fun _ _ _ _ _ k x => ⟨x.1, x.2.wider k.wider k.fresh⟩) l d m s trivial hs fun i hi e k hk s' _ hs' => by
      obtain ⟨x1, x2, x3⟩ := last_moves (a := a) (top := top) s'.firm hw hA (s'.wider.terms ▸ h1 i hi) (h2.trans hk) h3 hs'
      refine ⟨x1, trivial, fun g _ => ⟨x2, ?_⟩⟩
      obtain ⟨y1, y2, y3, y4, y5, y6⟩ := x3 g
      rw [s'.marks.fixed.1] at y4 y6
      exact ⟨y1, y2, y3, y4.lower s'.wider.nodes s'.wider.regions, y5, y6.lower s'.wider.nodes s'.wider.regions⟩
  exact ⟨y.1, y.2.2⟩
/-- The blind in slot s, where first is the number of the region with the pieces. -/
def blindAt (ring : Ring) (Part : ℕ → Prop) (first s : ℕ) : Makes (Option Wire) := fun d => if Part s then
  let a := apart .Blind ring 1#usize (word s) (if first < d.plan.regions.val.length then some (word first) else none) d; (some a.1, a.2)
  else (none, d)
theorem blinds_eq (Part : ℕ → Prop) (d : Program) : blinds ring Part d = (List.range (if ∃ s, Part s then d.plan.terms.slots.val else 0)).mapM
    (m := Makes) (blindAt ring Part d.plan.regions.val.length) d := rfl
/-- The blinds in some slots. -/
theorem blindsIn_moves (s : Moves A a top c d m) (hw : Checks ring) (hA : A ring) (Part : ℕ → Prop) {l : List ℕ}
    (h1 : ∀ i ∈ l, i < c.plan.terms.slots.val) (h2 : a ≤ d.plan.regions.val.length) (hs : m + 258 * l.length < 2 ^ 32 - 2 ^ 22) :
    let x := l.mapM (m := Makes) (blindAt ring Part d.plan.regions.val.length) d
    Moves A a top d x.2 (m + 258 * l.length) ∧ (Core d → x.2.refused = false → List.Forall₂ (fun i y => (y.isSome ↔ Part i) ∧
      ∀ w ∈ y, Drew x.2.plan c.«name».1 c.plan.nodes.val.length c.plan.regions.val.length ring .Blind i w.val) l x.1) := by
  have rm := s.firm.room
  have W := s.wider
  generalize hf : d.plan.regions.val.length = first at *
  have wf : (word first).val = first := word_val (by omega)
  have y := mapM_moves (A := A) (a := a) (top := top) (c := c) (blindAt ring Part first) 258
    (fun e => first ≤ e.plan.regions.val.length ∧ (first < e.plan.regions.val.length →
      region e.plan first = apartRegion e .Blind ring 1#usize (region e.plan first).slot none))
    (fun i y P => (y.isSome ↔ Part i) ∧ ∀ w ∈ y, Drew P c.«name».1 c.plan.nodes.val.length c.plan.regions.val.length ring .Blind i w.val)
    (fun _ _ _ _ _ k x => ⟨x.1, fun w hw => (x.2 w hw).wider k.wider⟩) l d m s ⟨hf.ge, fun x => by omega⟩ hs fun i hi e k hk s' j hs' => by
      unfold blindAt
      split <;> rename_i p
      · obtain ⟨x1, x2⟩ := apart_moves (a := a) (top := top) s'.firm hw hA (.inr rfl) (s'.wider.terms ▸ h1 i hi)
          (copy := if first < e.plan.regions.val.length then some (word first) else none) (fun v hv => by
            split at hv <;> cases hv
            rw [wf]; exact ⟨h2, ‹_›, rfl, j.2 ‹_›⟩) hs'
        obtain ⟨-, -, e2, -⟩ := Full.apart_appends s'.firm .Blind ring 1#usize (word i)
          (if first < e.plan.regions.val.length then some (word first) else none)
        refine ⟨x1, ⟨j.1.trans x1.wider.regions, fun _ => ?_⟩, fun _ _ => ⟨by simpa using p, ?_⟩⟩
        · unfold region
          rw [e2]
          split <;> rename_i o
          · rw [Full.get_left _ o]; exact j.2 o
          · obtain rfl : first = e.plan.regions.val.length := by omega
            rw [Build.getElem!_snoc]; rfl
        · rintro _ ⟨⟩
          exact (s'.marks.fixed.1 ▸ x2).lower s'.wider.nodes s'.wider.regions
      · exact ⟨(Moves.refl s'.firm).mono (by omega) hs', j, fun _ _ => ⟨by simpa using p, nofun⟩⟩
  exact ⟨y.1, y.2.2⟩
theorem blinds_moves (s : Moves A a top c d m) (hw : Checks ring) (hA : A ring) (Part : ℕ → Prop) (h2 : a ≤ d.plan.regions.val.length)
    (hs : m + 2840 < 2 ^ 32 - 2 ^ 22) : let x := blinds ring Part d
    Moves A a top d x.2 (m + 2840) ∧ x.1.length ≤ 11 ∧ (Core d → x.2.refused = false →
      Blinds x.2.plan c.«name».1 c.plan.nodes.val.length c.plan.regions.val.length ring x.1 Part) := by
  have sl := Sized.slots_le s.firm
  have s1 := s.firm.terms.2.2.2.2.1
  have t := s.wider.terms
  rw [blinds_eq]
  generalize hk : (if ∃ s, Part s then d.plan.terms.slots.val else 0) = k
  have k1 : k ≤ d.plan.terms.slots.val := by rw [← hk]; split <;> omega
  obtain ⟨x1, x2⟩ := blindsIn_moves s hw hA Part (l := List.range k) (fun i hi => t ▸ (List.mem_range.1 hi).trans_le k1) h2
    (by rw [List.length_range]; omega)
  have len := Full.mapM_length (blindAt ring Part d.plan.regions.val.length) (List.range k) d
  rw [List.length_range] at x1 len
  generalize (List.range k).mapM (m := Makes) _ d = x at *
  refine ⟨x1.mono (by omega) hs, by omega, fun g ok => ⟨?_, ?_, fun i hi => ?_⟩⟩
  · rw [← List.length_eq_zero_iff, len, ← hk, ← not_exists]
    split <;> rename_i p
    exacts [iff_of_false (by omega) (not_not.2 p), iff_of_true rfl p]
  · rw [← List.length_eq_zero_iff, len, x1.wider.terms, ← hk]
    split <;> simp
  · simpa using (x2 g ok).get (i := i) (by simpa [len] using hi) hi

end Refine.SeedEngineFirm.Builder
