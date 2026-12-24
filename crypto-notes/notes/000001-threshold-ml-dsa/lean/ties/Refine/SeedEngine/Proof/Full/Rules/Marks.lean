import Refine.SeedEngine.Proof.Full.Rules.Atoms
import Refine.SeedEngine.Proof.Full.AddsCalls
import Refine.SeedEngine.Proof.Full.Firm
/-! # What all calls but grow leave as it was -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes most wire addNode addShown bare addStep addLine told vec_val snoc_val word_val need_refused)
open Code

/-- The streams of regions that grow has not yet turned. -/
def Unturned (u : Use) : Prop := u = .Source ∨ u = .Mask ∨ u = .Blind
/-- The wires of lines are those of kept places, or copies in an audit. -/
def Gives (P : Plan) (L : Line) (a : ℕ) : Prop :=
  (node P a).op = .Shown ∨ (node P a).op = .Given ∧ ¬ Build.Binary L.ring ∧ P.firm.isSome
def Wired (c : Program) : Prop := ∀ L ∈ c.plan.lines.val, ∀ a ∈ L.wire, a.val < c.plan.nodes.val.length ∧ Gives c.plan L a.val
theorem Gives.wider {P Q : Plan} {L a} (W : Wider P Q) (h : a < P.nodes.val.length) (x : Gives P L a) : Gives Q L a := by
  unfold Gives at *; rwa [W.op h, W.isSome]
/-- Each line with its name has a place. -/
def Placed (c : Program) : Prop := ∀ i < c.growth.covered.val.length, (line c.plan i).wire.isSome ∨ (line c.plan i).public.isSome
structure Marks (c d : Program) (m : ℕ) : Prop where
  under : Under d m
  wider : Wider c.plan d.plan
  fresh : ∀ s ∈ d.plan.steps.val, s ∈ c.plan.steps.val ∨ ∀ a ∈ spent s, c.plan.nodes.val.length ≤ a.val
  regions : ∀ r < d.plan.regions.val.length, if r < c.plan.regions.val.length then
    (region d.plan r).stream = (region c.plan r).stream ∧ (region d.plan r).start = (region c.plan r).start
    else Unturned (region d.plan r).stream ∧ (region d.plan r).start.val = 0 ∧ (region d.plan r).«name» = c.«name»
  lines : c.plan.lines.val.length ≤ d.plan.lines.val.length ∧ ∀ i < c.plan.lines.val.length, Alike (line c.plan i) (line d.plan i)
  fixed : d.«name» = c.«name» ∧ d.growth.regions = c.growth.regions ∧ bareChecks d.plan = bareChecks c.plan ∧
    c.growth.covered.val.length ≤ d.growth.covered.val.length
  wired : Wired c → Wired d
  placed : d.refused = false → Placed c → Placed d
  refused : d.refused = false → c.refused = false

variable {c d e : Program} {m k n : ℕ}
theorem Alike.trans {a b x : Line} (h : Alike a b) (h' : Alike b x) : Alike a x := by
  obtain ⟨_, _, rfl⟩ := h
  obtain ⟨_, _, rfl⟩ := h'
  exact ⟨_, _, rfl⟩
theorem Marks.refl (h : Under c m) : Marks c c m :=
  ⟨h, .refl _, fun _ h => .inl h, fun _ h => by simp [h], ⟨le_rfl, fun _ _ => .refl _⟩, ⟨rfl, rfl, rfl, le_rfl⟩, id, fun _ => id, id⟩
theorem Marks.trans (a : Marks c d m) (b : Marks d e k) : Marks c e k := by
  obtain ⟨a1, a2, a3, a4⟩ := a.fixed
  obtain ⟨b1, b2, b3, b4⟩ := b.fixed
  refine ⟨b.under, a.wider.trans b.wider, fun s hs => (b.fresh s hs).elim (a.fresh s) fun x => .inr fun y hy => a.wider.nodes.trans (x y hy),
    fun r hr => ?_, ⟨a.lines.1.trans b.lines.1, fun i hi => (a.lines.2 i hi).trans (b.lines.2 i (hi.trans_le a.lines.1))⟩,
    ⟨b1.trans a1, b2.trans a2, b3.trans a3, a4.trans b4⟩, fun x => b.wired (a.wired x),
    fun x y => b.placed x (a.placed (b.refused x) y), fun x => a.refused (b.refused x)⟩
  have x := b.regions r hr
  have l := a.wider.regions
  by_cases o : r < d.plan.regions.val.length
  · have y := a.regions r o
    rw [if_pos o] at x
    rw [x.1, x.2, (b.wider.parts o).2.2.2.2.2.2.1]
    exact y
  · rw [if_neg o, a1] at x
    rwa [if_neg (by omega)]
theorem Marks.mono (a : Marks c d m) (hk : m ≤ k) : Marks c d k := { a with under := a.under.mono hk }
/-- A step that appends wires, public vectors, places and lines, and leaves the regions. -/
theorem marks_of {N U T L} (e1 : d.plan.nodes.val = c.plan.nodes.val ++ N) (e2 : d.plan.publics.val = c.plan.publics.val ++ U)
    (e3 : d.plan.steps.val = c.plan.steps.val ++ T) (e4 : d.plan.lines.val = c.plan.lines.val ++ L)
    (e5 : d.plan.terms = c.plan.terms ∧ d.plan.parties = c.plan.parties ∧ d.plan.run = c.plan.run ∧ d.plan.regions = c.plan.regions ∧
      d.plan.checks = c.plan.checks ∧ d.«name» = c.«name» ∧ d.growth.regions = c.growth.regions ∧ d.growth.covered = c.growth.covered ∧
      fixedOf d.plan = fixedOf c.plan)
    (u : Under c m) (hk : m + N.length + U.length + T.length + L.length ≤ k) (hT : ∀ s ∈ T, ∀ a ∈ spent s, c.plan.nodes.val.length ≤ a.val)
    (hL : ∀ l ∈ L, ∀ a ∈ l.wire, a.val < c.plan.nodes.val.length ∧ Gives c.plan l a.val)
    (ok : d.refused = false → c.refused = false) : Marks c d k := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := e5
  have r : region d.plan = region c.plan := funext fun i => by unfold region; rw [f4]
  have nd (w) (hw : w < c.plan.nodes.val.length) : node d.plan w = node c.plan w := by unfold node; rw [e1, get_left _ hw]
  have ln (i) (hi : i < c.plan.lines.val.length) : line d.plan i = line c.plan i := by unfold line; rw [e4, get_left _ hi]
  refine ⟨?_, ⟨f1, f2, f3, by simp [e1], fun w hw => by rw [nd w hw], e3 ▸ List.prefix_append .., e2 ▸ List.prefix_append .., f4 ▸ le_rfl,
    fun _ _ => by rw [r]; exact ⟨rfl, le_rfl, rfl⟩, f9⟩, fun s hs => (List.mem_append.1 (e3 ▸ hs)).imp id (hT s), fun i hi => ?_,
    ⟨by simp [e4], fun i hi => ln i hi ▸ .refl _⟩, ⟨f6, f7, by unfold bareChecks; rw [f5], f8 ▸ le_rfl⟩, fun x l hl a ha => ?_,
    fun _ x i hi => ?_, ok⟩
  · unfold Under at *
    simp only [e1, e2, e3, e4, f4, f5, f8, List.length_append]; omega
  · rw [f4] at hi; rw [if_pos hi, r]; exact ⟨rfl, rfl⟩
  · have := (List.mem_append.1 (e4 ▸ hl)).elim (fun y => x l y a ha) fun y => hL l y a ha
    refine ⟨by rw [e1]; simp; omega, ?_⟩
    unfold Gives at *
    rw [nd _ this.1, ← fixed_some, f9, fixed_some]; exact this.2
  · rw [f8] at hi
    rw [ln i (hi.trans_le u.2.2.2.2.2.2)]; exact x i hi
theorem Marks.same (a : Marks c d m) (h1 : e.plan.nodes = d.plan.nodes) (h2 : e.plan.publics = d.plan.publics) (h3 : e.plan.steps = d.plan.steps)
    (h4 : e.plan.lines = d.plan.lines)
    (h5 : e.plan.terms = d.plan.terms ∧ e.plan.parties = d.plan.parties ∧ e.plan.run = d.plan.run ∧ e.plan.regions = d.plan.regions ∧
      e.plan.checks = d.plan.checks ∧ e.«name» = d.«name» ∧ e.growth.regions = d.growth.regions ∧ e.growth.covered = d.growth.covered ∧
      fixedOf e.plan = fixedOf d.plan)
    (ok : e.refused = false → d.refused = false) : Marks c e m :=
  a.trans (marks_of (N := []) (U := []) (T := []) (L := []) (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4]) h5 a.under (by simp)
    (by simp) (by simp) ok)
theorem same8 {c : Program} : c.plan.terms = c.plan.terms ∧ c.plan.parties = c.plan.parties ∧ c.plan.run = c.plan.run ∧
    c.plan.regions = c.plan.regions ∧ c.plan.checks = c.plan.checks ∧ c.«name» = c.«name» ∧ c.growth.regions = c.growth.regions ∧
    c.growth.covered = c.growth.covered ∧ fixedOf c.plan = fixedOf c.plan := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Marks.need (a : Marks c d m) (p : Prop) : Marks c (Build.need d p) m := a.same rfl rfl rfl rfl same8 fun h => ((need_refused ..).1 h).1
theorem Marks.addNodes (a : Marks c d m) (l : List Node) (hl : l.length ≤ 33) (hm : m + 40 < 2 ^ 32) : Marks c (addNodes l d).2 (m + 40) :=
  have := a.under.1
  a.trans (marks_of (N := l) (U := []) (T := []) (L := []) (vec_val (by simp; omega)) (List.append_nil _).symm (List.append_nil _).symm
    (List.append_nil _).symm same8 a.under (by simp; omega) (by simp) (by simp) id)
theorem Marks.addNode (a : Marks c d m) (x : Node) (hm : m + 40 < 2 ^ 32) : Marks c (addNode x d).2 (m + 40) :=
  (a.addNodes [x] (by simp) hm).need _
theorem Marks.addShown (a : Marks c d m) (ring count ready b) (hm : m + 40 < 2 ^ 32) : Marks c (addShown ring count ready b d).2 (m + 40) :=
  have := a.under.2.2.1
  a.trans (marks_of (N := []) (U := [_]) (T := []) (L := []) (List.append_nil _).symm (snoc_val _ (by omega)) (List.append_nil _).symm
    (List.append_nil _).symm same8 a.under (by simp) (by simp) (by simp) id)
theorem Marks.addStep (a : Marks c d m) (s : Step) (hs : ∀ x ∈ spent s, c.plan.nodes.val.length ≤ x.val) (hm : m + 40 < 2 ^ 32) :
    Marks c (addStep s d).2 (m + 40) := by
  have := a.under.2.1
  have e : (Build.addStep s d).2.plan.steps.val = d.plan.steps.val ++ [s] := snoc_val _ (by omega)
  have u := a.under
  refine { a with
    under := ?_, fresh := fun t ht => ?_, refused := fun h => a.refused ((need_refused ..).1 h).1
    wider := { a.wider with steps := e ▸ a.wider.steps.trans (List.prefix_append ..) }
    placed := fun h => a.placed ((need_refused ..).1 h).1 }
  · unfold Under at *
    simp only [e, List.length_append, List.length_singleton, Build.addStep_nodes, Build.addStep_publics, Build.addStep_lines,
      Build.addStep_regions, Build.addStep_checks, Build.addStep_growth]; omega
  · exact (List.mem_append.1 (e ▸ ht)).elim (a.fresh t) fun y => .inr (List.mem_singleton.1 y ▸ hs)
theorem Marks.addGiven (a : Marks c d m) (L : Line) (hL : ∀ x ∈ L.wire, x.val < d.plan.nodes.val.length ∧ Gives d.plan L x.val)
    (hm : m + 40 < 2 ^ 32) : Marks c (addRow L d) (m + 40) :=
  have := a.under.2.2.2.1
  a.trans (marks_of (N := []) (U := []) (T := []) (L := [L]) (List.append_nil _).symm (List.append_nil _).symm (List.append_nil _).symm
    (snoc_val _ (by omega)) same8 a.under (by simp) (by simp) (by simpa using hL) id)
theorem Marks.addRow (a : Marks c d m) (L : Line) (hL : ∀ x ∈ L.wire, x.val < d.plan.nodes.val.length ∧ (node d.plan x.val).op = .Shown)
    (hm : m + 40 < 2 ^ 32) : Marks c (addRow L d) (m + 40) := a.addGiven L (fun x y => ⟨(hL x y).1, .inl (hL x y).2⟩) hm
theorem Marks.told (a : Marks c d m) (s : Step) (hs : s.mask = none ∧ s.also.val = []) (hm : m + 80 < 2 ^ 32) : Marks c (told s d).2 (m + 80) :=
  (a.addShown s.ring s.count s.round false (by omega)).addStep _ (by simp [spent, hs]) (by omega)
/-- Regions grow, and new ones follow. -/
theorem Marks.setRegions (a : Marks c d m) (l : List Region) (h1 : d.plan.regions.val.length ≤ l.length) (h2 : l.length ≤ m + 40)
    (hm : m + 40 < 2 ^ 32) (h3 : ∀ r < l.length, if r < d.plan.regions.val.length then
      l[r]! = { region d.plan r with len := l[r]!.len } ∧ (region d.plan r).len.val ≤ l[r]!.len.val
      else Unturned l[r]!.stream ∧ l[r]!.start.val = 0 ∧ l[r]!.«name» = d.«name») :
    Marks c { d with plan.regions := vec l } (m + 40) := by
  have v : (vec l).val = l := vec_val (by omega)
  have u := a.under
  refine a.trans { Marks.refl (u.mono (Nat.le_add_right m 40)) with
    under := by unfold Under at *; simp only [v]; omega
    wider := ⟨rfl, rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, by simpa [v] using h1, fun r hr => ?_, rfl⟩
    regions := fun r hr => ?_ }
  · have := h3 r (by omega)
    rw [if_pos hr] at this
    show (vec l).val[r]! = _ ∧ _ ≤ (vec l).val[r]!.len.val ∧ plainUse (vec l).val[r]!.stream = _
    simp only [region, v] at this ⊢
    exact ⟨by rw [this.1], this.2, by rw [this.1]⟩
  · have := h3 r (by simpa [v] using hr)
    simp only [region, v] at this ⊢
    split <;> rename_i o
    · rw [if_pos o] at this; rw [this.1]; exact ⟨rfl, rfl⟩
    · rwa [if_neg o] at this
theorem Marks.apart (a : Marks c d m) {u} (hu : Unturned u) (ring count slot copy) (hm : m + 80 < 2 ^ 32) :
    Marks c (apart u ring count slot copy d).2 (m + 80) := by
  have := a.under.2.2.2.2.1
  refine (a.setRegions (d.plan.regions.val ++ [_]) (by simp) (by simp; omega) (by omega) fun r hr => ?_).addNode _ (by omega)
  split <;> rename_i o
  · rw [get_left _ o]; exact ⟨rfl, le_rfl⟩
  · obtain rfl : r = d.plan.regions.val.length := by simp at hr; omega
    rw [Build.getElem!_snoc]; exact ⟨hu, rfl, rfl⟩
/-- The lengths of regions stay far below the size of words. -/
def Short' (d : Program) (k : ℕ) : Prop := ∀ G ∈ d.plan.regions.val, G.len.val + k < 2 ^ 32
theorem Marks.drawnIn (a : Marks c d m) {u} (hu : Unturned u) (family ring count also sealed) (hm : m + 80 < 2 ^ 32)
    (hs : Short' d (room ring count.val)) : Marks c (drawnIn u family ring count also sealed d).2 (m + 80) := by
  have := a.under.2.2.2.2.1
  have := Proof.listed_le also.val
  have f : d.plan.regions.val <+: found d u family ring also ∧ (found d u family ring also).length ≤ d.plan.regions.val.length + 33 ∧
      ∀ r < (found d u family ring also).length, ¬ r < d.plan.regions.val.length → let G := (found d u family ring also)[r]!
        G.stream = u ∧ G.start.val = 0 ∧ G.«name» = d.«name» := by
    unfold found; split
    · exact ⟨List.prefix_rfl, by omega, fun r h1 h2 => absurd h1 h2⟩
    · refine ⟨List.prefix_append .., by simp [slotsOf]; omega, fun r h1 h2 => ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h2)
      rw [get_right]
      rcases List.mem_cons.1 (mem_get (i := i) (Nat.lt_of_add_lt_add_left (List.length_append ▸ h1))) with y | y
      · intro G; rw [show G = _ from y]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, y⟩ := List.mem_map.1 y
        intro G; rw [show G = _ from y.symm]; exact ⟨rfl, rfl, rfl⟩
  suffices y : Marks c { d with plan.regions := vec ((found d u family ring also).mapIdx fun i H => if spot d u family ring also ≤ i ∧
      i < spot d u family ring also + (slotsOf d ring also).length then { H with len := word (H.len.val + room ring count.val) } else H) }
      (m + 40) from
    (y.need (Build.Admits d family ∧ 0 < count.val)).addNodes (drawnNodes d u family ring count also sealed)
      (by rw [drawnNodes_length]; omega) (by omega)
  refine a.setRegions _ (by simpa using f.1.length_le) (by simp; omega) (by omega) fun r hr => ?_
  have hr : r < (found d u family ring also).length := by simpa using hr
  rw [get_mapIdx _ hr]
  split <;> rename_i o
  · rw [show (found d u family ring also)[r]! = region d.plan r from prefix_get f.1 o]
    split
    · exact ⟨rfl, (Nat.le_add_right ..).trans (word_val (hs _ (mem_get o))).ge⟩
    · exact ⟨rfl, le_rfl⟩
  · have := f.2.2 r hr o
    split <;> exact ⟨(congrArg Unturned this.1).mpr hu, this.2⟩
theorem drawnIn_fst (u family ring count also sealed) : (drawnIn u family ring count also sealed d).1 =
    (List.range' d.plan.nodes.val.length ((listed also.val).length + 1)).map word := by simp [drawnIn, addNodes, slotsOf_length]
theorem Marks.maskedIn (a : Marks c d m) (s family known also) (hm : m + 200 < 2 ^ 32) (hs : Short' d (room s.ring s.count.val)) :
    Marks c (maskedIn s family known also d).2 (m + 200) ∧
    ∀ w ∈ (maskedIn s family known also d).1, w.val < (maskedIn s family known also d).2.plan.nodes.val.length ∧
      (node (maskedIn s family known also d).2.plan w.val).op = .Shown := by
  have b := a.drawnIn (.inr (.inl rfl)) family s.ring s.count also false (by omega) hs
  have e := drawnIn_fst (d := d) .Mask family s.ring s.count also false
  have := Proof.listed_le also.val
  have l0 := a.under.1
  have l1 := a.wider.nodes
  have l2 := b.under.1
  unfold Full.maskedIn
  generalize Full.drawnIn .Mask family s.ring s.count also false d = x at *
  have mem : ∀ w ∈ x.1, c.plan.nodes.val.length ≤ w.val := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (e ▸ hw)
    have := List.mem_range'_1.1 hi
    rw [word_val (by omega)]; omega
  refine ⟨((b.addShown s.ring s.count s.round false (by omega)).addNodes _ (by simp [slotsOf_length]; omega) (by omega)).addStep _
    (fun y hy => ?_) (by omega), fun w hw => ?_⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact mem y (List.mem_of_mem_head? (by simpa using hy))
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      rw [vec_val (by simp [e]; omega)] at hp
      exact mem _ (List.of_mem_zip (List.mem_of_mem_tail hp)).1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    have hi := List.mem_range'_1.1 hi
    simp only [Build.addShown_nodes, List.length_map, slotsOf_length] at hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi.1
    show _ < (vec (x.2.plan.nodes.val ++ shownNodes d s known also)).val.length ∧
      ((vec (x.2.plan.nodes.val ++ shownNodes d s known also)).val[(word (x.2.plan.nodes.val.length + j)).val]!).op = _
    unfold shownNodes
    rw [vec_val (by simp [slotsOf_length]; omega), word_val (by omega), get_right,
      getElem!_pos _ j (by simp [slotsOf_length]; omega), List.getElem_map]
    exact ⟨by simp [slotsOf_length]; omega, rfl⟩
theorem Marks.relines (a : Marks c d m) (k : ℕ) (f : Line → Line) (hf : ∀ L, Alike L (f L)) (hm : m < 2 ^ 32) :
    Marks c { d with plan.lines := later k f d.plan.lines } m := by
  have u := a.under
  have l : d.plan.lines.val.length < 2 ^ 32 := by have := u.2.2.2.1; omega
  have len := later_length k f d.plan.lines l
  have get (i) (hi : i < d.plan.lines.val.length) : Alike (line d.plan i) (later k f d.plan.lines).val[i]! := by
    rw [later_val k f _ l, get_mapIdx _ hi]
    split
    · exact hf _
    · exact .refl _
  refine a.trans { Marks.refl u with
    under := by unfold Under at *; simp only [len]; omega
    wider := ⟨rfl, rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, fun _ _ => ⟨rfl, le_rfl, rfl⟩, rfl⟩
    lines := ⟨len.ge, get⟩
    wired := fun x L hL => ?_
    placed := fun _ x i hi => ?_ }
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
    obtain ⟨_, _, e⟩ := get i (len ▸ hi)
    rw [getElem!_pos _ i hi] at e
    rw [e]; exact x (line d.plan i) (mem_get (len ▸ hi))
  · obtain ⟨_, _, e⟩ := get i (lt_of_lt_of_le hi u.2.2.2.2.2.2)
    unfold line; rw [e]; exact x i hi
theorem Marks.settle (a : Marks c d m) (hm : m < 2 ^ 32) : Marks c (settle d) m := by
  have b := (Marks.refl a.under).relines d.growth.covered.val.length (fun L => { L with «name» := d.«name».1 }) (fun _ => ⟨_, _, rfl⟩) hm
  have u := a.under
  have e : (Full.settle d).growth.covered.val.length = d.plan.lines.val.length := by
    show (vec _).val.length = _
    rw [vec_val (by unfold Under at u; simp; omega)]; unfold Under at u; simp; omega
  refine a.trans { b with
    under := ⟨b.under.1, b.under.2.1, b.under.2.2.1, b.under.2.2.2.1, b.under.2.2.2.2.1, b.under.2.2.2.2.2.1, e ▸ b.lines.1⟩
    fixed := ⟨rfl, rfl, rfl, e ▸ u.2.2.2.2.2.2⟩
    placed := fun ok x i hi => ?_
    refused := fun h => ((need_refused ..).1 h).1 }
  obtain ⟨_, _, y⟩ := b.lines.2 i (e ▸ hi)
  rw [show line (Full.settle d).plan i = _ from y]
  by_cases o : i < d.growth.covered.val.length
  · exact x i o
  · refine ((need_refused ..).1 ok).2 (line d.plan i) (List.mem_iff_getElem?.2 ⟨i - d.growth.covered.val.length, ?_⟩)
    rw [List.getElem?_drop, show d.growth.covered.val.length + (i - d.growth.covered.val.length) = i by omega, line,
      getElem!_pos _ i (e ▸ hi), List.getElem?_eq_getElem]
theorem Marks.tag (a : Marks c d m) (r : U64) (hm : m < 2 ^ 32) : Marks c (tag r d) m := by
  have b := (Marks.refl a.under).relines d.growth.tagged.1.val (fun L => if L.rule.val.testBit 39 then L else { L with rule := L.rule ||| r })
    (fun L => by split; exacts [.refl _, ⟨_, _, rfl⟩]) hm
  have x := (Adds.refl a.under).tag r hm
  exact a.trans { b with under := x.under, wider := { b.wider with }, fixed := ⟨rfl, rfl, x.lists.2.2.2, le_rfl⟩ }
theorem Marks.output (u : Under c m) (hm : m < 2 ^ 32) (w : Wire) : Marks c (Build.output w c) m := by
  have e : (Build.output w c).plan.nodes.val = c.plan.nodes.val.set w.val { wire c w with output := true } :=
    vec_val (by have := u.1; simp; omega)
  have W : Wider c.plan (Build.output w c).plan := ⟨rfl, rfl, rfl, by simp [e], fun v hv => by
    unfold node
    rw [e]
    by_cases o : w.val = v
    · subst o; rw [getElem!_pos _ _ (by simpa using hv), List.getElem_set_self]; rfl
    · rw [List.getElem!_eq_getElem?_getD (l := List.set ..), List.getElem?_set_ne o, ← List.getElem!_eq_getElem?_getD],
    List.prefix_rfl, List.prefix_rfl, le_rfl, fun _ _ => ⟨rfl, le_rfl, rfl⟩, rfl⟩
  exact { Marks.refl u with
    under := ⟨by simpa [e] using u.1, u.2⟩
    wider := W
    wired := fun x L hL a ha => ⟨(x L hL a ha).1.trans_le W.nodes, (x L hL a ha).2.wider W (x L hL a ha).1⟩ }

end Refine.SeedEngine.Batch.Full
