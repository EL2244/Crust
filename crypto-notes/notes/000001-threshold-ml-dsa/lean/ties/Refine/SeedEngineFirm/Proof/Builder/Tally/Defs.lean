import Refine.SeedEngineFirm.Proof.Builder.Tally.Sizes
/-! # What stands right after a check of a firm program is added -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec upto Binary)
open Full (Firm Core Marks Appends Newer Stage Wider Lined Beside spent plainUse)
variable {c d e : Program} {m k a b top : ℕ} {P Q : Plan} {A : Ring → Prop}

/-! ## Steps of the builder -/
/-- A place of a check in a ring with the property A, up to round top. -/
def Inner (p : Parties) (A : Ring → Prop) (top : ℕ) (s : Step) : Prop := (s.form = none ∧ s.round.val ≤ top) ∧ A s.ring ∧
  (s.kind = .Kept ∧ s.senders = p.wide ∨ s.kind = .Open ∧ s.senders = p.narrow) ∧
  s.also.val = [] ∧ s.parts.val = [] ∧ s.packed = none ∧ s.dot = none ∧ s.inner = none ∧ s.unseen.val = 0
/-- d has grown from c by such places, by their wires and by regions whose originals have numbers from a on. -/
structure Moves (A : Ring → Prop) (a top : ℕ) (c d : Program) (m : ℕ) : Prop where
  firm : Firm d m
  marks : Marks c d m
  app : ∃ N U T, Appends c d N U T [] ∧ Newer c T ∧ (∀ s ∈ T, Inner c.plan.parties A top s) ∧
    ∀ x ∈ N, A x.ring ∧ x.known.val = 0 ∧ (x.op = .Shown ∨ ∃ G i, x.op = .Drawn G i)
  core : Core c → d.refused = false → Core d
  copies : ∀ r, c.plan.regions.val.length ≤ r → r < d.plan.regions.val.length → ∀ k ∈ (region d.plan r).copy, a ≤ k.val
theorem Moves.refl (h : Firm c m) : Moves A a top c c m :=
  ⟨h, .refl h.under, ⟨_, _, _, .refl c, Full.newer_nil c, by simp, by simp⟩, fun g _ => g, fun _ _ _ => by omega⟩
theorem Moves.wider (x : Moves A a top c d m) : Wider c.plan d.plan := x.marks.wider
theorem Moves.trans (x : Moves A a top c d m) (y : Moves A a top d e k) : Moves A a top c e k := by
  obtain ⟨N, U, T, a1, a2, a3, a4⟩ := x.app
  obtain ⟨N', U', T', b1, b2, b3, b4⟩ := y.app
  refine ⟨y.firm, x.marks.trans y.marks, ⟨_, _, _, a1.trans b1, a2.append a1 b2,
    fun s hs => (List.mem_append.1 hs).elim (a3 s) fun z => x.wider.parties ▸ b3 s z, fun s hs => (List.mem_append.1 hs).elim (a4 s) (b4 s)⟩,
    fun g ok => y.core (x.core g (y.marks.refused ok)) ok, fun r h1 h2 => ?_⟩
  by_cases o : r < d.plan.regions.val.length
  · rw [(y.wider.parts o).2.2.2.2.2.1]; exact x.copies r h1 o
  · exact y.copies r (by omega) h2
theorem Moves.mono (x : Moves A a top c d m) (hk : m ≤ k) (hs : k < 2 ^ 32 - 2 ^ 22) : Moves A a top c d k :=
  ⟨x.firm.mono hk hs, x.marks.mono hk, x.app, x.core, x.copies⟩
theorem Moves.stage (x : Moves A a top c d m) (g : c.refused = false → Core c) : Stage c d m top :=
  let ⟨N, U, T, a1, a2, a3, _⟩ := x.app
  ⟨x.firm, x.marks, ⟨N, U, T, a1, a2, fun s hs => (a3 s hs).1⟩, fun ok => x.core (g (x.marks.refused ok)) ok⟩
/-- What the places and wires of a check leave alone. -/
structure Aside (c d : Program) : Prop extends Beside c d where
  firm : d.plan.firm = c.plan.firm ∧ d.plan.run = c.plan.run ∧ d.plan.ties = c.plan.ties ∧ d.plan.numbers = c.plan.numbers ∧
    d.plan.weighed = c.plan.weighed
  modes : d.wide = c.wide ∧ d.growth = c.growth ∧ d.follows = c.follows ∧ d.packs = c.packs
theorem Moves.aside (x : Moves A a top c d m) : Aside c d := by
  obtain ⟨N, U, T, y, -⟩ := x.app
  obtain ⟨s1, s2, -, -, -, s3, -, -, s4, -⟩ := y.same
  obtain ⟨m1, m2, m3, m4, m5⟩ := y.modes
  exact ⟨⟨⟨y.wider.terms, y.wider.parties, alloc.vec.Vec.ext _ _ (by simpa using y.lines), s4, m4, m1⟩, y.nodes ▸ List.prefix_append ..,
    y.wider.regions⟩, ⟨y.firm, y.wider.run, s1, s2, s3⟩, y.wide, m5, m2, m3⟩
/-- A list of steps, each of which adds q to the bound, keeps J and gives a result with G. -/
theorem mapM_moves {α β : Type} (f : α → Build.Makes β) (q : ℕ) (J : Program → Prop) (G : α → β → Plan → Prop)
    (mono : ∀ x y d e k, Marks d e k → G x y d.plan → G x y e.plan) : ∀ (l : List α) (d : Program) (m : ℕ), Moves A a top c d m → J d →
    m + q * l.length < 2 ^ 32 - 2 ^ 22 → (∀ x ∈ l, ∀ d k, m ≤ k → Moves A a top c d k → J d → k + q < 2 ^ 32 - 2 ^ 22 →
      Moves A a top d (f x d).2 (k + q) ∧ J (f x d).2 ∧ (Core d → (f x d).2.refused = false → G x (f x d).1 (f x d).2.plan)) →
    let y := l.mapM (m := Build.Makes) f d
    Moves A a top d y.2 (m + q * l.length) ∧ J y.2 ∧ (Core d → y.2.refused = false → List.Forall₂ (G · · y.2.plan) l y.1)
  | [], _, _, s, j, _, _ => ⟨.refl s.firm, j, fun _ _ => .nil⟩
  | x :: l, d, m, s, j, hs, hf => by
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ q, ← Nat.add_assoc] at hs ⊢
    obtain ⟨a1, a2, a3⟩ := hf x List.mem_cons_self d m le_rfl s j ((Nat.le_add_right ..).trans_lt hs)
    obtain ⟨b1, b2, b3⟩ := mapM_moves f q J G mono l _ _ (s.trans a1) a2 hs fun y hy d k hk =>
      hf y (List.mem_cons_of_mem _ hy) d k ((Nat.le_add_right ..).trans hk)
    rw [Full.mapM_cons']
    exact ⟨a1.trans b1, b2, fun g ok => have ok' := b1.marks.refused ok
      .cons (mono _ _ _ _ _ b1.marks (a3 g ok')) (b3 (a1.core g ok') ok)⟩

/-! ## Places and wires -/
/-- The place of a level, whose wires have numbers from a on. -/
def Leveled (P : Plan) (a p : ℕ) (ring : Ring) (count round : ℕ) : Prop := Handed P p .Kept ring count P.parties.wide 0 ∧
  (step P p).round.val = round ∧ ∀ w ∈ (step P p).mask.toList ++ (step P p).out.toList, a ≤ w.val ∧ w.val < P.nodes.val.length
/-- One whole value in slot s, with a number from a on, from a region with a number from b on. -/
def Drew (P : Plan) («name» : Usize) (a b : ℕ) (ring : Ring) (u : Use) (s w : ℕ) : Prop := IsWire P w ring 1 ∧ (node P w).slot.val = s ∧ a ≤ w ∧
  ∃ G i, (node P w).op = .Drawn G i ∧ b ≤ G.val ∧ G.val < P.regions.val.length ∧ plainUse (region P G.val).stream = u ∧
    (region P G.val).«name».1 = «name»
/-- A place of Open in this round, with its mask and blind. -/
def Opens (P : Plan) («name» : Usize) (a b : ℕ) (ring : Ring) (round : ℕ) (x : Last) : Prop :=
  Handed P x.place.val .Open ring 1 P.parties.narrow x.slot.val ∧ (step P x.place.val).round.val = round ∧ x.slot.val < P.terms.slots.val ∧
  Drew P «name» a b ring .Mask x.slot.val x.mask.val ∧ (∀ s ∈ P.steps.val, x.mask ∉ spent s) ∧ Drew P «name» a b ring .Blind x.slot.val x.blind.val
/-- The blinds of a sum with these parts. -/
def Blinds (P : Plan) («name» : Usize) (a b : ℕ) (ring : Ring) (l : List (Option Wire)) (Part : ℕ → Prop) : Prop :=
  (l = [] ↔ ∀ s, ¬ Part s) ∧ (l = [] ∨ l.length = P.terms.slots.val) ∧
  ∀ s (h : s < l.length), (l[s].isSome ↔ Part s) ∧ ∀ w ∈ l[s], Drew P «name» a b ring .Blind s w.val
/-- The places and wires of one ring, where the rows and the gap have these parts. -/
structure Added (P : Plan) («name» : Usize) (a b commit : ℕ) (t : Test) (Rows Gap : ℕ → Prop) : Prop where
  weighed : t.weighed.val + t.blocks.val.length < commit
  levels : t.levels.val.length = t.blocks.val.length ∧ ∀ l < t.blocks.val.length,
    Leveled P a (nats t.levels.val)[l]! t.ring (2 * Slots.blocks t l - 2) (t.weighed.val + 1 + l)
  lasts : ∀ x ∈ t.lasts.val, ∃ r, t.weighed.val + t.blocks.val.length < r ∧ r < commit ∧ Opens P «name» a b t.ring r x
  rows : Blinds P «name» a b t.ring t.rows.val Rows
  gap : Blinds P «name» a b t.ring t.gap.val Gap
/-- New places use up new wires only. -/
def Spares (P Q : Plan) : Prop := ∀ s ∈ Q.steps.val, s ∈ P.steps.val ∨ ∀ x ∈ spent s, P.nodes.val.length ≤ x.val
section
variable (W : Wider P Q) {«name» : Usize} {ring : Ring}
include W
theorem Handed.wider {p kind count U s} (x : Handed P p kind ring count U s) : Handed Q p kind ring count U s := by
  unfold Handed IsPlace at *
  rw [W.step x.1.1]; exact ⟨⟨x.1.1.trans_le W.steps.length_le, x.1.2⟩, x.2⟩
theorem Leveled.wider {p count round} (x : Leveled P a p ring count round) : Leveled Q a p ring count round := by
  refine ⟨W.parties ▸ Handed.wider W x.1, ?_⟩
  rw [W.step x.1.1.1]
  exact ⟨x.2.1, fun w hw => ⟨(x.2.2 w hw).1, (x.2.2 w hw).2.trans_le W.nodes⟩⟩
theorem Drew.wider {u s w} (x : Drew P «name» a b ring u s w) : Drew Q «name» a b ring u s w := by
  obtain ⟨x1, x2, x3, G, i, x4, x5, x6, x7, x8⟩ := x
  exact ⟨W.isWire x1, (W.fields x1.1).2.2.2.2.1 ▸ x2, x3, G, i, (W.op x1.1).trans x4, x5, x6.trans_le W.regions, (W.parts x6).1.trans x7,
    (W.parts x6).2.2.2.2.2.2.1 ▸ x8⟩
theorem Opens.wider (hs : Spares P Q) {round x} (y : Opens P «name» a b ring round x) : Opens Q «name» a b ring round x := by
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := y
  refine ⟨W.parties ▸ Handed.wider W y1, W.step y1.1.1 ▸ y2, W.terms ▸ y3, y4.wider W, fun s h z => (hs s h).elim (y5 s · z) fun o => ?_,
    y6.wider W⟩
  have := o _ z; have := y4.1.1; omega
theorem Blinds.wider {l Part Part'} (e : ∀ s, Part' s ↔ Part s) (y : Blinds P «name» a b ring l Part) : Blinds Q «name» a b ring l Part' := by
  obtain rfl : Part' = Part := funext fun s => propext (e s)
  exact ⟨y.1, W.terms ▸ y.2.1, fun s h => ⟨(y.2.2 s h).1, fun w hw => ((y.2.2 s h).2 w hw).wider W⟩⟩
theorem Added.wider (hs : Spares P Q) {commit t B C B' C'} (e1 : ∀ s, B' s ↔ B s) (e2 : ∀ s, C' s ↔ C s)
    (y : Added P «name» a b commit t B C) : Added Q «name» a b commit t B' C' :=
  ⟨y.weighed, ⟨y.levels.1, fun l hl => (y.levels.2 l hl).wider W⟩,
    fun x hx => let ⟨r, y1, y2, y3⟩ := y.lasts x hx; ⟨r, y1, y2, y3.wider W hs⟩, y.rows.wider W e1, y.gap.wider W e2⟩
end

/-! ## Lines -/
/-- The rings of the small lines of a check ring, and the lanes of a group. -/
def Narrow (whole r : Ring) : Prop := match whole with
  | .K => r = .Bit
  | .F => r = .Residue
  | .P26 => r = .Short
  | _ => Binary r
def packOf : Ring → ℕ
  | .F => 11
  | .P26 => 26
  | _ => 256
/-- Slots.Ends for groups of pack lanes. -/
def EndsAt (pack : ℕ) (P : Plan) (t : Test) (s : ℕ) : Prop :=
  let on (l : List Usize) (f : ℕ → ℕ) := (((nats l).filter fun i => (line P i).slot.elim 0 (·.val) = s).map f).sum
  let products (i : ℕ) := (line P i).form.products.val.length
  (nats t.blocks.val).zipIdx.foldl (fun n b => if t.split ∧ b.2 = 0 then (upto n.1 b.1, upto n.2 b.1) else (0, pack * upto n.1 b.1 + upto n.2 b.1))
    (on t.small.val fun i => upto (line P i).count.val pack * products i,
      (on t.small.val fun i => Check.starLanes P i + Check.joined P i) + (on t.whole.val fun i => (line P i).count.val * products i) + 1) = (0, 1)
/-- The rules on the lines and counts of one ring. -/
structure Rows (P : Plan) («name» : Usize) (t : Test) : Prop where
  small : ∀ i ∈ nats t.small.val, Narrow t.ring (line P i).ring ∧ (line P i).slot ≠ none ∧
    ∃ w < P.nodes.val.length, (node P w).ring = (line P i).ring
  whole : ∀ i ∈ nats t.whole.val, (line P i).ring = t.ring ∧ (line P i).dot = none ∧ (line P i).parts.val = []
  lines : ∀ i ∈ Slots.order t, i < P.lines.val.length ∧ Slots.LineOk P (line P i)
  size : ((Slots.order t).map fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) + Check.starLanes P i +
    Check.joined P i).sum < cap
  counts : t.blocks.val.length ≤ 64 ∧ (∀ b ∈ nats t.blocks.val, 2 ≤ b ∧ b ≤ 8) ∧
    (t.blocks.val ≠ [] → (∃ i ∈ nats t.small.val, (line P i).form.products.val ≠ []) → Slots.blocks t 0 = 8) ∧
    (t.split = true → t.ring = .K ∧ 2 ≤ t.blocks.val.length ∧ Slots.blocks t 1 = 8)
  lasts : (t.lasts.val.map (·.slot.val)).Pairwise (· < ·) ∧ (t.blocks.val = [] → t.lasts.val = []) ∧
    (t.blocks.val ≠ [] → ∀ i ∈ Slots.order t, Slots.Multiplies (line P i) → Slots.lastsIn t ((line P i).slot.elim 0 (·.val)) ≠ [])
  flat : t.blocks.val = [] → P.parties.folds → ∀ i ∈ Slots.order t, ¬ Slots.Multiplies (line P i)
  ends : ∀ a ∈ t.lasts.val, EndsAt (packOf t.ring) P t a.slot.val
  order : (Slots.order t).Nodup ∧ (t.blocks.val ≠ [] → Slots.order t ≠ []) ∧ (Slots.order t ≠ [] ∨ t.gap.val ≠ [])
  stand : ∀ i ∈ Slots.order t, (P.run → (line P i).«name» = «name») ∧
    (∀ w ∈ rowWires (line P i), w < P.nodes.val.length ∧ (node P w).ready.val ≤ t.weighed.val) ∧
    ∀ u ∈ (line P i).public, u.val < P.publics.val.length ∧ Told P u t.weighed.val
  batch : P.run = false → t.weighed = P.weighed
/-- The slots in which the sum of the rows has a part, and the wires of a test. -/
def RowPart (P : Plan) (t : Test) (s : ℕ) : Prop := ∃ i ∈ Slots.order t, PartIn P (line P i) s ∨ s = 0 ∧ t.blocks.val ≠ []
def wiresOf (P : Plan) (t : Test) : List Wire := ((nats t.levels.val).flatMap fun p => (step P p).mask.toList ++ (step P p).out.toList) ++
  (t.lasts.val.flatMap fun a => [a.mask, a.blind]) ++ (t.rows.val ++ t.gap.val).filterMap id
/-- The sides of ties and the bits of numbers are wires. -/
def Linked (P : Plan) : Prop := (∀ i < P.ties.val.length, ∀ w ∈ sides P i, w < P.nodes.val.length) ∧
  ∀ x ∈ P.numbers.val, ∀ b ∈ x.bits.val, b.1.val < P.nodes.val.length
/-- **TallyOk, but for what only grow or finish settle.** -/
structure Pre (P : Plan) (k : Tallied) : Prop where
  commit : 1 ≤ k.commit.val
  rings : k.tests.val ≠ [] ∧ ∃ n, (k.tests.val.map (·.ring)).Sublist [.K, .F, .P26, .L n]
  ranges : k.regions.1.val ≤ k.regions.2.val ∧ k.regions.2.val ≤ P.regions.val.length ∧ k.wires.2.val ≤ P.nodes.val.length ∧
    ∀ r, k.regions.1.val ≤ r → r < k.regions.2.val → ∀ i ∈ (region P r).copy, k.regions.1.val ≤ i.val
  drawn : ∀ w < k.wires.2.val, ∀ G i, (node P w).op = .Drawn G i → G.val < k.regions.2.val
  linked : Linked P
  tests : ∀ t ∈ k.tests.val, Rows P k.«name» t ∧ Added P k.«name» k.wires.1.val k.regions.1.val k.commit.val t (RowPart P t) (GapPart P t.ring) ∧
    ∀ w ∈ wiresOf P t, w.val < k.wires.2.val

end Refine.SeedEngineFirm.Builder
