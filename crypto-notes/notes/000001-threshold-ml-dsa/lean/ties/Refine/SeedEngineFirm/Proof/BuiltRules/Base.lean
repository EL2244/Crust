import Refine.SeedEngineFirm.Statement.BuiltRules
import Refine.SeedEngine.Proof.Full.Rules.MarksCalls
import Refine.SeedEngine.Proof.Full.Even
/-! # What the parts of calls keep -/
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
variable {c d e : Program} {m k : ℕ} {L L' : List Line}

/-- All lists have at most m items. -/
def Few (c : Program) (m : ℕ) : Prop := c.plan.nodes.val.length ≤ m ∧ c.plan.steps.val.length ≤ m ∧ c.plan.publics.val.length ≤ m ∧
  c.plan.lines.val.length ≤ m ∧ c.plan.regions.val.length ≤ m
theorem few_of [Full.Mode] {n} (h : Firm c n) : Few c n := ⟨h.lengths.1, h.steps_le, h.lengths.2.1, h.lines_le, h.regions_le⟩
theorem Few.mono (h : Few c m) (hk : m ≤ k) : Few c k := by unfold Few at *; omega
def Blind (G : Region) : Prop := plainUse G.stream = .Blind
/-- d keeps what the rules read of c. -/
structure Up (c d : Program) : Prop where
  nodes : c.plan.nodes.val.length ≤ d.plan.nodes.val.length ∧ ∀ w < c.plan.nodes.val.length,
    (node d.plan w).op = (node c.plan w).op ∧ (node d.plan w).slot = (node c.plan w).slot
  publics : c.plan.publics.val <+: d.plan.publics.val
  steps : c.plan.steps.val <+: d.plan.steps.val
  run : d.plan.run = c.plan.run ∧ d.plan.terms = c.plan.terms ∧ (IsAudit c.plan → IsAudit d.plan)
  refused : d.refused = false → c.refused = false
  regions : c.plan.regions.val.length ≤ d.plan.regions.val.length ∧
    (d.refused = false → ∀ r < c.plan.regions.val.length, Blind (region c.plan r) → region d.plan r = region c.plan r)
  streams : (∀ G ∈ c.plan.regions.val, Unturned G.stream) → ∀ G ∈ d.plan.regions.val, Unturned G.stream
theorem Up.refl (c : Program) : Up c c :=
  ⟨⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩, List.prefix_rfl, List.prefix_rfl, ⟨rfl, rfl, id⟩, id, ⟨le_rfl, fun _ _ _ _ => rfl⟩, id⟩
theorem Up.trans (a : Up c d) (b : Up d e) : Up c e :=
  ⟨⟨a.nodes.1.trans b.nodes.1, fun w hw => let x := a.nodes.2 w hw; let y := b.nodes.2 w (hw.trans_le a.nodes.1); ⟨y.1.trans x.1, y.2.trans x.2⟩⟩,
    a.publics.trans b.publics, a.steps.trans b.steps, ⟨b.run.1.trans a.run.1, b.run.2.1.trans a.run.2.1, b.run.2.2 ∘ a.run.2.2⟩, a.refused ∘ b.refused,
    ⟨a.regions.1.trans b.regions.1, fun ok r hr x => let y := a.regions.2 (b.refused ok) r hr x
      (b.regions.2 ok r (hr.trans_le a.regions.1) (y ▸ x)).trans y⟩, b.streams ∘ a.streams⟩
theorem Up.step (a : Up c d) {p : ℕ} (hp : p < c.plan.steps.val.length) : step d.plan p = step c.plan p := prefix_get a.steps hp
theorem Up.shown (a : Up c d) {p : ℕ} (hp : p < c.plan.publics.val.length) : shown d.plan p = shown c.plan p := prefix_get a.publics hp
/-- Each wire that a reply gives has one place. -/
def Gives (c : Program) : Prop := (c.plan.steps.val.flatMap gives).Nodup ∧ ∀ s ∈ c.plan.steps.val, ∀ w ∈ gives s, w.val < c.plan.nodes.val.length
/-- Wire w lies in slot s. -/
def At (P : Plan) (s : Usize) (w : ℕ) : Prop := w < P.nodes.val.length ∧ (node P w).slot = s
def NodeAt (P : Plan) (x : Node) : Prop := (∀ a ∈ operands x.op, At P x.slot a) ∧ ∀ U, x.op = .OfSet U → (members U.val).card ≤ P.terms.f.val
def FormAt (P : Plan) (s : Step) : Prop := ∀ f ∈ s.form, (∀ w ∈ formWires f ++ dotWires s, At P s.slot w) ∧
  (if s.dot.isSome ∨ f.products.val ≠ [] then 2 else 1) * P.terms.f.val ≤ Honest.decoded P s ∧
  (Build.Binary s.ring → ∀ w ∈ starWires f, At P s.slot w) ∧ (s.inner.isSome → s.parts.val = [] ∧ 3 * P.terms.f.val < Build.card s.senders)
def StepAt (P : Plan) (s : Step) : Prop := (∀ a ∈ s.mask, (∀ o ∈ s.out, ∃ k, At P k a.val ∧ At P k o.val) ∧ (s.form.isSome → At P s.slot a.val)) ∧
  (∀ a ∈ s.also.val, ∃ k, At P k a.1.val ∧ At P k a.2.val) ∧ FormAt P s
/-- Wires lie in the slots of what they read, and places in the slots of their wires. -/
def Slots (c : Program) : Prop := c.refused = false → (∀ x ∈ c.plan.nodes.val, NodeAt c.plan x) ∧ ∀ s ∈ c.plan.steps.val, StepAt c.plan s
theorem At.up {s w} (x : At c.plan s w) (a : Up c d) : At d.plan s w := ⟨x.1.trans_le a.nodes.1, (a.nodes.2 w x.1).2.trans x.2⟩
theorem NodeAt.up {y} (x : NodeAt c.plan y) (a : Up c d) : NodeAt d.plan y := ⟨fun w hw => (x.1 w hw).up a, a.run.2.1 ▸ x.2⟩
theorem FormAt.up {s} (x : FormAt c.plan s) (a : Up c d) : FormAt d.plan s := fun f hf =>
  ⟨fun w hw => ((x f hf).1 w hw).up a, by unfold Honest.decoded; rw [a.run.2.1]; exact (x f hf).2.1,
    fun b w hw => ((x f hf).2.2.1 b w hw).up a, a.run.2.1 ▸ (x f hf).2.2.2⟩
theorem StepAt.up {s} (x : StepAt c.plan s) (a : Up c d) : StepAt d.plan s :=
  ⟨fun w hw => ⟨fun o ho => let ⟨k, y, z⟩ := (x.1 w hw).1 o ho; ⟨k, y.up a, z.up a⟩, fun o => ((x.1 w hw).2 o).up a⟩,
    fun w hw => let ⟨k, y, z⟩ := x.2.1 w hw; ⟨k, y.up a, z.up a⟩, x.2.2.up a⟩
theorem nodeAt_of {P : Plan} {x : Node} (h : ¬ Local x.op) : NodeAt P x := by
  unfold NodeAt; revert h; cases x.op <;> simp [Local, operands]
/-- d has grown from c, with the new lines L. -/
structure Neat (c d : Program) (m : ℕ) (L : List Line) : Prop where
  few : Few d m
  up : Up c d
  gives : Gives c → Gives d
  slots : Slots c → Slots d
  lines : d.plan.lines.val = c.plan.lines.val ++ L
theorem Neat.refl (h : Few c m) : Neat c c m [] := ⟨h, .refl c, id, id, by simp⟩
theorem Neat.trans (a : Neat c d m L) (b : Neat d e k L') : Neat c e k (L ++ L') :=
  ⟨b.few, a.up.trans b.up, b.gives ∘ a.gives, b.slots ∘ a.slots, by rw [b.lines, a.lines, List.append_assoc]⟩
theorem Neat.then (a : Neat c d m L) (b : Neat d e k []) : Neat c e k L := L.append_nil ▸ a.trans b
theorem Neat.mono (a : Neat c d m L) (hk : m ≤ k) : Neat c d k L := { a with few := a.few.mono hk }
/-- A step that appends wires, public vectors and lines, and may change regions. -/
theorem neat_of {N U} (e1 : d.plan.nodes.val = c.plan.nodes.val ++ N) (e2 : d.plan.publics.val = c.plan.publics.val ++ U)
    (e3 : d.plan.steps = c.plan.steps) (e4 : d.plan.lines.val = c.plan.lines.val ++ L)
    (e5 : d.plan.run = c.plan.run ∧ d.plan.terms = c.plan.terms ∧ (IsAudit c.plan → IsAudit d.plan)) (ok : d.refused = false → c.refused = false)
    (hN : c.refused = false → ∀ x ∈ N, NodeAt c.plan x) (u : Few c m) (hk : m + N.length + U.length + L.length ≤ k ∧ d.plan.regions.val.length ≤ k)
    (e6 : c.plan.regions.val.length ≤ d.plan.regions.val.length ∧
      (d.refused = false → ∀ r < c.plan.regions.val.length, Blind (region c.plan r) → region d.plan r = region c.plan r))
    (e7 : (∀ G ∈ c.plan.regions.val, Unturned G.stream) → ∀ G ∈ d.plan.regions.val, Unturned G.stream) : Neat c d k L := by
  have l : c.plan.nodes.val.length ≤ d.plan.nodes.val.length := by simp [e1]
  have a : Up c d := ⟨⟨l, fun w hw => by unfold node; rw [e1, get_left _ hw]; exact ⟨rfl, rfl⟩⟩, e2 ▸ List.prefix_append .., e3 ▸ List.prefix_rfl,
    e5, ok, e6, e7⟩
  refine ⟨?_, a, fun g => ⟨e3 ▸ g.1, fun s hs w hw => (g.2 s (e3 ▸ hs) w hw).trans_le l⟩, fun g x => ⟨fun y hy =>
    ((List.mem_append.1 (e1 ▸ hy)).elim ((g (ok x)).1 y) (hN (ok x) y)).up a, fun s hs => ((g (ok x)).2 s (e3 ▸ hs)).up a⟩, e4⟩
  unfold Few at *
  simp only [e1, e2, e3, e4, List.length_append]; omega
theorem neat_plain {N U} (e1 : d.plan.nodes.val = c.plan.nodes.val ++ N) (e2 : d.plan.publics.val = c.plan.publics.val ++ U)
    (e3 : d.plan.steps = c.plan.steps) (e4 : d.plan.lines.val = c.plan.lines.val ++ L) (e0 : d.plan.regions = c.plan.regions)
    (e5 : d.plan.run = c.plan.run ∧ d.plan.terms = c.plan.terms ∧ (IsAudit c.plan → IsAudit d.plan)) (ok : d.refused = false → c.refused = false)
    (hN : c.refused = false → ∀ x ∈ N, NodeAt c.plan x) (u : Few c m) (hk : m + N.length + U.length + L.length ≤ k) : Neat c d k L :=
  neat_of e1 e2 e3 e4 e5 ok hN u ⟨hk, by have := u.2.2.2.2; rw [e0]; omega⟩ ⟨e0 ▸ le_rfl, fun _ _ _ _ => by unfold region; rw [e0]⟩ (e0 ▸ id)

namespace Neat
variable (a : Neat c d m L)
include a
/-- A change of fields that the rules do not read. -/
theorem same (ok : e.refused = false → d.refused = false := by exact id) (h : IsAudit d.plan → IsAudit e.plan := by exact id)
    (h1 : e.plan.nodes = d.plan.nodes := by rfl) (h2 : e.plan.publics = d.plan.publics := by rfl) (h3 : e.plan.steps = d.plan.steps := by rfl)
    (h4 : e.plan.lines = d.plan.lines := by rfl) (h5 : e.plan.regions = d.plan.regions := by rfl) (h6 : e.plan.run = d.plan.run := by rfl)
    (h7 : e.plan.terms = d.plan.terms := by rfl) : Neat c e m L :=
  a.then (neat_plain (N := []) (U := []) (by simp [h1]) (by simp [h2]) h3 (by simp [h4]) h5 ⟨h6, h7, h⟩ ok (fun _ => nofun) a.few le_rfl)
theorem need (p : Prop) : Neat c (need d p) m L := a.same fun h => ((need_refused ..).1 h).1
theorem addNodes (l : List Node) (hl : l.length ≤ 33) (hN : d.refused = false → ∀ x ∈ l, NodeAt d.plan x) (hm : m + 40 < 2 ^ 32) :
    Neat c (addNodes l d).2 (m + 40) L :=
  have := a.few.1
  a.then (neat_plain (N := l) (U := []) (vec_val (by simp; omega)) (List.append_nil _).symm rfl (List.append_nil _).symm rfl ⟨rfl, rfl, id⟩ id hN
    a.few (by simp; omega))
theorem addNode (x : Node) (hN : d.refused = false → NodeAt d.plan x) (hm : m + 40 < 2 ^ 32) : Neat c (addNode x d).2 (m + 40) L :=
  (a.addNodes [x] (by simp) (by simpa using hN) hm).need _
theorem addShown (ring count ready b) (hm : m + 40 < 2 ^ 32) : Neat c (addShown ring count ready b d).2 (m + 40) L :=
  have := a.few.2.2.1
  a.then (neat_plain (N := []) (U := [_]) (List.append_nil _).symm (snoc_val _ (by omega)) rfl (List.append_nil _).symm rfl ⟨rfl, rfl, id⟩ id
    (fun _ => nofun) a.few (by simp))
theorem addRow (l : Line) (hm : m + 40 < 2 ^ 32) : Neat c (addRow l d) (m + 40) (L ++ [l]) :=
  have := a.few.2.2.2.1
  a.trans (neat_plain (N := []) (U := []) (List.append_nil _).symm (List.append_nil _).symm rfl (snoc_val _ (by omega)) rfl ⟨rfl, rfl, id⟩ id
    (fun _ => nofun) a.few (by simp))
/-- The first place after c, which gives new wires. -/
theorem addStep (s : Step) (h : d.plan.steps = c.plan.steps) (hs : (Full.gives s).Nodup ∧ ∀ w ∈ Full.gives s,
    c.plan.nodes.val.length ≤ w.val ∧ w.val < d.plan.nodes.val.length) (hS : d.refused = false → StepAt d.plan s) (hm : m + 40 < 2 ^ 32) :
    Neat c (addStep s d).2 (m + 40) L := by
  have u := a.few
  have e : (Build.addStep s d).2.plan.steps.val = d.plan.steps.val ++ [s] := snoc_val _ (by have := u.2.1; omega)
  have b : Up d (Build.addStep s d).2 := { Up.refl d with
    steps := e ▸ List.prefix_append .., refused := fun x => ((need_refused ..).1 x).1, regions := ⟨le_rfl, fun _ _ _ _ => rfl⟩ }
  refine ⟨?_, a.up.trans b, fun g => ⟨?_, fun t ht w hw => ?_⟩, fun g x => ?_, a.lines⟩
  · exact ⟨u.1.trans (by omega), by rw [e]; have := u.2.1; simp; omega, u.2.2.1.trans (by omega), u.2.2.2.1.trans (by omega),
      u.2.2.2.2.trans (by omega)⟩
  · rw [e, h, List.flatMap_append, List.flatMap_singleton]
    refine List.nodup_append.2 ⟨g.1, hs.1, fun x hx y hy o => ?_⟩
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
    have := g.2 t ht x hx; have := (hs.2 y hy).1
    subst o; omega
  · exact (List.mem_append.1 (e ▸ ht)).elim ((a.gives g).2 t · w hw) fun y => (hs.2 w (by rwa [List.mem_singleton.1 y] at hw)).2
  · have y := a.slots g (b.refused x)
    exact ⟨y.1, fun t ht => (List.mem_append.1 (e ▸ ht)).elim (y.2 t) fun z => List.mem_singleton.1 z ▸ hS (b.refused x)⟩
theorem apart {u} (hu : Unturned u) (ring count slot copy) (hm : m + 80 < 2 ^ 32) : Neat c (apart u ring count slot copy d).2 (m + 80) L := by
  have := a.few.2.2.2.2
  have e (G) : (snoc d.plan.regions G).val = d.plan.regions.val ++ [G] := snoc_val _ (by omega)
  refine (a.then (e := { d with plan.regions := snoc d.plan.regions _ }) (neat_of (k := m + 40) (N := []) (U := []) (List.append_nil _).symm
    (List.append_nil _).symm rfl (List.append_nil _).symm ⟨rfl, rfl, id⟩ id (fun _ => nofun) a.few ⟨by simp, by simp [e]; omega⟩
    ⟨by simp [e], fun _ r hr _ => by simp only [region, e, get_left _ hr]⟩ fun x G hG => ?_)).addNode _ (fun _ => nodeAt_of id) (by omega)
  exact (Full.of_snoc hG).elim (x G) fun y => y ▸ hu
end Neat

/-- The regions that a drawn wire lengthens have its stream. -/
def Copies (d : Program) (also : U32) : Prop := d.refused = false → also.val = 0 ∨ ∀ r < d.plan.regions.val.length, Full.Copied d.plan r
theorem copies_zero (d : Program) : Copies d 0#u32 := fun _ => .inl rfl
theorem drawn_nodes (h : Few d m) (hm : m + 40 < 2 ^ 32) (u family ring count also sealed) :
    (drawnIn u family ring count also sealed d).2.plan.nodes.val = d.plan.nodes.val ++ Full.drawnNodes d u family ring count also sealed :=
  have := h.1; have := Batch.Proof.listed_le also.val
  vec_val (by simp [Full.slotsOf_length]; omega)
theorem Neat.drawnIn (a : Neat c d m L) {u} (hu : u = .Source ∨ u = .Mask) (family ring count also sealed) (hc : Copies d also)
    (hm : m + 80 < 2 ^ 32) : Neat c (drawnIn u family ring count also sealed d).2 (m + 80) L := by
  have := a.few.2.2.2.2
  have := Batch.Proof.listed_le also.val
  have f : d.plan.regions.val <+: Full.found d u family ring also ∧ (Full.found d u family ring also).length ≤ d.plan.regions.val.length + 33 ∧
      ∀ G ∈ Full.found d u family ring also, G ∈ d.plan.regions.val ∨ G.stream = u := by
    unfold Full.found; split
    · exact ⟨List.prefix_rfl, by omega, fun _ => .inl⟩
    · refine ⟨List.prefix_append .., by simp [Full.slotsOf]; omega, fun G hG => (List.mem_append.1 hG).imp id fun y => ?_⟩
      rcases List.mem_cons.1 y with rfl | y
      · rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 y; rfl
  have e := congrArg (·.val) (Full.drawnIn_regions d u family ring count also sealed)
  rw [vec_val (by simp; omega)] at e
  refine a.then (neat_of (U := []) (drawn_nodes a.few (by omega) ..) (List.append_nil _).symm rfl (List.append_nil _).symm ⟨rfl, rfl, id⟩
    (fun x => ((need_refused ..).1 x).1) (fun _ x hx => by obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 hx; exact nodeAt_of id) a.few ⟨by simp [Full.drawnNodes_length]; omega, by simp [e]; omega⟩
    ⟨by simpa [e] using f.1.length_le, fun ok r hr x => ?_⟩ fun x G hG => ?_)
  · unfold region
    rw [e, Full.get_mapIdx _ (hr.trans_le f.1.length_le), prefix_get f.1 hr, if_neg fun y => ?_]
    have o := Full.spot_old u family ring also (y.1.trans_lt hr)
    have st : (region d.plan r).stream = u := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le y.1
      rw [Full.slotsOf_length] at y
      cases i with
      | zero => exact congrArg Region.stream o
      | succ i =>
        rcases hc ((need_refused ..).1 ok).1 with z | z
        · rw [z, show listed 0 = [] from Full.listed_zero] at y; simp at y
        have := (z _ (y.1.trans_lt hr) (congrArg Region.copy o) (congrArg Region.apart o) i (by
          rw [show (region d.plan _).also = also from congrArg Region.also o]; omega)).2.2.2.2
        rw [Nat.add_assoc, Nat.add_comm 1] at this
        exact this.trans (congrArg Region.stream o)
    rcases hu with rfl | rfl <;> simp [Blind, st, plainUse] at x
  · obtain ⟨i, H, hH, rfl⟩ := Full.of_mapIdx (e ▸ hG)
    have : Unturned H.stream := (f.2.2 H hH).elim (x H) fun y => y ▸ hu.imp id .inl
    split <;> exact this
theorem Neat.told (a : Neat c d m L) (s : Step) (hs : s.mask = none ∧ s.out = none ∧ s.also.val = []) (hS : d.refused = false → FormAt d.plan s)
    (hm : m + 80 < 2 ^ 32) : Neat c (told s d).2 (m + 80) L ∧ (told s d).2.plan.steps.val = d.plan.steps.val ++ [toldStep d s] :=
  have := a.few.2.1
  ⟨a.then (((Neat.refl a.few).addShown s.ring s.count s.round false (by omega)).addStep _ rfl (by simp [Full.gives, hs])
    (fun x => ⟨by simp [hs], by simp [hs], hS x⟩) (by omega)), snoc_val (v := d.plan.steps) _ (by omega)⟩
theorem Neat.maskedIn (a : Neat c d m L) (s : Step) (family known also) (hc : Copies d also)
    (hS : d.refused = false → FormAt d.plan s ∧ (s.form.isSome → slotOf d s.ring = s.slot)) (hm : m + 200 < 2 ^ 32) :
    let x := maskedIn s family known also d
    Neat c x.2 (m + 200) L ∧ x.2.plan.steps.val = d.plan.steps.val ++ [maskedStep d s also] ∧ x.1.head? = (maskedStep d s also).out ∧
      x.2.plan.nodes.val = d.plan.nodes.val ++ Full.drawnNodes d .Mask family s.ring s.count also false ++ Full.shownNodes d s known also := by
  have b := (Neat.refl a.few).drawnIn (.inr rfl) family s.ring s.count also false hc (by omega)
  have e := Full.drawnIn_fst (d := d) .Mask family s.ring s.count also false
  have en := drawn_nodes a.few (by omega) .Mask family s.ring s.count also false
  have := Batch.Proof.listed_le also.val
  have l0 := a.few.1
  have l1 := a.few.2.1
  have e1 : (Full.drawnIn .Mask family s.ring s.count also false d).2.plan.steps = d.plan.steps := rfl
  have e2 : (Full.drawnIn .Mask family s.ring s.count also false d).2.plan.publics = d.plan.publics := rfl
  have la := congrArg List.length en
  rw [List.length_append, Full.drawnNodes_length] at la
  unfold Full.maskedIn
  dsimp only
  generalize Full.drawnIn .Mask family s.ring s.count also false d = x at *
  have b' := (b.addShown s.ring s.count s.round false (by omega)).addNodes (Full.shownNodes d s known also)
    (by simp [Full.shownNodes, Full.slotsOf_length]; omega) (fun _ y hy => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact nodeAt_of id) (by omega)
  have o : (Full.addNodes (Full.shownNodes d s known also) (Build.addShown s.ring s.count s.round false x.2).2).1 =
      (List.range' (d.plan.nodes.val.length + ((listed also.val).length + 1)) ((listed also.val).length + 1)).map word := by
    show (List.range' x.2.plan.nodes.val.length _).map word = _
    rw [la, Full.shownNodes, List.length_map, Full.slotsOf_length]
  have n2 : (Full.addNodes (Full.shownNodes d s known also) (Build.addShown s.ring s.count s.round false x.2).2).2.plan.nodes.val =
      x.2.plan.nodes.val ++ Full.shownNodes d s known also := vec_val (by simp [Full.shownNodes, Full.slotsOf_length]; omega)
  have e3 : (Full.addNodes (Full.shownNodes d s known also) (Build.addShown s.ring s.count s.round false x.2).2).2.plan.steps = d.plan.steps := e1
  have e4 : (Build.addShown s.ring s.count s.round false x.2).1 = word d.plan.publics.val.length := by rw [← e2]; rfl
  rw [show List.map _ (Full.slotsOf d s.ring also) = Full.shownNodes d s known also from rfl, e4]
  generalize Full.addNodes (Full.shownNodes d s known also) (Build.addShown s.ring s.count s.round false x.2).2 = z at *
  have st : ({ s with mask := x.1.head?, «public» := some (word d.plan.publics.val.length), out := z.1.head?, also := vec (x.1.zip z.1).tail } : Step) =
      maskedStep d s also := by
    simp only [o, e, maskedStep, List.range'_succ, List.map_cons, List.head?_cons, List.zip_cons_cons, List.tail_cons, Nat.add_sub_cancel]
    congr 2
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range', Nat.one_mul, Nat.add_assoc]
  have al : (maskedStep d s also).also.val = _ := vec_val (by simp; omega)
  have gv : Full.gives (maskedStep d s also) =
      (List.range' (d.plan.nodes.val.length + ((listed also.val).length + 1)) ((listed also.val).length + 1)).map word := by
    rw [Full.gives, al, List.range'_succ, List.map_map, List.map_cons]
    show _ :: List.map _ _ = _
    refine congrArg (_ :: ·) (List.ext_getElem (by simp) fun i _ _ => ?_)
    simp only [List.getElem_map, List.getElem_range', Function.comp, Nat.one_mul, Nat.add_assoc]
  have ln : z.2.plan.nodes.val.length = d.plan.nodes.val.length + ((listed also.val).length + 1) + ((listed also.val).length + 1) := by
    rw [n2, List.length_append, la, Full.shownNodes, List.length_map, Full.slotsOf_length]
  have at' (i) (hi : i < (listed also.val).length + 1) : At z.2.plan (Full.slotsOf d s.ring also)[i]! (word (d.plan.nodes.val.length + i)).val ∧
      At z.2.plan (Full.slotsOf d s.ring also)[i]! (word (d.plan.nodes.val.length + ((listed also.val).length + 1) + i)).val := by
    rw [word_val (by omega), word_val (by omega)]
    refine ⟨⟨by omega, ?_⟩, by omega, ?_⟩ <;> unfold node
    · rw [n2, get_left _ (by omega), en, get_right, Full.drawnNodes_get _ _ _ _ _ _ hi]
    · rw [n2, ← la, get_right, Full.shownNodes, getElem!_pos _ i (by simpa [Full.slotsOf_length] using hi),
        getElem!_pos (Full.slotsOf d s.ring also) i (by simpa [Full.slotsOf_length] using hi), List.getElem_map]
  rw [st]
  refine ⟨a.then (b'.addStep (maskedStep d s also) e3 ⟨?_, fun w hw => ?_⟩ (fun ok => ⟨?_, fun y hy => ?_, (hS (b'.up.refused ok)).1.up b'.up⟩)
    (by omega)), (snoc_val (v := z.2.plan.steps) _ (by rw [e3]; omega)).trans (by rw [e3]), congrArg Step.out st, by rw [← en]; exact n2⟩
  · rw [gv]
    refine List.Nodup.map_on (fun i hi j hj y => ?_) List.nodup_range'
    have := List.mem_range'_1.1 hi; have := List.mem_range'_1.1 hj
    rw [← word_val (n := i) (by omega), y, word_val (by omega)]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (gv ▸ hw)
    have := List.mem_range'_1.1 hi
    rw [word_val (by omega)]; omega
  · rintro _ ⟨⟩
    exact ⟨by rintro _ ⟨⟩; exact ⟨_, at' 0 (by omega)⟩, fun y => (hS (b'.up.refused ok)).2 y ▸ (at' 0 (by omega)).1⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (al ▸ hy)
    exact ⟨_, at' i (by have := List.mem_range'_1.1 hi; omega)⟩
/-- A list of steps, each of which adds q to the bound, keeps J and gives a result with G. -/
theorem neat_mapM {α β : Type} (f : α → Makes β) (q : ℕ) (J : Program → Prop) (G : β → Program → Prop)
    (mono : ∀ y d e, Up d e → e.refused = false → G y d → G y e) : ∀ (l : List α) (d : Program) (m : ℕ), Up c d → Few d m → J d →
    m + q * l.length < 2 ^ 32 → (∀ x ∈ l, ∀ d k, Up c d → Few d k → J d → k + q < 2 ^ 32 →
      Neat d (f x d).2 (k + q) [] ∧ J (f x d).2 ∧ ((f x d).2.refused = false → G (f x d).1 (f x d).2)) →
    let y := l.mapM (m := Makes) f d
    Neat d y.2 (m + q * l.length) [] ∧ J y.2 ∧ (y.2.refused = false → ∀ b ∈ y.1, G b y.2)
  | [], _, _, _, u, j, _, _ => ⟨.refl u, j, fun _ => nofun⟩
  | x :: l, d, m, s, u, j, hs, hf => by
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ q, ← Nat.add_assoc] at hs ⊢
    obtain ⟨a1, a2, a3⟩ := hf x List.mem_cons_self d m s u j ((Nat.le_add_right ..).trans_lt hs)
    obtain ⟨b1, b2, b3⟩ := neat_mapM f q J G mono l _ _ (s.trans a1.up) a1.few a2 hs fun y hy => hf y (List.mem_cons_of_mem _ hy)
    rw [Full.mapM_cons']
    exact ⟨a1.then b1, b2, fun ok => List.forall_mem_cons.2 ⟨mono _ _ _ b1.up ok (a3 (b1.up.refused ok)), b3 ok⟩⟩

end Refine.SeedEngineFirm.Builder.Tidy
