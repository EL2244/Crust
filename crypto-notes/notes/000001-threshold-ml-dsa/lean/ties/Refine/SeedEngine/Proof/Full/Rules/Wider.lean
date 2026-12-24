import Refine.SeedEngine.Proof.Full.Fine
import Refine.SeedEngine.Statement.Safe
/-! # Rules on wires and places survive when a plan grows -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit

/-- The streams of runs count as those of batches. -/
def plainUse : Use → Use
  | .RunMask => .Mask
  | .RunBlind => .Blind
  | u => u
def From (P : Plan) (w : ℕ) (u : Use) : Prop := ∃ G a, (node P w).op = .Drawn G a ∧ plainUse (region P G.val).stream = u
/-- A mask is drawn as such, or is the low bit of a source. -/
def Spends (P : Plan) (a : ℕ) : Prop :=
  From P a .Mask ∨ ∃ b, (node P a).op = .Low b ∧ (node P a).ready.val = 0 ∧ b.val < a ∧ From P b.val .Source
/-- The plan with these rounds and these bits of the check ring over 2^n. -/
def tuned (P : Plan) (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (b : Usize) : Plan :=
  { P with rounds := v, folds := Build.vec [], firm := P.firm.map ({ · with wide := b }) }
/-- What calls leave as it is in a firm plan. -/
def fixedOf (P : Plan) : Option (Usize × Bool × alloc.vec.Vec Place) := P.firm.map fun F => (F.span, F.audit, F.locks)
/-- Masks come before the wires that they give, a firm batch packs within its span, and notes of bits are locks. -/
def Trim (P : Plan) (p : ℕ) : Prop := let s := step P p
  ((∀ a ∈ s.mask, ∀ o ∈ s.out, a.val < o.val) ∧ ∀ a ∈ s.also.val, a.1.val < a.2.val) ∧
  (∀ u ∈ s.public, u.val < P.publics.val.length ∧ (shown P u.val).given = false ∧ ∀ q < p, ∀ v ∈ (step P q).public, v.val < u.val) ∧
  ((∀ e ∈ s.inner, (e.outer.val = 1 ∧ ∃ L a, s.dot = some (outerDot L e a) ∧ s.form = some (lone (some a))) ∧ s.packed = none) ∧
    (s.form = none → s.kind = .Kept ∨ s.kind = .Open → Whole s.ring ∨ ∃ n, s.ring = .L n)) ∧
  (∀ n, s.ring = .L n → ∃ w < P.nodes.val.length, (node P w).ring = s.ring) ∧ ∀ F ∈ fixedOf P,
    (∀ k ∈ s.packed, P.run = true ∨ 1 < F.1.val ∧ k.val < F.1.val) ∧ ∀ j, s.kind = .Note j → s.ring = .Bit → p ∈ nats F.2.2.val
/-- StepOk, once the list of rounds is long enough and the check ring is named. -/
def Fits [Mode] (P : Plan) (p : ℕ) : Prop := WireRing (step P p).ring ∧
  (∀ (v : alloc.vec.Vec (alloc.vec.Vec Usize)) b, (step P p).round.val ≤ v.val.length → (∀ n, (step P p).ring = .L n → n = b) →
    StepOk (tuned P v b) p) ∧ Trim P p

structure Wider (P Q : Plan) : Prop where
  terms : Q.terms = P.terms
  parties : Q.parties = P.parties
  run : Q.run = P.run
  nodes : P.nodes.val.length ≤ Q.nodes.val.length
  node : ∀ w < P.nodes.val.length, node Q w = { node P w with output := (node Q w).output }
  steps : P.steps.val <+: Q.steps.val
  publics : P.publics.val <+: Q.publics.val
  regions : P.regions.val.length ≤ Q.regions.val.length
  region : ∀ r < P.regions.val.length, let a := region P r; let b := region Q r
    b = { a with len := b.len, start := b.start, stream := b.stream, apart := b.apart } ∧ a.len.val ≤ b.len.val ∧
      plainUse b.stream = plainUse a.stream
  firm : fixedOf Q = fixedOf P

theorem Served.ok {r : Ring} (h : Served r) : RingOk r := h.imp id .inr
theorem Served.not_wide {r : Ring} (h : Served r) : ¬ WideRing r := by
  rcases h with (rfl | rfl | rfl | rfl) | rfl | rfl <;> simp [WideRing]
theorem WireRing.ok [Mode] {r : Ring} (h : WireRing r) : RingOk r := by
  rcases h with (h | ⟨-, k, rfl, a⟩) | ⟨-, k, rfl, a⟩
  · exact h.ok
  all_goals simpa [RingOk, PlainRing, WideRing, ShortRing] using a
theorem fixed_some (P : Plan) : (fixedOf P).isSome = P.firm.isSome := Option.isSome_map ..
theorem fixed_tuned (P : Plan) (v b) : fixedOf (tuned P v b) = fixedOf P := Option.map_map ..
theorem bits_tuned (P : Plan) (v b) : checkBits (tuned P v b) = if P.firm.isSome then b.val else 0 := by
  unfold checkBits tuned; cases P.firm <;> simp
theorem prefix_get {α : Type} [Inhabited α] {a b : List α} (h : a <+: b) {i : ℕ} (hi : i < a.length) : b[i]! = a[i]! := by
  obtain ⟨t, rfl⟩ := h
  exact get_left t hi
theorem reads_lt {P : Plan} {f ring k w} (hf : FormOk P f ring k) (hw : w ∈ reads f) : w < P.nodes.val.length := by
  rcases List.mem_append.1 hw with hw | hw
  · exact (hf.2.2 w hw).1
  · obtain ⟨s, hs, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨p, a, b⟩ := hf.1 s (by simpa using hs)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact b.elim (·.2.2.1) (·.2.2.2.1)
    · exact a.1
theorem drawn_lt {P : Plan} {w : ℕ} (h : NodeOk P w) {G a} (e : (node P w).op = .Drawn G a) :
    G.val < P.regions.val.length ∧ a.val + pieces (node P w) ≤ (region P G.val).len.val := by
  have := h.2.2.2.2; simp only [e] at this; exact ⟨this.1, this.2.1⟩

namespace Wider
variable {P Q R : Plan} (h : Wider P Q)
theorem refl (P : Plan) : Wider P P :=
  ⟨rfl, rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, fun _ _ => ⟨rfl, le_rfl, rfl⟩, rfl⟩
include h
theorem step {p : ℕ} (hp : p < P.steps.val.length) : step Q p = step P p := prefix_get h.steps hp
theorem shown {p : ℕ} (hp : p < P.publics.val.length) : shown Q p = shown P p := prefix_get h.publics hp
theorem fields {w : ℕ} (hw : w < P.nodes.val.length) : let a := Batch.node P w; let b := Batch.node Q w
    b.ring = a.ring ∧ b.count = a.count ∧ b.ready = a.ready ∧ b.known = a.known ∧ b.slot = a.slot ∧ b.op = a.op ∧ b.sealed = a.sealed := by
  intro a b; have e : b = _ := h.node w hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
theorem parts {r : ℕ} (hr : r < P.regions.val.length) : let a := Batch.region P r; let b := Batch.region Q r
    plainUse b.stream = plainUse a.stream ∧ b.family = a.family ∧ b.unit = a.unit ∧ b.slot = a.slot ∧ a.len.val ≤ b.len.val ∧
      b.copy = a.copy ∧ b.«name» = a.«name» ∧ b.also = a.also := by
  intro a b; have e : b = _ := (h.region r hr).1
  refine ⟨(h.region r hr).2.2, ?_, ?_, ?_, (h.region r hr).2.1, ?_, ?_, ?_⟩ <;> rw [e]
theorem trans (h' : Wider Q R) : Wider P R := by
  refine ⟨h'.terms.trans h.terms, h'.parties.trans h.parties, h'.run.trans h.run, h.nodes.trans h'.nodes, fun w hw => ?_, h.steps.trans h'.steps,
    h.publics.trans h'.publics, h.regions.trans h'.regions, fun r hr => ?_, h'.firm.trans h.firm⟩
  · rw [h'.node w (hw.trans_le h.nodes), h.node w hw]
  · obtain ⟨a, b, d⟩ := h.region r hr
    obtain ⟨a', b', d'⟩ := h'.region r (hr.trans_le h.regions)
    exact ⟨by rw [a', a], b.trans b', d'.trans d⟩
theorem isSome : Q.firm.isSome = P.firm.isSome := by rw [← fixed_some, ← fixed_some, h.firm]
theorem tune (v b) : Wider (tuned P v b) (tuned Q v b) :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, by rw [fixed_tuned, fixed_tuned, h.firm]⟩
theorem preparers : preparers Q = preparers P := by unfold Batch.preparers; rw [h.parties]
theorem allTargets : allTargets Q = allTargets P := by unfold Batch.allTargets; rw [h.preparers, h.parties]
theorem isWire {w ring k} (hw : IsWire P w ring k) : IsWire Q w ring k :=
  let f := h.fields hw.1; ⟨hw.1.trans_le h.nodes, f.1.trans hw.2.1, f.2.1 ▸ hw.2.2⟩
theorem isShown {w ring k} (hw : IsShown P w ring k) : IsShown Q w ring k :=
  ⟨hw.1.trans_le h.publics.length_le, h.shown hw.1 ▸ hw.2.1, h.shown hw.1 ▸ hw.2.2.1, h.shown hw.1 ▸ hw.2.2.2⟩
theorem starOk {ring k x s} (hs : StarOk P ring k x s) : StarOk Q ring k x s :=
  let ⟨p, a, b⟩ := hs
  ⟨p, h.isWire a, b.imp (fun y => ⟨y.1, y.2.1, h.isWire y.2.2⟩) fun y => ⟨y.1, y.2.1, y.2.2.1, h.isWire y.2.2.2⟩⟩
theorem formOk {f ring k} (hf : FormOk P f ring k) : FormOk Q f ring k :=
  ⟨fun s hs => h.starOk (hf.1 s hs), hf.2.1, fun w hw => h.isWire (hf.2.2 w hw)⟩
theorem sideOk {ring d v} (x : SideOk P ring d v) : SideOk Q ring d v :=
  let f := h.fields x.1; ⟨x.1.trans_le h.nodes, f.1.trans x.2.1, f.2.1 ▸ x.2.2⟩
theorem dotFits {ring d} (x : DotFits P ring d) : DotFits Q ring d := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, h.sideOk x.2.2.2.2⟩
theorem knows {w j : ℕ} (hw : w < P.nodes.val.length) : Knows Q w j ↔ Knows P w j := by unfold Knows; rw [(h.fields hw).2.2.2.1]
theorem ready {w : ℕ} (hw : w < P.nodes.val.length) : (Batch.node Q w).ready = (Batch.node P w).ready := (h.fields hw).2.2.1
theorem op {w : ℕ} (hw : w < P.nodes.val.length) : (Batch.node Q w).op = (Batch.node P w).op := (h.fields hw).2.2.2.2.2.1
theorem pieces {w : ℕ} (hw : w < P.nodes.val.length) : pieces (Batch.node Q w) = pieces (Batch.node P w) := by
  unfold Batch.pieces; rw [(h.fields hw).1, (h.fields hw).2.1]
theorem feeds {w a : ℕ} (hw : w < P.nodes.val.length) (x : Feeds P w a) : Feeds Q w a := by
  have f := h.fields hw; have g := h.fields (x.1.trans hw)
  unfold Feeds at *
  rw [f.2.2.1, f.2.2.2.1, g.1, g.2.2.1, g.2.2.2.1]; exact x
theorem nodeOk {w : ℕ} (hw : w < P.nodes.val.length) (x : NodeOk P w) : NodeOk Q w := by
  have f := h.fields hw
  have same : ∀ a : Wire, Feeds P w a.val ∧ (Batch.node P a.val).count = (Batch.node P w).count →
      Feeds Q w a.val ∧ (Batch.node Q a.val).count = (Batch.node P w).count :=
    fun a y => ⟨h.feeds hw y.1, (h.fields (y.1.1.trans hw)).2.1.trans y.2⟩
  have pub : ∀ p : Public, IsShown P p.val .Bit (Batch.node P w).count.val ∧ (Batch.shown P p.val).ready.val ≤ (Batch.node P w).ready.val →
      IsShown Q p.val .Bit (Batch.node P w).count.val ∧ (Batch.shown Q p.val).ready.val ≤ (Batch.node P w).ready.val :=
    fun p y => ⟨h.isShown y.1, h.shown y.1.1 ▸ y.2⟩
  have pc := h.pieces hw
  unfold NodeOk at *
  simp only [f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1, h.terms, pc] at *
  obtain ⟨x1, x2, x3, x4, x5⟩ := x
  refine ⟨x1, x2, x3, x4, ?_⟩
  generalize (Batch.node P w).op = op at *
  cases op <;> simp only at x5 ⊢ <;> try exact x5
  case Drawn =>
    have g := h.parts x5.1
    exact ⟨x5.1.trans_le h.regions, x5.2.1.trans g.2.2.2.2.1, x5.2.2.1, g.2.2.2.1 ▸ x5.2.2.2.1, g.2.2.1 ▸ x5.2.2.2.2⟩
  case Second =>
    have g := h.parts x5.1
    exact ⟨x5.1.trans_le h.regions, x5.2.1.trans g.2.2.2.2.1, x5.2.2.1, x5.2.2.2.1, g.2.2.2.2.2.1 ▸ x5.2.2.2.2.1, g.2.2.1 ▸ x5.2.2.2.2.2⟩
  case Low =>
    have g := h.fields (x5.2.1.trans hw)
    exact ⟨x5.1, x5.2.1, g.1 ▸ x5.2.2.1, g.2.1 ▸ x5.2.2.2.1, g.2.2.1 ▸ x5.2.2.2.2.1, x5.2.2.2.2.2⟩
  case Sum => exact ⟨x5.1, x5.2.1, fun a ha => same a (x5.2.2 a ha)⟩
  case Xor => exact ⟨x5.1, same _ x5.2.1, same _ x5.2.2⟩
  case Not => exact ⟨x5.1, same _ x5.2⟩
  case And => exact ⟨x5.1, same _ x5.2.1, pub _ x5.2.2⟩
  case Flip => exact ⟨x5.1, same _ x5.2.1, pub _ x5.2.2⟩
  case Concat =>
    exact ⟨x5.1, x5.2.1, fun a ha => ⟨h.feeds hw (x5.2.2 a ha).1, (h.fields ((x5.2.2 a ha).1.1.trans hw)).2.1 ▸ (x5.2.2 a ha).2⟩⟩
  case Pick l p =>
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := x5
    rw [← h.shown y3] at y4 y5 y6
    refine ⟨y1, y2, y3.trans_le h.publics.length_le, y4, y5, y6, fun a ha => h.feeds hw (y7 a ha), ?_⟩
    rwa [List.map_congr_left fun a ha => by rw [(h.fields ((y7 a ha).1.trans hw)).2.1]]
theorem stepOk (hr : Batch.rounds P ≤ Batch.rounds Q) {p : ℕ} (hp : p < P.steps.val.length)
    (hb : ∀ n, (Batch.step P p).ring = .L n → checkBits Q = checkBits P) (hf : P.folds.val = [])
    (ok : ∀ w < P.nodes.val.length, NodeOk P w) (x : StepOk P p) : StepOk Q p := by
  unfold StepOk at *
  simp only [h.step hp, h.terms, h.preparers, h.allTargets, h.isSome] at *
  generalize Batch.step P p = s at *
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19⟩ := x
  have masked : (∃ a o u, s.mask = some a ∧ s.out = some o ∧ s.public = some u ∧ (Batch.node P o.val).op = .Shown ∧ (Batch.node P o.val).ready = s.round) →
      ∃ a o u, s.mask = some a ∧ s.out = some o ∧ s.public = some u ∧ (Batch.node Q o.val).op = .Shown ∧ (Batch.node Q o.val).ready = s.round := by
    rintro ⟨a, o, u, y1, y2, y3, y4, y5⟩
    exact ⟨a, o, u, y1, y2, y3, (h.op (x14 o y2).1).trans y4, (h.ready (x14 o y2).1).trans y5⟩
  have sides : ∀ w ∈ dotWires s, w < P.nodes.val.length := fun w hw => by
    obtain ⟨d, hd, hw⟩ := List.mem_flatMap.1 hw
    have a := x9 d (by simpa using hd)
    rcases List.mem_cons.1 hw with rfl | hw
    · exact a.1.2.2.2.2.1
    · cases e : s.inner with
      | none => rw [e] at hw; obtain rfl := List.mem_singleton.1 hw; exact (a.2.2.2 e).1
      | some i =>
        rw [e] at hw
        have b := x10 i e
        rcases List.mem_cons.1 hw with rfl | hw
        · exact b.2.2.1.2.2.2.2.1
        · obtain rfl := List.mem_singleton.1 hw; exact b.2.2.2.1
  have wide (y : WideStep P s) : WideStep Q s := by
    refine ⟨y.1, y.2.1, y.2.2.1, fun e => (y.2.2.2.1 e).imp id fun z => .inr (h.isSome ▸ z.resolve_left (by simp [hf])), fun a ha z => ?_,
      fun n e => hb n e ▸ y.2.2.2.2.2 n e⟩
    obtain ⟨r, i, z1, z2⟩ := z
    have lt := (x13 a ha).1.1
    rw [h.op lt] at z1
    exact y.2.2.2.2.1 a ha ⟨r, i, z1, (h.parts (drawn_lt (ok _ lt) z1).1).2.2.1 ▸ z2⟩
  refine ⟨x1.imp id (.imp wide id), x2, x3, x4, x5.trans hr, x6, x7, x8,
    fun d hd => ⟨h.dotFits (x9 d hd).1, (x9 d hd).2.1, (x9 d hd).2.2.1, fun e => h.sideOk ((x9 d hd).2.2.2 e)⟩,
    fun e he => ⟨(x10 e he).1, (x10 e he).2.1, h.dotFits (x10 e he).2.2.1, h.sideOk (x10 e he).2.2.2⟩,
    ⟨x11.1, fun a ha => ?_⟩, ⟨x12.1, fun a ha => ?_⟩, fun a ha => ⟨h.isWire (x13 a ha).1, ?_⟩,
    fun o ho => h.isWire (x14 o ho), fun u hu => ⟨h.isShown (x15 u hu).1, h.shown (x15 u hu).1.1 ▸ (x15 u hu).2⟩,
    fun f hf => ⟨h.formOk (x16 f hf).1, (x16 f hf).2.1, fun w hw => ?_⟩, x17, x18, ?_⟩
  · obtain ⟨y1, y2, y3, y4, y5, y6⟩ := x11.2 a ha
    exact ⟨y1, y2, y3, y4, h.isWire y5, h.ready y5.1 ▸ y6⟩
  · obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := x12.2 a ha
    exact ⟨y1, y2, h.isWire y3, h.isWire y4, h.op y3.1 ▸ y5, h.op y4.1 ▸ y6, h.ready y4.1 ▸ y7⟩
  · rw [h.op (x13 a ha).1.1]; exact (x13 a ha).2
  · rw [h.ready ((List.mem_append.1 hw).elim (reads_lt (x16 f hf).1) (sides w))]; exact (x16 f hf).2.2 w hw
  · generalize s.kind = k at *
    cases k <;> simp only at x19 ⊢ <;> try exact x19
    · exact ⟨x19.1, x19.2.1, x19.2.2.1, masked x19.2.2.2⟩
    · exact ⟨masked x19.1, x19.2⟩
    · obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, v, hv, y⟩ := x19
      exact ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, v, hv, h.isShown y⟩
theorem fits [Mode] {p : ℕ} (hp : p < P.steps.val.length) (ok : ∀ w < P.nodes.val.length, NodeOk P w) (x : Fits P p) : Fits Q p :=
  ⟨h.step hp ▸ x.1, fun v b hv hn => (h.tune v b).stepOk le_rfl hp (fun _ _ => by rw [bits_tuned, bits_tuned, h.isSome]) Build.vec_nil ok
    (x.2.1 v b (h.step hp ▸ hv) (h.step hp ▸ hn)), by
      obtain ⟨a, b, d, e, f⟩ := x.2.2
      unfold Trim; rw [h.step hp, h.firm, h.run]
      exact ⟨a, fun u hu => let y := b u hu; ⟨y.1.trans_le h.publics.length_le, h.shown y.1 ▸ y.2.1,
        fun q hq => h.step (hq.trans hp) ▸ y.2.2 q hq⟩, d,
        fun n o => let ⟨w, y, z⟩ := e n o; ⟨w, y.trans_le h.nodes, (h.fields y).1.trans z⟩, f⟩⟩
theorem «from» {w : ℕ} {u} (hw : w < P.nodes.val.length) (ok : NodeOk P w) (x : From P w u) : From Q w u := by
  obtain ⟨G, a, x1, x2⟩ := x
  exact ⟨G, a, (h.op hw).trans x1, (h.parts (drawn_lt ok x1).1).1.trans x2⟩
theorem spends {w : ℕ} (hw : w < P.nodes.val.length) (ok : ∀ w < P.nodes.val.length, NodeOk P w) (x : Spends P w) : Spends Q w :=
  x.imp (h.from hw (ok w hw)) fun ⟨b, x1, x2, x3, x4⟩ => ⟨b, (h.op hw).trans x1, h.ready hw ▸ x2, x3, h.from (x3.trans hw) (ok _ (x3.trans hw)) x4⟩
end Wider

end Refine.SeedEngine.Batch.Full
