import Refine.SeedEngine.Proof.Program.Sound
import Refine.SeedEngine.Statement.Terms
/-! # Rules on wires and places survive when a plan grows -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- StepOk, once the list of rounds is long enough and the check ring over 2^n stands. -/
def Fits (P : Plan) (p : ℕ) : Prop := ∀ (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (u : alloc.vec.Vec Folds), (step P p).round.val ≤ v.val.length →
  (∀ n, (step P p).ring = .L n → n.val = checkBits { P with folds := u } ∧
    ((step P p).slot.val ≠ 0 → ∃ F ∈ u.val, F.by_slot.val ≠ [])) → StepOk { P with rounds := v, folds := u } p
/-- StepOk for a place with no dot, no part and no further mask. -/
def Bare (P : Plan) (p : ℕ) : Prop :=
  let s := step P p
  let c := s.count.val
  let masked := ∃ a o u, s.mask = some a ∧ s.out = some o ∧ s.public = some u ∧ (node P o.val).op = .Shown ∧ (node P o.val).ready = s.round
  let open' := s.mask = none ∧ s.out = none ∧ s.public.isSome
  (PlainRing s.ring ∨ WideStep P s) ∧ 0 < c ∧ c < cap ∧ 1 ≤ s.round.val ∧ s.round.val ≤ rounds P ∧ s.senders.val ≠ 0 ∧
  s.senders.val &&& preparers P = s.senders.val ∧ s.slot.val < P.terms.slots.val ∧
  s.dot = none ∧ s.inner = none ∧ s.parts.val = [] ∧ s.also.val = [] ∧
  (∀ a ∈ s.mask, IsWire P a.val s.ring c ∧ ((∃ r i, (node P a.val).op = .Drawn r i) ∨ ∃ b, (node P a.val).op = .Low b)) ∧
  (∀ o ∈ s.out, IsWire P o.val s.ring c) ∧
  (∀ u ∈ s.public, IsShown P u.val s.ring c ∧ (shown P u.val).ready = s.round) ∧
  (∀ f ∈ s.form, FormOk P f s.ring c ∧ formWires f ≠ [] ∧ ∀ w ∈ reads f, (node P w).ready.val < s.round.val) ∧
  (∀ k ∈ s.packed, k = s.slot ∧ 1 < P.terms.slots.val ∧ s.senders.val = preparers P ∧ s.form.isSome ∧
    (s.ring = .Bit ∨ s.ring = .Residue ∨ ∃ n, s.ring = .Z n) ∧ (s.kind = .Kept ∨ s.kind = .Open)) ∧
  (∀ v ∈ s.voids, ∃ k, s.kind = .Cut k) ∧ match s.kind with
  | .Input j => j.val < 32 ∧ s.senders.val = 2 ^ j.val ∧ s.form = none ∧ masked
  | .Note j => j.val < 32 ∧ s.senders.val = 2 ^ j.val ∧ s.form = none ∧ s.ring = .Residue ∧ open'
  | .Kept => masked ∧ (s.form = none → s.ring ≠ .Bit)
  | .Open => open' ∧ (s.form = none → s.ring ≠ .Bit)
  | .Loose t => t.val ∈ allTargets P ∧ (s.ring = .K ∨ s.ring = .F) ∧ s.form = none ∧ s.mask.isSome ∧ s.out = none ∧ s.public = none
  | .Sum => s.ring = .Residue ∧ s.form = none ∧ open'
  | .Cut k => s.ring = .Residue ∧ s.form = none ∧ open' ∧ 0 < k.group.val ∧ k.group.val ∣ c ∧ 0 < k.kept.val ∧ k.kept.val ≤ k.bits.val ∧
      k.bits.val ≤ 13 ∧ k.offset.val < 2 ^ 13 ∧ ∃ v ∈ s.voids, IsShown P v.val .Bit (c / k.group.val * (members s.senders.val).card)
theorem Bare.ok {P : Plan} {p : ℕ} (h : Bare P p) : StepOk P p := by
  unfold Bare StepOk at *
  generalize step P p = s at *
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19⟩ := h
  refine ⟨x1.imp_right .inl, x2, x3, x4, x5, x6, x7, x8, by simp [x9], by simp [x10], by simp [x11], by simp [x12], x13, x14, x15,
    fun f hf => ⟨(x16 f hf).1, fun _ => (x16 f hf).2.1, by simpa [dotWires, x9] using (x16 f hf).2.2⟩,
    fun k hk => let y := x17 k hk; ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1.imp_right (Or.imp_right .inl), y.2.2.2.2.2⟩, x18, ?_⟩
  generalize s.kind = k at *
  cases k <;> first | exact x19 | exact ⟨x19.1, x19.2.1, x19.2.2.1, .inl x19.2.2.2.1, x19.2.2.2.2⟩
theorem not_given {u : Shown} {r k t} (e : u = ⟨r, k, t, false⟩) : ¬ IsPicks u := by subst e; exact fun c => nomatch c.1
def Owned : Family → ℕ → Prop
  | .All, _ => False
  | .Known p _, j => j = p.val
  | .One V, j => V.val.testBit j = false
def From (P : Plan) (w : ℕ) (u : Use) : Prop := ∃ G a, (node P w).op = .Drawn G a ∧ (region P G.val).stream = u

structure Wider (P Q : Plan) : Prop where
  terms : Q.terms = P.terms
  parties : Q.parties = P.parties
  nodes : P.nodes.val.length ≤ Q.nodes.val.length
  node : ∀ w < P.nodes.val.length, node Q w = { node P w with output := (node Q w).output }
  steps : P.steps.val <+: Q.steps.val
  publics : P.publics.val <+: Q.publics.val
  regions : P.regions.val.length ≤ Q.regions.val.length
  region : ∀ r < P.regions.val.length, region Q r = { region P r with len := (region Q r).len, start := (region Q r).start } ∧
    (region P r).len.val ≤ (region Q r).len.val

theorem prefix_get {α : Type} [Inhabited α] {a b : List α} (h : a <+: b) {i : ℕ} (hi : i < a.length) : b[i]! = a[i]! := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

namespace Wider
variable {P Q R : Plan} (h : Wider P Q)
theorem refl (P : Plan) : Wider P P := ⟨rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, fun _ _ => ⟨rfl, le_rfl⟩⟩
include h
theorem step {p : ℕ} (hp : p < P.steps.val.length) : step Q p = step P p := prefix_get h.steps hp
theorem shown {p : ℕ} (hp : p < P.publics.val.length) : shown Q p = shown P p := prefix_get h.publics hp
theorem fields {w : ℕ} (hw : w < P.nodes.val.length) : let a := Batch.node P w; let b := Batch.node Q w
    b.ring = a.ring ∧ b.count = a.count ∧ b.ready = a.ready ∧ b.known = a.known ∧ b.slot = a.slot ∧ b.op = a.op ∧ b.sealed = a.sealed := by
  intro a b; have e : b = _ := h.node w hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
theorem parts {r : ℕ} (hr : r < P.regions.val.length) : let a := Batch.region P r; let b := Batch.region Q r
    b.stream = a.stream ∧ b.family = a.family ∧ b.unit = a.unit ∧ b.slot = a.slot ∧ a.len.val ≤ b.len.val := by
  intro a b; have e : b = _ := (h.region r hr).1
  refine ⟨?_, ?_, ?_, ?_, (h.region r hr).2⟩ <;> rw [e]
theorem trans (h' : Wider Q R) : Wider P R := by
  refine ⟨h'.terms.trans h.terms, h'.parties.trans h.parties, h.nodes.trans h'.nodes, fun w hw => ?_, h.steps.trans h'.steps,
    h.publics.trans h'.publics, h.regions.trans h'.regions, fun r hr => ⟨?_, (h.region r hr).2.trans (h'.region r (hr.trans_le h.regions)).2⟩⟩
  · rw [h'.node w (hw.trans_le h.nodes), h.node w hw]
  · rw [(h'.region r (hr.trans_le h.regions)).1, (h.region r hr).1]
theorem rounds (v u) : Wider { P with rounds := v, folds := u } { Q with rounds := v, folds := u } := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
theorem isWire {w ring k} (hw : IsWire P w ring k) : IsWire Q w ring k :=
  let f := h.fields hw.1; ⟨hw.1.trans_le h.nodes, f.1.trans hw.2.1, f.2.1 ▸ hw.2.2⟩
theorem isShown {w ring k} (hw : IsShown P w ring k) : IsShown Q w ring k :=
  ⟨hw.1.trans_le h.publics.length_le, h.shown hw.1 ▸ hw.2.1, h.shown hw.1 ▸ hw.2.2⟩
theorem starOk {ring k x s} (hs : StarOk P ring k x s) : StarOk Q ring k x s :=
  let ⟨p, a, b⟩ := hs
  ⟨p, h.isWire a, b.imp (fun y => ⟨y.1, y.2.1, h.isWire y.2.2⟩) fun y => ⟨y.1, y.2.1, y.2.2.1, h.isWire y.2.2.2⟩⟩
theorem formOk {f ring k} (hf : FormOk P f ring k) : FormOk Q f ring k :=
  ⟨fun s hs => h.starOk (hf.1 s hs), hf.2.1, fun w hw => h.isWire (hf.2.2 w hw)⟩
omit h in
theorem _root_.Refine.SeedEngine.Batch.FormOk.reads_lt {f ring k w} (hf : FormOk P f ring k) (hw : w ∈ reads f) : w < P.nodes.val.length := by
  rcases List.mem_append.1 hw with hw | hw
  · exact (hf.2.2 w hw).1
  · obtain ⟨s, hs, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨p, a, b⟩ := hf.1 s (by simpa using hs)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact b.elim (·.2.2.1) (·.2.2.2.1)
    · exact a.1
theorem fromSmall {w : ℕ} (hw : w < P.nodes.val.length) (ok : ∀ r a, (Batch.node P w).op = .Drawn r a → r.val < P.regions.val.length) :
    FromSmall Q w ↔ FromSmall P w := by
  unfold FromSmall
  rw [(h.fields hw).2.2.2.2.2.1]
  exact exists₂_congr fun r a => and_congr_right fun e => by rw [(h.parts (ok r a e)).2.2.1]
theorem knows {w j : ℕ} (hw : w < P.nodes.val.length) : Knows Q w j ↔ Knows P w j := by unfold Knows; rw [(h.fields hw).2.2.2.1]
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
  · have g := h.parts x5.1
    exact ⟨x5.1.trans_le h.regions, x5.2.1.trans g.2.2.2.2, x5.2.2.1, g.2.2.2.1 ▸ x5.2.2.2.1, g.2.2.1 ▸ x5.2.2.2.2⟩
  · have g := h.parts x5.1
    refine ⟨x5.1.trans_le h.regions, x5.2.1.trans g.2.2.2.2, x5.2.2.1, x5.2.2.2.1, ?_, g.2.2.1 ▸ x5.2.2.2.2.2⟩
    rw [(h.region _ x5.1).1]; exact x5.2.2.2.2.1
  · have g := h.fields (x5.2.1.trans hw)
    exact ⟨x5.1, x5.2.1, g.1 ▸ x5.2.2.1, g.2.1 ▸ x5.2.2.2.1, g.2.2.1 ▸ x5.2.2.2.2.1, x5.2.2.2.2.2⟩
  · exact ⟨x5.1, x5.2.1, fun a ha => same a (x5.2.2 a ha)⟩
  · exact ⟨x5.1, same _ x5.2.1, same _ x5.2.2⟩
  · exact ⟨x5.1, same _ x5.2⟩
  · exact ⟨x5.1, same _ x5.2.1, pub _ x5.2.2⟩
  · exact ⟨x5.1, same _ x5.2.1, pub _ x5.2.2⟩
  · exact ⟨x5.1, x5.2.1, fun a ha => ⟨h.feeds hw (x5.2.2 a ha).1, (h.fields ((x5.2.2 a ha).1.1.trans hw)).2.1 ▸ (x5.2.2 a ha).2⟩⟩
  · obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := x5
    rw [h.shown y3, List.map_congr_left fun a ha => by rw [(h.fields ((y7 a ha).1.trans hw)).2.1]]
    exact ⟨y1, y2, y3.trans_le h.publics.length_le, y4, y5, y6, fun a ha => h.feeds hw (y7 a ha), y8⟩
theorem sideOk {ring d v} (x : SideOk P ring d v) : SideOk Q ring d v :=
  let f := h.fields x.1; ⟨x.1.trans_le h.nodes, f.1.trans x.2.1, f.2.1 ▸ x.2.2⟩
theorem dotFits {ring d} (x : DotFits P ring d) : DotFits Q ring d := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, h.sideOk x.2.2.2.2⟩
omit h in
theorem dotWires_lt {s : Step} {w : ℕ} (x : ∀ d ∈ s.dot, DotFits P s.ring d ∧ (s.inner = none → SideOk P s.ring d d.right))
    (y : ∀ e ∈ s.inner, DotFits P .Short e ∧ SideOk P .Short e e.right) (hw : w ∈ dotWires s) : w < P.nodes.val.length := by
  obtain ⟨d, hd, hw⟩ := List.mem_flatMap.1 hw
  have a := x d (by simpa using hd)
  rcases List.mem_cons.1 hw with rfl | hw
  · exact a.1.2.2.2.2.1
  · cases e : s.inner with
    | none => rw [e] at hw; obtain rfl := List.mem_singleton.1 hw; exact (a.2 e).1
    | some i =>
      rw [e] at hw
      simp only [Option.elim_some, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      exacts [(y i e).1.2.2.2.2.1, (y i e).2.1]
theorem stepOk (hr : Batch.rounds P ≤ Batch.rounds Q) (hb : checkBits Q = checkBits P)
    (ok : ∀ w < P.nodes.val.length, ∀ r a, (Batch.node P w).op = .Drawn r a → r.val < P.regions.val.length) {p : ℕ} (hp : p < P.steps.val.length) (x : StepOk P p)
    (hf : (∃ F ∈ P.folds.val, F.by_slot.val ≠ []) → ∃ F ∈ Q.folds.val, F.by_slot.val ≠ [] := by exact id)
    (hk : Q.firm = P.firm := by rfl) : StepOk Q p := by
  unfold StepOk at *
  have e1 : preparers Q = preparers P := by unfold preparers; rw [h.parties]
  have e2 : allTargets Q = allTargets P := by unfold allTargets; rw [e1, h.parties]
  simp only [h.step hp, h.terms, e1, e2] at *
  generalize Batch.step P p = s at *
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19⟩ := x
  have masked : (∃ a o u, s.mask = some a ∧ s.out = some o ∧ s.public = some u ∧ (Batch.node P o.val).op = .Shown ∧ (Batch.node P o.val).ready = s.round) →
      ∃ a o u, s.mask = some a ∧ s.out = some o ∧ s.public = some u ∧ (Batch.node Q o.val).op = .Shown ∧ (Batch.node Q o.val).ready = s.round := by
    rintro ⟨a, o, u, y1, y2, y3, y4, y5⟩
    have f := h.fields (x14 o y2).1
    exact ⟨a, o, u, y1, y2, y3, f.2.2.2.2.2.1.trans y4, f.2.2.1.trans y5⟩
  refine ⟨x1.imp id (Or.imp_left fun y => ⟨y.1, y.2.1, y.2.2.1, fun a => (y.2.2.2.1 a).imp_right (Or.imp (And.imp_right hf) (hk ▸ ·)), fun a ha => (h.fromSmall (x13 a ha).1.1 (ok _ (x13 a ha).1.1)).not.2 (y.2.2.2.2.1 a ha),
    hb ▸ y.2.2.2.2.2⟩), x2, x3, x4, x5.trans hr, x6, x7, x8,
    fun d hd => let y := x9 d hd; ⟨h.dotFits y.1, y.2.1, y.2.2.1, fun e => h.sideOk (y.2.2.2 e)⟩,
    fun d hd => let y := x10 d hd; ⟨y.1, y.2.1, h.dotFits y.2.2.1, h.sideOk y.2.2.2⟩,
    ⟨x11.1, fun a ha => let y := x11.2 a ha; ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, h.isWire y.2.2.2.2.1,
      (h.fields y.2.2.2.2.1.1).2.2.1 ▸ y.2.2.2.2.2⟩⟩,
    ⟨x12.1, fun a ha => let y := x12.2 a ha; ⟨y.1, y.2.1, h.isWire y.2.2.1, h.isWire y.2.2.2.1,
      (h.fields y.2.2.1.1).2.2.2.2.2.1 ▸ y.2.2.2.2.1, (h.fields y.2.2.2.1.1).2.2.2.2.2.1 ▸ y.2.2.2.2.2.1,
      (h.fields y.2.2.2.1.1).2.2.1 ▸ y.2.2.2.2.2.2⟩⟩, fun a ha => ⟨h.isWire (x13 a ha).1, ?_⟩,
    fun o ho => h.isWire (x14 o ho), fun u hu => ⟨h.isShown (x15 u hu).1, h.shown (x15 u hu).1.1 ▸ (x15 u hu).2⟩,
    fun f hf => ⟨h.formOk (x16 f hf).1, (x16 f hf).2.1, fun w hw => ?_⟩, x17, x18, ?_⟩
  · rw [(h.fields (x13 a ha).1.1).2.2.2.2.2.1]; exact (x13 a ha).2
  · have lt := (List.mem_append.1 hw).elim (x16 f hf).1.reads_lt
      (dotWires_lt (fun d hd => ⟨(x9 d hd).1, (x9 d hd).2.2.2⟩) fun d hd => (x10 d hd).2.2)
    rw [(h.fields lt).2.2.1]; exact (x16 f hf).2.2 w hw
  · generalize s.kind = k at *
    cases k <;> simp only [hk] at x19 ⊢ <;> try exact x19
    · exact ⟨x19.1, x19.2.1, x19.2.2.1, masked x19.2.2.2⟩
    · exact ⟨masked x19.1, x19.2⟩
    · obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, v, hv, y⟩ := x19
      exact ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, v, hv, h.isShown y⟩
theorem fits (ok : ∀ w < P.nodes.val.length, ∀ r a, (Batch.node P w).op = .Drawn r a → r.val < P.regions.val.length) {p : ℕ}
    (hp : p < P.steps.val.length) (x : Fits P p) (hk : Q.firm = P.firm) : Fits Q p := fun v u hv hu =>
  have e : checkBits { Q with folds := u } = checkBits { P with folds := u } := by simp only [checkBits, hk]
  (h.rounds v u).stepOk le_rfl e ok hp (x v u (h.step hp ▸ hv) (h.step hp ▸ e ▸ hu)) id hk
theorem «from» {w : ℕ} {u} (hw : w < P.nodes.val.length) (ok : NodeOk P w) (x : From P w u) : From Q w u := by
  obtain ⟨G, a, x1, x2⟩ := x
  have : G.val < P.regions.val.length := by have := ok.2.2.2.2; simp only [x1] at this; exact this.1
  exact ⟨G, a, (h.fields hw).2.2.2.2.2.1.trans x1, (h.parts this).1.trans x2⟩
end Wider

end Refine.SeedEngine.Batch.Build
