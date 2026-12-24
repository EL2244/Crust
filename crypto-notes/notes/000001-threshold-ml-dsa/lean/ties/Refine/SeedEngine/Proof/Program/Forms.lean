import Refine.SeedEngine.Proof.Program.Places
/-! # The rules on rows, ties and numbers -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

section
variable {c c' : Program} {n : ℕ}
theorem most_mono {a b : List ℕ} (h : ∀ x ∈ a, x ∈ b) : most a ≤ most b := most_le fun x hx => le_most (h x hx)
theorem Extends.isWire (e : Extends c c') {w ring k} (x : IsWire c.plan w ring k) : IsWire c'.plan w ring k :=
  let f := e.node x.1; ⟨f.1, f.2.1.trans x.2.1, f.2.2.1 ▸ x.2.2⟩
theorem Extends.isShown (e : Extends c c') {w ring k} (x : IsShown c.plan w ring k) : IsShown c'.plan w ring k :=
  let f := e.shown x.1; ⟨f.1, f.2 ▸ x.2.1, f.2 ▸ x.2.2⟩
theorem Extends.formOk (e : Extends c c') {f ring k} (x : FormOk c.plan f ring k) : FormOk c'.plan f ring k :=
  ⟨fun s hs => let ⟨p, a, b⟩ := x.1 s hs
    ⟨p, e.isWire a, b.imp (fun y => ⟨y.1, y.2.1, e.isWire y.2.2⟩) fun y => ⟨y.1, y.2.1, y.2.2.1, e.isWire y.2.2.2⟩⟩,
    x.2.1, fun w hw => e.isWire (x.2.2 w hw)⟩
theorem Extends.readyOf (e : Extends c c') {f : Form} (hf : ∀ w ∈ reads f, w < c.plan.nodes.val.length) : readyOf c' f = readyOf c f :=
  congrArg most (List.map_congr_left fun w hw => congrArg (·.val) (e.node (hf w hw)).2.2.2.1)
theorem weighedOf_mono (h : Sound c n) (e : Extends c c') : weighedOf c ≤ weighedOf c' := by
  refine max_le_max (max_le_max le_rfl (most_mono fun x hx => ?_)) (most_mono fun x hx => ?_)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨s, List.mem_filter.2 ⟨e.lists.1.subset (List.mem_filter.1 hs).1, (List.mem_filter.1 hs).2⟩, rfl⟩
  · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨L, e.lists.2.2.1.subset hL, e.readyOf (h.lines L hL).2.2.2.2.1⟩
theorem LineFits.mono (h : Sound c n) (e : Extends c c') {L} (_ : L ∈ c.plan.lines.val) (hL : LineFits c L) : LineFits c' L := by
  refine ⟨fun w hw => e.has w (hL.1 w hw), ?_⟩
  have x := hL.2
  generalize L.slot = s at *
  cases s <;> simp only at x ⊢
  · obtain ⟨x1, x2, x3, x4, x5, x7, a, ha, x6⟩ := x
    exact ⟨x1, x2, x3, x4, x5, x7, a, ha, e.fixed.1 ▸ e.isWire x6⟩
  · obtain ⟨x1, x2, x3, x4⟩ := x
    refine ⟨x1, e.formOk x2, fun a ha => ⟨e.isWire (x3 a ha).1, ?_⟩, fun u hu => ⟨e.isShown (x4 u hu).1, ?_⟩⟩
    · rw [(e.node (x3 a ha).1.1).2.2.2.1]; exact (x3 a ha).2.trans (weighedOf_mono h e)
    · obtain ⟨s, hs, y⟩ := (x4 u hu).2
      exact ⟨s, e.lists.1.subset hs, y⟩
theorem Extends.tied (h : Sound c n) (e : Extends c c') {i : ℕ} (hi : i < c.plan.ties.val.length) : tied c'.plan i = tied c.plan i := by
  unfold Batch.tied
  rw [(e.tie hi).2]
  refine congrArg List.sum (List.map_congr_left fun w hw => congrArg (·.val) (e.node ?_).2.2.1)
  obtain ⟨v, h1, h2⟩ := h.ties _ (get_mem hi)
  unfold sides at hw; rw [h1] at hw
  obtain rfl : w = v.val := by simpa [nats] using hw
  exact h2
theorem NumbersFit.mono (h : Sound c n) (e : Extends c c') {x} (hx : NumbersFit c x) : NumbersFit c' x := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  refine ⟨x1, e.fixed.2 ▸ x2, fun b hb => ⟨e.has _ (x3 b hb).1, e.isWire (x3 b hb).2.1, ?_⟩, x4, ?_⟩
  · unfold Knows; rw [(e.node (x3 b hb).1.1).2.2.2.2.1]; exact (x3 b hb).2.2
  · generalize x.factors = y at *
    cases y <;> simp only at x5 ⊢
    · exact ⟨(e.tie x5.1).1, x5.2.1, by rw [e.tied h x5.1]; exact x5.2.2⟩
    · exact ⟨(e.factor x5.1).1, by rw [(e.factor x5.1).2]; exact x5.2⟩
/-- Rest holds after a step if it holds for the new lines, places, ties and numbers. -/
theorem Rest.grow (h : Sound c n) (e : Extends c c') (r : Rest c) (h1 : ∀ L ∈ c'.plan.lines.val, L ∈ c.plan.lines.val ∨ LineFits c' L)
    (h2 : ∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ ∀ f ∈ s.form, ∃ L ∈ c'.plan.lines.val, L.form = f ∧ Rowed s L)
    (h3 : ∀ t ∈ c'.plan.ties.val, t ∈ c.plan.ties.val ∨ ∀ w ∈ t.val, Has c w.val ∧ (node c.plan w.val).ring = .Residue)
    (h4 : ∀ x ∈ c'.plan.numbers.val, x ∈ c.plan.numbers.val ∨ NumbersFit c x) : Rest c' := by
  refine ⟨fun L hL => (h1 L hL).elim (fun o => (r.lines L o).mono h e o) id, fun s hs => (h2 s hs).elim (fun o f hf => ?_) id,
    fun t ht w hw => ?_, fun x hx => ((h4 x hx).elim (r.numbers x) id).mono h e⟩
  · obtain ⟨L, a, b⟩ := r.forms s o f hf
    exact ⟨L, e.lists.2.2.1.subset a, b⟩
  · have := (h3 t ht).elim (r.ties t) id w hw
    exact ⟨e.has _ this.1, (e.node this.1.1).2.1.trans this.2⟩
/-- A step that adds no line, tie, number or place with a form keeps Rest. -/
theorem Rest.mono (h : Sound c n) (e : Extends c c') (r : Rest c) (h1 : c'.plan.lines = c.plan.lines) (h2 : c'.plan.ties = c.plan.ties)
    (h3 : c'.plan.numbers = c.plan.numbers) (h4 : ∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ s.form = none) : Rest c' :=
  r.grow h e (fun _ a => .inl (h1 ▸ a)) (fun s a => (h4 s a).imp id fun o f hf => by rw [o] at hf; cases hf) (fun _ a => .inl (h2 ▸ a))
    fun _ a => .inl (h3 ▸ a)

/-! ## Forms -/
theorem le_readyOf {f : Form} {w : ℕ} (hw : w ∈ reads f) : (node c.plan w).ready.val ≤ readyOf c f := le_most (List.mem_map.2 ⟨w, hw, rfl⟩)
theorem head_mem {f : Form} (x : Named c f) : (formWires f)[0]! ∈ formWires f := get_mem (List.length_pos_iff.2 x.1)
theorem head_facts (h : Sound c n) {f : Form} (x : Named c f) : RingOk (head c f).ring ∧ (head c f).count.val ≤ n ∧
    (head c f).slot.val < c.plan.terms.slots.val ∧ readyOf c f ≤ n := by
  have := h.wire (x.2 _ (mem_reads (head_mem x))).1
  refine ⟨this.1, this.2.1, this.2.2.2.1, most_le fun r hr => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
  exact (h.wire (x.2 w hw).1).2.2.1
theorem formOk {f : Form} (x : Named c f) (y : Shaped c f) (z : Starred c f) (hp : f.products.val.length < cap) :
    FormOk c.plan f (head c f).ring (head c f).count.val :=
  ⟨fun s hs => (z.2 s hs).1, hp, fun w hw => ⟨(x.2 w (mem_reads hw)).1, (y w hw).1, congrArg (·.val) (y w hw).2.1⟩⟩
theorem round_val (h : Sound c n) {f : Form} (x : Named c f) (kind : Kind) (U : U32) {after : Usize} (ha : after.val + 1 < 2 ^ 32) :
    (sends c kind f U after).round.val = max (readyOf c f) after.val + 1 :=
  word_val (by have := (head_facts h x).2.2.2; have := h.small; omega)
theorem plainly_sends (h : Sound c n) {f : Form} (x : Named c f) {kind : Kind} {U : U32} {after : Usize} (y : Sendable c kind f U after)
    (hk : kind = .Kept ∨ kind = .Open) (hp : f.products.val.length < cap) (ha : after.val + 1 < 2 ^ 32) : Plainly c (sends c kind f U after) := by
  have z := head_facts h x
  refine ⟨z.1, ⟨rfl, rfl, vec_nil, vec_nil, rfl⟩, z.2.2.1, ?_, fun k e => ?_, ?_⟩
  · rintro _ ⟨⟩
    refine ⟨formOk x y.1 y.2.2.2 hp, x.1, fun w hw => ?_⟩
    rw [round_val h x kind U ha]
    exact Nat.lt_succ_of_le ((le_readyOf hw).trans (le_max_left ..))
  · have e' : (if _ then some (head c f).slot else none) = some k := e
    split at e'
    · rename_i o
      exact ⟨(Option.some.inj e').symm, o.1, congrArg (·.val) o.2.2.2, rfl, o.2.2.1.imp id (Or.imp And.left id), hk⟩
    · cases e'
  · refine .inr ⟨hk, iff_of_false nofun y.2.2.2.1, fun e => .inl (y.2.2.1.resolve_left ?_)⟩
    rw [e]; nofun
theorem whole_slot {f : Form} {kind : Kind} {U : U32} {after : Usize} (y : Sendable c kind f U after)
    (r : (head c f).ring = .K ∨ (head c f).ring = .F ∨ (head c f).ring = .P ∨ (head c f).ring = .Large) : (head c f).slot.val = 0 := by
  refine y.2.2.1.resolve_left fun o => ?_
  have e' : (if _ then some (head c f).slot else none).isSome = true := o
  split at e'
  · rename_i o
    rcases o.2.2.1 with a | ⟨a, -⟩ | ⟨_, a⟩ <;> rcases r with b | b | b | b <;> rw [a] at b <;> cases b
  · cases e'
theorem le_weighedOf {s : Step} (hs : s ∈ c.plan.steps.val) (hk : ∀ v, s.kind ≠ .Loose v) : s.round.val ≤ weighedOf c :=
  le_trans (le_trans (le_most (l := (c.plan.steps.val.filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val))
    (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, by simpa using hk⟩, rfl⟩)) (le_max_right ..)) (le_max_left ..)
theorem lines_addLine (h : Sound c n) (ring : Ring) (count : Usize) (f : Form) (w u slot rule) : (addLine ring count f w u slot rule c).plan.lines.val =
    c.plan.lines.val ++ [⟨ring, count, f, w, u, slot, ruled rule, none, vec [], 0#usize⟩] :=
  snoc_val _ (by have := h.lines_le; have := h.small; omega)

theorem opened_good (h : Sound c n) (g : Core c) (r : Rest c) {f : Form} (x : Named c f) (U : U32) (after : Usize) (rule : ℕ)
    (h1 : n + (head c f).count.val + after.val + f.products.val.length + 4 < 2 ^ 32 - 2 ^ 20) (ok : (opened f U after rule c).2.refused = false) :
    Core (opened f U after rule c).2 ∧ Rest (opened f U after rule c).2 := by
  set s := sends c .Open f U after
  set d := need c (Sendable c .Open f U after)
  have z := head_facts h x
  have rv : s.round.val = _ := round_val h x .Open U (by omega)
  have hd : Sound d n := h.need _
  obtain ⟨W, x1, x2, x3, x4, x5, x6, x7, x8⟩ := told_facts hd s z.1 (by show n + (head c f).count.val + 2 < _; omega) (by omega)
  have k := x8.1 ok
  have y : Sendable c .Open f U after := (refused_need.1 k.1).2
  have p : Plainly d s := (plainly_sends h x y (.inr rfl) (by unfold cap; omega) (by omega)).wider (.refl _)
  have s1 : Sound (told s d).2 (n + (head c f).count.val + after.val + 3) :=
    hd.told (by omega) s z.1 (by show n + (head c f).count.val + 2 ≤ _; omega) ⟨by omega, rfl, vec_nil, vec_nil, rfl⟩
  have e1 : Extends c (told s d).2 := (extends_need h _).trans (extends_told hd s rfl)
  have e2 := extends_addLine s1 s.ring s.count f none (some (told s d).1.2) (some s.slot) rule
  have l := lines_addLine s1 s.ring s.count f none (some (told s d).1.2) (some s.slot) rule
  refine ⟨((g.need _).told hd s p (by show n + (head c f).count.val + 2 < _; omega) (by omega) ok ⟨rfl, rfl⟩
    (.inr (.inl ⟨rfl, fun e => by cases e⟩))).addLine s1 .., r.grow h (e1.trans e2) (fun L hL => ?_) (fun t ht => ?_) (fun _ a => .inl a) fun _ a => .inl a⟩
  · rcases List.mem_append.1 (l ▸ hL) with o | o
    · exact .inl o
    · obtain rfl := List.mem_singleton.1 o
      refine .inr ⟨fun w hw => (e1.trans e2).has w (x.2 w (by simpa using hw)), whole_slot y, ?_, fun _ e => (by cases e), ?_⟩
      · exact (e1.trans e2).formOk (formOk (f := f) x y.1 y.2.2.2 (by unfold cap; show f.products.val.length < _; omega))
      · rintro _ ⟨⟩
        exact ⟨⟨by show _ < (told s d).2.plan.publics.val.length; omega, congrArg Shown.ring x5, congrArg (·.count.val) x5, not_given x5⟩,
          _, x2 ▸ List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩
  · rcases List.mem_append.1 (x2 ▸ ht) with o | o
    · exact .inl o
    · obtain rfl := List.mem_singleton.1 o
      exact .inr fun _ e => ⟨_, l ▸ List.mem_append_right _ (List.mem_singleton_self _), Option.some.inj (show some f = some _ from e),
        rfl, rfl, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
end

section
variable {c c' : Program} {n : ℕ}
theorem keep_good (h : Sound c n) (g : Core c) (r : Rest c) {f : Form} (x : Named c f) (U : U32) (after : Usize)
    (h1 : n + (head c f).count.val + room (head c f).ring (head c f).count.val + after.val + f.products.val.length + 6 < 2 ^ 32 - 2 ^ 20)
    (ok : (keep f U after c).2.refused = false) : Core (keep f U after c).2 ∧ Rest (keep f U after c).2 := by
  set s := sends c .Kept f U after
  set d := need c (Sendable c .Kept f U after ∧ slotOf c s.ring = s.slot)
  have ek : keep f U after c = ((masked s .All 0#u32 d).1,
      addLine s.ring s.count f (some (masked s .All 0#u32 d).1) none (some s.slot) 0 (masked s .All 0#u32 d).2) := rfl
  rw [ek] at ok ⊢
  rw [addLine_refused] at ok
  have z := head_facts h x
  have rv : s.round.val = _ := round_val h x .Kept U (by omega)
  have hd : Sound d n := h.need _
  have b1 : n + room s.ring s.count.val + s.count.val + 4 < 2 ^ 32 - 2 ^ 20 := by
    show n + room (head c f).ring (head c f).count.val + (head c f).count.val + 4 < _; omega
  obtain ⟨m, u, -, W, x1, x2, x3, -, x5, -, -, -, -, -, x11, x12⟩ := masked_facts hd s .All 0#u32 z.1 b1 (by omega)
  have y : Sendable c .Kept f U after := (refused_need.1 (x12.1 ok).1).2.1
  have p : Plainly d s := (plainly_sends h x y (.inl rfl) (by unfold cap; omega) (by omega)).wider (.refl _)
  have s1 : Sound (masked s .All 0#u32 d).2 (n + s.count.val + room s.ring s.count.val + after.val + 4) :=
    hd.masked (by show n + (head c f).count.val + room (head c f).ring (head c f).count.val + after.val + 4 < _; omega) s .All 0#u32 z.1
      (by omega) ⟨by omega, rfl, vec_nil, vec_nil⟩
  have e1 : Extends c (masked s .All 0#u32 d).2 := (extends_need h _).trans (extends_masked hd s ..)
  have g1 := (g.need _).masked' hd s .All 0#u32 p b1 (by omega) ok (.inr ⟨rfl, rfl, fun e => by cases e⟩)
  have l1 : (masked s .All 0#u32 d).2.plan.lines = c.plan.lines ∧ (masked s .All 0#u32 d).2.plan.ties = c.plan.ties ∧
    (masked s .All 0#u32 d).2.plan.numbers = c.plan.numbers := ⟨masked_lines .., masked_ties .., masked_numbers ..⟩
  clear ok x12 ek
  generalize masked s .All 0#u32 d = a at *
  have e2 := extends_addLine s1 s.ring s.count f (some a.1) none (some s.slot) 0
  have l := lines_addLine s1 s.ring s.count f (some a.1) none (some s.slot) 0
  have na : node a.2.plan a.1.val = _ := x2 ▸ x11
  have lt : a.1.val < a.2.plan.nodes.val.length := by omega
  have mem : ({ s with mask := some m, «public» := some u, out := some a.1 } : Step) ∈ a.2.plan.steps.val := by rw [x5]; simp
  refine ⟨g1.addLine s1 .., r.grow h (e1.trans e2) (fun L hL => ?_) (fun t ht => ?_) (fun _ a => .inl (by rwa [addLine_ties, l1.2.1] at a))
    fun _ a => .inl (by rwa [addLine_numbers, l1.2.2] at a)⟩
  · rw [l, l1.1] at hL
    rcases List.mem_append.1 hL with o | o
    · exact .inl o
    · obtain rfl := List.mem_singleton.1 o
      refine .inr ⟨fun w hw => ?_, whole_slot y, ?_, ?_, fun _ e => (by cases e)⟩
      · rcases List.mem_append.1 hw with o | o
        · exact (e1.trans e2).has w (x.2 w o)
        · obtain rfl : w = a.1.val := by simpa using o
          refine ⟨lt, fun t ht _ e => ?_⟩
          rw [addLine_steps, x5] at ht
          rcases List.mem_append.1 ht with o | o
          · obtain ⟨v, e1, e2⟩ := Option.map_eq_some_iff.1 e
            have := (h.steps t o).2.2.2.2 v e1
            change v.val < d.plan.nodes.val.length at this
            omega
          · obtain rfl := List.mem_singleton.1 o
            have : m.val = a.1.val := Option.some.inj e
            omega
      · exact (e1.trans e2).formOk (formOk (f := f) x y.1 y.2.2.2 (by unfold cap; show f.products.val.length < _; omega))
      · rintro _ ⟨⟩
        have n1 : (node a.2.plan a.1.val).ring = s.ring := by rw [na]
        have n2 : (node a.2.plan a.1.val).count.val = s.count.val := by rw [na]
        have n3 : (node a.2.plan a.1.val).ready.val = s.round.val := by rw [na]
        exact ⟨⟨lt, n1, n2⟩, n3.trans_le (le_weighedOf (c := addLine s.ring s.count f (some a.1) none (some s.slot) 0 a.2) mem (fun v e => by cases e) :)⟩
  · rw [addLine_steps, x5] at ht
    rcases List.mem_append.1 ht with o | o
    · exact .inl o
    · obtain rfl := List.mem_singleton.1 o
      exact .inr fun _ e => ⟨_, by rw [l]; exact List.mem_append_right _ (List.mem_singleton_self _), Option.some.inj (show some f = some _ from e),
        rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

/-- A wire that a local operation or the caller gives. -/
theorem local_core (h : Sound c n) (g : Core c) (p : Prop) (x : Node) (h1 : ∀ r a, x.op ≠ .Drawn r a) (h2 : x.op ≠ .Shown)
    (hx : ∀ P, Wider c.plan P → node P c.plan.nodes.val.length = x → NodeOk P c.plan.nodes.val.length)
    (h3 : ∀ r a, x.op ≠ .Second r a := by nofun) : Core (addNode x (need c p)).2 :=
  (g.need p).addNode (h.need p) x h1 h2 (hx _ (wider_addNode (h.need p) x) (node_addNode (h.need p) x).2.1) fun r a e => absurd e (h3 r a)
theorem feeds {P : Plan} (W : Wider c.plan P) {x : Node} (e : node P c.plan.nodes.val.length = x) {a : Wire} (ha : Has c a.val)
    (h1 : (wire c a).ring = .Bit) (h2 : (wire c a).ready.val ≤ x.ready.val) (h3 : ∀ j, x.known.val.testBit j → (wire c a).known.val.testBit j) :
    Feeds P c.plan.nodes.val.length a.val := by
  have f := W.fields ha.1
  unfold Feeds
  rw [e, f.1, f.2.2.1, f.2.2.2.1]
  exact ⟨ha.1, h1, h2, h3⟩
theorem fold_bits {α : Type} (k : α → U32) (l : List α) (s : U32) {j : ℕ} (e : (l.foldl (fun a x => a &&& k x) s).val.testBit j) :
    s.val.testBit j ∧ ∀ x ∈ l, (k x).val.testBit j := by
  induction l generalizing s with
  | nil => exact ⟨e, by simp⟩
  | cons y l ih =>
    have := ih _ e
    simp only [UScalar.val_and, Nat.testBit_and, Bool.and_eq_true] at this
    exact ⟨this.1.1, List.forall_mem_cons.2 ⟨this.1.2, this.2⟩⟩
theorem others_val (t : Valid c.plan.terms) {U : U32} (a : Within U (holders c)) :
    U.val < 2 ^ c.plan.terms.n.val ∧ (knows c (.One U)).val = 2 ^ c.plan.terms.n.val - 1 - U.val := by
  have : 2 ^ c.plan.terms.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) t.2.2.1
  have p : 0 < 2 ^ c.plan.terms.n.val := Nat.two_pow_pos _
  have hv : (holders c).val = 2 ^ c.plan.terms.n.val - 1 := set_val (by omega)
  unfold Within at a
  rw [hv, Nat.and_two_pow_sub_one_eq_mod] at a
  have lt : U.val < 2 ^ c.plan.terms.n.val := a ▸ Nat.mod_lt _ p
  refine ⟨lt, ?_⟩
  have e : (~~~U).val = 2 ^ 32 - 1 - U.val := BitVec.toNat_not
  rw [knows, UScalar.val_and, hv, e, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨k, hk⟩ : 2 ^ c.plan.terms.n.val ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by have := t.2.2.1; omega)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by rcases k with _ | k <;> simp at hk ⊢⟩
  rw [show 2 ^ 32 - 1 - U.val = (2 ^ c.plan.terms.n.val - 1 - U.val) + 2 ^ c.plan.terms.n.val * k by rw [hk, Nat.mul_succ]; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
theorem withPublic_core (h : Sound c n) (g : Core c) {a : Wire} {p : Public} {op : Op} (ho : op = .And a p ∨ op = .Flip a p) (ha : Has c a.val)
    (hp : p.val < c.plan.publics.val.length) (ok : (withPublic a p op c).2.refused = false) : Core (withPublic a p op c).2 := by
  have k := refused_addNode.1 ok
  have y := (refused_need.1 k.1).2
  have u := h.publics _ (get_mem hp)
  have v := h.wire ha.1
  have hs := h.small
  have t : (word (max (wire c a).ready.val (shown c.plan p.val).ready.val)).val = _ :=
    word_val (by have : (wire c a).ready.val ≤ n := v.2.2.1; have : (shown c.plan p.val).ready.val ≤ n := u.2.2; omega)
  refine local_core h g _ _ (by rcases ho with rfl | rfl <;> nofun) (by rcases ho with rfl | rfl <;> nofun) (fun P W e => ?_)
    (by rcases ho with rfl | rfl <;> nofun)
  have f := feeds W e ha y.1.1 (by rw [t]; omega) fun _ => id
  have s : IsShown P p.val .Bit (shown c.plan p.val).count.val ∧ (shown P p.val).ready.val ≤ (word (max (wire c a).ready.val (shown c.plan p.val).ready.val)).val :=
    ⟨W.isShown ⟨hp, y.2, rfl, Proof.not_picks (by simp [y.2])⟩, by rw [W.shown hp, t]; omega⟩
  unfold NodeOk
  simp only [e]
  refine ⟨ok_bit.up, k.2, by unfold cap; have : (shown c.plan p.val).count.val ≤ n := u.2.1; omega, W.terms ▸ (h.need _).slotOf_lt _, ?_⟩
  rcases ho with rfl | rfl <;> exact ⟨trivial, ⟨f, (W.fields ha.1).2.1.trans y.1.2.1⟩, s⟩
end

end Refine.SeedEngine.Batch.Build
