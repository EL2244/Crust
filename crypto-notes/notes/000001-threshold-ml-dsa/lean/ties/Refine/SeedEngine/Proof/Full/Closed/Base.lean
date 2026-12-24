import Refine.SeedEngine.Proof.Full.Rules.Places
import Refine.SeedEngine.Proof.Full.Firm
/-! # The steps of finish: what they keep -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Closed
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card Makes addNode addShown addStep addLine told bare knows one upto word_val vec_val snoc_val vec_nil
  need_refused le_most most_le afterOf ownersOf opening roundsOf)

variable [M : Mode]
/-- Firm, and the rules of a batch as long as the program is not refused. -/
def Good (c : Program) (n : ℕ) : Prop :=
  Firm c n ∧ (c.refused = false → Core c ∧ Rest c ∧ c.plan.run = false ∧ ∀ G ∈ c.plan.regions.val, plainUse G.stream = G.stream)
/-- The stream and the unit of each region meet p. -/
def Streams (p : Use → program.Unit → Prop) (c : Program) : Prop := c.refused = false → ∀ G ∈ c.plan.regions.val, p G.stream G.unit
abbrev NoBlind : Program → Prop := Streams fun u _ => u = .Source ∨ u = .Mask
/-- d only appends to c. -/
structure Grown (c d : Program) : Prop where
  holds : Holds' c d
  nodes : c.plan.nodes.val <+: d.plan.nodes.val
  lines : c.plan.lines.val <+: d.plan.lines.val
  same : d.plan.ties = c.plan.ties ∧ d.plan.numbers = c.plan.numbers ∧ d.plan.factors = c.plan.factors
  streams : ∀ r < c.plan.regions.val.length, (region d.plan r).stream = (region c.plan r).stream
  later : Newer c (d.plan.steps.val.drop c.plan.steps.val.length)
  refused : d.refused = false → c.refused = false
  firm : d.plan.firm = c.plan.firm ∧ d.wide = c.wide
/-- What each part of the link and the check gives. -/
structure Atom (c d : Program) (m : ℕ) : Prop where
  good : Good d m
  grown : Grown c d
  still : d.slot = c.slot ∧ d.plan.own_wires = c.plan.own_wires ∧ d.plan.weighed = c.plan.weighed ∧ d.plan.link = c.plan.link ∧
    d.plan.folds = c.plan.folds

variable {c d e : Program} {n m : ℕ}
theorem Good.mono (h : Good c n) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 22) : Good c m := ⟨h.1.mono hm hs, h.2⟩
omit M in
theorem Grown.refl (c : Program) : Grown c c :=
  ⟨⟨.refl _, fun _ => id, le_rfl, List.prefix_rfl, List.prefix_rfl⟩, List.prefix_rfl, List.prefix_rfl, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl,
    by rw [List.drop_length]; exact newer_nil c, id, rfl, rfl⟩
omit M in
theorem Grown.wider (h : Grown c d) : Wider c.plan d.plan := h.holds.wider
omit M in
theorem Grown.trans (h : Grown c d) (h' : Grown d e) : Grown c e := by
  refine ⟨⟨h.wider.trans h'.wider, fun w x => h'.holds.has w (h.holds.has w x), h.holds.reach.trans h'.holds.reach,
    h.holds.ties.trans h'.holds.ties, h.holds.factors.trans h'.holds.factors⟩, h.nodes.trans h'.nodes, h.lines.trans h'.lines,
    ⟨h'.same.1.trans h.same.1, h'.same.2.1.trans h.same.2.1, h'.same.2.2.trans h.same.2.2⟩,
    fun r hr => (h'.streams r (hr.trans_le h.wider.regions)).trans (h.streams r hr), fun s hs => ?_, fun x => h.refused (h'.refused x),
    h'.firm.1.trans h.firm.1, h'.firm.2.trans h.firm.2⟩
  obtain ⟨t, ht⟩ := h'.wider.steps
  have l1 := h.wider.steps.length_le
  have l2 := h.nodes.length_le
  have l3 := h.wider.publics.length_le
  rw [← ht, List.drop_append_of_le_length l1, List.mem_append] at hs
  rcases hs with hs | hs
  · exact h.later s hs
  · have := h'.later s (by rw [← ht]; simpa using hs)
    exact ⟨fun w hw => l2.trans (this.1 w hw), fun u hu => l3.trans (this.2 u hu)⟩
omit M in
theorem Grown.node (h : Grown c d) {w : ℕ} (hw : w < c.plan.nodes.val.length) : node d.plan w = node c.plan w := prefix_get h.nodes hw
omit M in
theorem Grown.step (h : Grown c d) {p : ℕ} (hp : p < c.plan.steps.val.length) :
    p < d.plan.steps.val.length ∧ step d.plan p = step c.plan p := ⟨hp.trans_le h.wider.steps.length_le, h.wider.step hp⟩
omit M in
theorem Grown.isPlace (h : Grown c d) {p kind ring k} (x : IsPlace c.plan p kind ring k) : IsPlace d.plan p kind ring k := by
  obtain ⟨a, b⟩ := h.step x.1
  exact ⟨a, by rw [b]; exact x.2⟩
omit M in
theorem Grown.isGiven (h : Grown c d) {w k} (x : IsGiven c.plan w k) : IsGiven d.plan w k :=
  ⟨h.wider.isWire x.1, by rw [h.node x.1.1]; exact x.2⟩
theorem Atom.refl (h : Good c n) : Atom c c n := ⟨h, .refl c, rfl, rfl, rfl, rfl, rfl⟩
theorem Atom.trans (h : Atom c d n) (h' : Atom d e m) : Atom c e m :=
  let ⟨a1, a2, a3, a4, a5⟩ := h.still; let ⟨b1, b2, b3, b4, b5⟩ := h'.still
  ⟨h'.good, h.grown.trans h'.grown, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩
theorem Atom.mono (h : Atom c d n) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 22) : Atom c d m := ⟨h.good.mono hm hs, h.grown, h.still⟩
theorem Atom.ok (h : Atom c d n) (ok : d.refused = false) : c.refused = false := h.grown.refused ok
theorem Atom.core (h : Atom c d n) (ok : d.refused = false) : Core d := (h.good.2 ok).1
omit M in
theorem region_mem {P : Plan} {G : Region} (h : G ∈ P.regions.val) : ∃ r < P.regions.val.length, region P r = G :=
  let ⟨r, hr, e⟩ := List.getElem_of_mem h; ⟨r, hr, (Proof.region_eq hr).symm.trans e⟩
omit M in
/-- The streams of all regions have the property p if those of the new ones have it. -/
theorem Grown.streams_all (h : Grown c d) {p : Use → program.Unit → Prop} (h0 : ∀ G ∈ c.plan.regions.val, p G.stream G.unit)
    (h1 : ∀ r, c.plan.regions.val.length ≤ r → r < d.plan.regions.val.length → p (region d.plan r).stream (region d.plan r).unit) :
    ∀ G ∈ d.plan.regions.val, p G.stream G.unit := fun G hG => by
  obtain ⟨r, hr, rfl⟩ := region_mem hG
  by_cases o : r < c.plan.regions.val.length
  · rw [h.streams r o, (h.wider.parts o).2.2.1]; exact h0 _ (mem_get o)
  · exact h1 r (by omega) hr
theorem atom_of {N U T L} (h : Good c n) (f : Firm d m) (a : Appends c d N U T L) (x : Newer c T)
    (k : d.refused = false → Core c → Core d ∧ (∀ l ∈ L, LineFits d l) ∧
      (∀ s ∈ T, ∀ f ∈ s.form, (∀ w ∈ reads f ++ dotWires s ++ nats s.parts.val, Own d w) ∧
        (s.inner = none → ∃ l ∈ L, l.form = f ∧ l.dot = s.dot ∧ l.parts = s.parts ∧ Build.Rowed s l)) ∧
      ∀ r, c.plan.regions.val.length ≤ r → r < d.plan.regions.val.length → plainUse (region d.plan r).stream = (region d.plan r).stream) :
    Atom c d m := by
  obtain ⟨a1, a2, a3, -, a5, a6, a7, a8, -⟩ := a.same
  have G : Grown c d := ⟨a.holds h.1 x, a.nodes ▸ List.prefix_append .., a.lines ▸ List.prefix_append .., ⟨a1, a2, a3⟩, a.streams,
    by rw [a.steps, List.drop_left]; exact x, a.refused, a.firm, a.wide⟩
  refine ⟨⟨f, fun ok => ?_⟩, G, a.modes.1, a5, a6, a7, a8⟩
  obtain ⟨g, r, b, s⟩ := h.2 (a.refused ok)
  obtain ⟨k1, k2, k3, k4⟩ := k ok g
  exact ⟨k1, r.append h.1 a x k2 k3, a.wider.run.trans b, G.streams_all (p := fun u _ => plainUse u = u) s k4⟩
omit M in
theorem Streams.grown {p} (nb : Streams p c) (h : Grown c d) (k : d.refused = false → ∀ r, c.plan.regions.val.length ≤ r →
    r < d.plan.regions.val.length → p (region d.plan r).stream (region d.plan r).unit) : Streams p d :=
  fun ok => h.streams_all (nb (h.refused ok)) (k ok)
omit M in
theorem Streams.same {p} (nb : Streams p c) (h : Grown c d) (e : d.plan.regions = c.plan.regions) : Streams p d :=
  nb.grown h fun _ _ _ _ => by rw [e] at *; omega

/-- The same program with another slot, first own wire, round of weights, link, list of check rings and mark. -/
def retag (c : Program) (s x y : Usize) (l : Option Link) (f : alloc.vec.Vec Folds) (b : Bool) : Program :=
  { c with slot := s, plan.own_wires := x, plan.weighed := y, plan.link := l, plan.folds := f, refused := b }
theorem retag_spec (h : Good c n) {s : Usize} (x y l) {f b} (hs : s = c.slot ∨ s.val = 0) (hf : f.val.length ≤ n)
    (hb : b = false → c.refused = false) : Good (retag c s x y l f b) n ∧ Grown c (retag c s x y l f b) := by
  have s1 : 0 < c.plan.terms.slots.val := h.1.terms.2.2.2.2.1
  have W : Wider c.plan (retag c s x y l f b).plan :=
    ⟨rfl, rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, fun _ _ => ⟨rfl, le_rfl, rfl⟩, rfl⟩
  have H : Holds' c (retag c s x y l f b) := ⟨W, fun _ => id, le_rfl, List.prefix_rfl, List.prefix_rfl⟩
  have F := h.1
  have L := F.lengths
  refine ⟨⟨⟨F.small, F.terms, ?_, F.position, ⟨L.1, L.2.1, L.2.2.1, L.2.2.2.1, hf, L.2.2.2.2.2⟩, F.sums, F.nodes, F.publics,
    fun x hx => let y := F.steps x hx; ⟨y.1, y.2.1, y.2.2.1, fun z => y.2.2.2.1 (hb z), y.2.2.2.2⟩,
    F.lines, F.ties, F.numbers, F.factors, F.regions, F.checks, F.grown, F.ahead, F.rounds, F.mode, F.forced, F.stars, F.extra, F.wide⟩, fun ok => ?_⟩,
    H, List.prefix_rfl, List.prefix_rfl, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, (Grown.refl c).later, hb, rfl, rfl⟩
  · rcases hs with rfl | hs
    · exact F.slot
    · exact hs.trans_lt (by norm_num)
  · obtain ⟨g, r, k⟩ := h.2 (hb ok)
    refine ⟨(g.same (d := retag c s x y l f b) rfl rfl rfl rfl rfl rfl rfl ?_ g.checks (fun z => ⟨(g.batch z).1, (g.batch z).2.1, (g.batch z).2.2.1⟩)).2,
      r.grow F H (fun a ha => ⟨a, ha, .refl a⟩) (fun a ha => .inl ⟨a, ha, .refl a⟩) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl)
        fun a ha => .inl ⟨a, ha, _, _, rfl⟩, k⟩
    rcases hs with rfl | hs
    · exact g.slot
    · exact hs.trans_lt s1

/-- Wire w stands after round r and stays. -/
def Stays (c : Program) (w r : ℕ) : Prop := Own c w ∧ (node c.plan w).ready.val ≤ r ∧
  ∀ G a, (node c.plan w).op = .Drawn G a → From c.plan w .Source ∨ From c.plan w .Mask
theorem From.mono (g : Core c) (e : Grown c d) {w u} (hw : w < c.plan.nodes.val.length) (h : From c.plan w u) : From d.plan w u :=
  e.wider.from hw (g.nodes w hw) h
theorem Stays.mono (g : Core c) (e : Grown c d) {w r} (h : Stays c w r) : Stays d w r := by
  refine ⟨e.holds.has w h.1, by rw [e.node h.1.lt]; exact h.2.1, fun G a hG => ?_⟩
  rw [e.node h.1.lt] at hG
  exact (h.2.2 G a hG).imp (From.mono g e h.1.lt) (From.mono g e h.1.lt)
omit M in
theorem Stays.le {w r r'} (h : Stays c w r) (hr : r ≤ r') : Stays c w r' := ⟨h.1, h.2.1.trans hr, h.2.2⟩
theorem Stays.of (g : Core c) (nb : ∀ G ∈ c.plan.regions.val, G.stream = .Source ∨ G.stream = .Mask) {w r} (h : Own c w)
    (hr : (node c.plan w).ready.val ≤ r) : Stays c w r := by
  refine ⟨h, hr, fun G a hG => ?_⟩
  exact (nb _ (mem_get (drawn_lt (g.nodes w h.lt) hG).1)).imp (fun e => ⟨G, a, hG, congrArg plainUse e⟩) fun e => ⟨G, a, hG, congrArg plainUse e⟩

/-! ## Loops and lists -/
omit M in
theorem mapM_cons_run {α β : Type} (f : α → Makes β) (x : α) (l : List α) (c : Program) :
    (x :: l).mapM f c = ((f x c).1 :: (l.mapM f (f x c).2).1, (l.mapM f (f x c).2).2) := by
  rw [List.mapM_cons]; rfl
/-- A loop whose turns are parts that cost at most k and keep J. R holds of each result, and Q unless the program is refused. -/
theorem loop_atoms {α β : Type} (f : α → Makes β) (k top : ℕ) (J : Program → Prop) (R : α → β → Prop) (Q : α → β → Program → Prop)
    (c0 : Program) (n0 : ℕ) (mono : ∀ x y d d', Core d → Grown d d' → Q x y d → Q x y d') (l : List α)
    (turn : ∀ x ∈ l, ∀ d m, n0 ≤ m → m + k ≤ top → Atom c0 d m → J d →
      Atom d (f x d).2 (m + k) ∧ J (f x d).2 ∧ R x (f x d).1 ∧ ((f x d).2.refused = false → Q x (f x d).1 (f x d).2)) :
    ∀ c n, n0 ≤ n → n + k * l.length ≤ top → Atom c0 c n → J c →
      Atom c (l.mapM f c).2 (n + k * l.length) ∧ J (l.mapM f c).2 ∧ List.Forall₂ R l (l.mapM f c).1 ∧
        ((l.mapM f c).2.refused = false → List.Forall₂ (fun x y => Q x y (l.mapM f c).2) l (l.mapM f c).1) := by
  induction l with
  | nil => exact fun c n _ _ h nb => ⟨.refl h.good, nb, .nil, fun _ => .nil⟩
  | cons x l ih =>
    intro c n h0 h1 h nb
    rw [List.length_cons, Nat.mul_succ] at h1
    obtain ⟨a, nb1, r1, q1⟩ := turn x (by simp) c n h0 (by omega) h nb
    obtain ⟨b, nb2, r2, q2⟩ := ih (fun y hy => turn y (by simp [hy])) _ (n + k) (by omega) (by omega) (h.trans a) nb1
    rw [mapM_cons_run, List.length_cons, Nat.mul_succ, show n + (k * l.length + k) = n + k + k * l.length by omega]
    exact ⟨a.trans b, nb2, .cons r1 r2, fun ok => .cons (mono _ _ _ _ (a.core (b.ok ok)) b.grown (q1 (b.ok ok))) (q2 ok)⟩
theorem forall₂_left {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {x} (hx : x ∈ a) : ∃ y ∈ b, R x y := by
  induction h with
  | nil => simp at hx
  | cons r _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, by simp, r⟩
    · obtain ⟨y, hy, r⟩ := ih hx; exact ⟨y, by simp [hy], r⟩
theorem forall₂_right {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {y} (hy : y ∈ b) : ∃ x ∈ a, R x y :=
  forall₂_left h.flip hy
theorem forall₂_both {α β : Type} {R Q : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) (k : List.Forall₂ Q a b) :
    List.Forall₂ (fun x y => R x y ∧ Q x y) a b := List.Forall₂.mp (fun _ _ r q => ⟨r, q⟩) h k
theorem forall₂_map {α β γ : Type} {f : α → γ} {g : β → γ} {a : List α} {b : List β} (h : List.Forall₂ (fun x y => g y = f x) a b) :
    b.map g = a.map f := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp [r, ih]
theorem forall₂_get {α β : Type} [Inhabited β] {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {i : ℕ} (hi : i < a.length) :
    R a[i] b[i]! := by
  rw [getElem!_pos b i (h.length_eq ▸ hi)]
  exact (List.forall₂_iff_get.1 h).2 i hi (h.length_eq ▸ hi)
theorem nats_words {l : List ℕ} (h1 : l.length < 2 ^ 32) (h2 : ∀ x ∈ l, x < 2 ^ 32) : nats (vec (l.map word)).val = l := by
  rw [vec_val (by simpa using h1)]
  simp only [nats, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => word_val (h2 x hx)

end Refine.SeedEngine.Batch.Full.Closed
