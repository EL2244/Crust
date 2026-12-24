import Refine.NunatakCores.Proof.Layout.Tools
import Refine.NunatakCores.Proof.Layout.Passes.Finish
import Refine.NunatakCores.Proof.Layout.Batch
import Refine.NunatakCores.Proof.Layout.Wide
import Refine.NunatakCores.Proof.Circuit.Graded
/-! # A program that is not refused -/
noncomputable section
namespace Refine.NunatakCores.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Refine.SeedEngine.Batch.Build (Call May Here IsBits Shaped Panel Admits card)
abbrev Inside := Batch.Build.Within

/-- The profile, the roles, the ties that wait for numbers, and a bound on the numbers of each dealer. -/
structure Ghost where
  p : Profile
  r : Roles
  k : ℕ
  B : ℕ → ℕ
/-- More than 2f preparers, with the signers among them and an order that lists enough of them, each once. -/
structure Crew (p : Profile) (r : Roles) : Prop where
  count : 2 * p.f.val < (members r.preparers.val).card
  signers : r.signers.val ≠ 0 ∧ members r.signers.val ⊆ members r.preparers.val
  order : (nats r.order.val).Nodup ∧ ∀ j ∈ nats r.order.val, j ∈ members r.preparers.val
  deals : Deals p r
/-- The present slot, and a bound on all rounds. -/
class Sl where
  s : ℕ
  cap : ℕ
  big : 2 ≤ cap
/-- A bound on the rounds of the wires at hand. -/
class Dp where
  t : ℕ
  one : 1 ≤ t
def ExtJ (J : ℕ → Prop) (c c' : circuit.Builder) : Prop := Proof.ExtJ J c c'
abbrev Ext := ExtJ fun _ => False
variable [Sl]
/-- Bits lie in the present slot and stand by round t, and residues lie in slot 0. -/
def LiveAt (t : ℕ) (c : circuit.Builder) (w : Wire) : Prop := Proof.Live c w ∧
  ((node c.P w.val).ring = .Bit → (node c.P w.val).slot.val = Sl.s ∧ (node c.P w.val).ready.val ≤ t) ∧
  ((node c.P w.val).ring = .Residue → (node c.P w.val).slot.val = 0)
def BitsAt (t k : ℕ) (c : circuit.Builder) (w : Wire) : Prop :=
  LiveAt t c w ∧ IsWire c.P w.val .Bit k ∧ (node c.P w.val).ready.val ≤ latest c.P
abbrev Live [Dp] := LiveAt Dp.t
abbrev Bits [Dp] := BitsAt Dp.t
section
variable {J : ℕ → Prop} {a b c c' : circuit.Builder} {t u k : ℕ} {w : Wire}
omit [Sl] in
theorem ExtJ.grows (h : ExtJ J c c') : Grows c.P c'.P := Proof.ExtJ.grows h
omit [Sl] in
theorem Ext.grows (h : Ext c c') : Grows c.P c'.P := Proof.ExtJ.grows h
omit [Sl] in
theorem ExtJ.trans (x : ExtJ J a b) (y : ExtJ J b c) : ExtJ J a c := Proof.ExtJ.trans x y
omit [Sl] in
theorem Ext.trans (x : Ext a b) (y : Ext b c) : Ext a c := Proof.ExtJ.trans x y
omit [Sl] in
theorem Ext.refl (c) : Ext c c := Proof.Ext.refl c
omit [Sl] in
theorem Ext.any (h : Ext c c') : ExtJ J c c' := Proof.Ext.any h
theorem ExtJ.live (h : ExtJ J c c') (l : LiveAt t c w) : LiveAt t c' w := by
  have e := (h.1.nodes.2 _ l.1.1.1).1
  refine ⟨Proof.ExtJ.live h l.1, ?_⟩
  rw [show node c'.P w.val = _ from e]; exact l.2
theorem Ext.live (h : Ext c c') (l : LiveAt t c w) : LiveAt t c' w := ExtJ.live h l
theorem ExtJ.bits (h : ExtJ J c c') (l : BitsAt t k c w) : BitsAt t k c' w :=
  ⟨h.live l.1, h.grows.isWire l.2.1, h.grows.ready l.2.1.1 ▸ l.2.2.trans h.grows.latest⟩
theorem Ext.bits (h : Ext c c') (l : BitsAt t k c w) : BitsAt t k c' w := ExtJ.bits h l
theorem LiveAt.up (h : LiveAt t c w) (e : t ≤ u) : LiveAt u c w := ⟨h.1, fun x => ⟨(h.2.1 x).1, (h.2.1 x).2.trans e⟩, h.2.2⟩
theorem BitsAt.up (h : BitsAt t k c w) (e : t ≤ u) : BitsAt u k c w := ⟨h.1.up e, h.2⟩
theorem BitsAt.slot (h : BitsAt t k c w) : (node c.P w.val).slot.val = Sl.s := (h.1.2.1 h.2.1.2.1).1
theorem BitsAt.ready (h : BitsAt t k c w) : (node c.P w.val).ready.val ≤ t := (h.1.2.1 h.2.1.2.1).2
theorem Source.bits {f} (l : LiveAt t c w) (h : Source c.P w .Bit k f) : BitsAt t k c w := ⟨l, h.1.1, by rw [h.1.2.1]; omega⟩
end
structure Fine (g : Ghost) (c : circuit.Builder) : Prop where
  row : Cores g.p ∧ Crew g.p g.r ∧ Sl.s < g.p.slots.val
  ok : c.program.refused = false
  terms : c.P.terms.slots = g.p.slots ∧ c.P.terms.n = g.p.n ∧ c.P.terms.f = g.p.f
  sets : c.P.parties.preparers = g.r.preparers ∧ c.wide = g.r.preparers ∧ c.P.parties.outsiders = 0#u32
  clear : ∀ y ∈ c.P.nodes.val, y.sealed = true → y.ring = .K ∨ y.ring = .F
  ties : c.P.ties.val.length ≤ c.P.numbers.val.length + g.k ∧ (c.P.ties.val = [] → c.P.numbers.val = [])
  load : ∀ j, load c.P j ≤ g.B j
  slot : c.program.slot.val = Sl.s
  deep : Deep Sl.cap c.program
  plain : ∀ y ∈ c.P.nodes.val, PlainRing y.ring
  packs : c.program.packs = true
  early : Batch.Build.Code.Early c.P
  bundled : Bundled c.P
def St (g : Ghost) (M : ℕ) (c : circuit.Builder) (n : ℕ) : Prop := Proof.St M c n ∧ Fine g c
variable {g : Ghost} {M n : ℕ} {c : circuit.Builder}

theorem countedJ (g : Ghost) (M : ℕ) (J : ℕ → Prop) : Counted (St g M) (ExtJ J) :=
  ⟨(Proof.countedJ M J).refl, (Proof.countedJ M J).trans, fun h e => ⟨h.1.mono e, h.2⟩⟩
theorem countedSt (g : Ghost) (M : ℕ) : Counted (St g M) Ext := countedJ g M _
theorem St.mono (h : St g M c n) {m} (hm : n ≤ m) : St g M c m := ⟨h.1.mono hm, h.2⟩
theorem St.more (h : St g M c n) {k B} (hk : g.k ≤ k) (hB : ∀ j, g.B j ≤ B j) : St ⟨g.p, g.r, k, B⟩ M c n :=
  ⟨h.1, h.2.row, h.2.ok, h.2.terms, h.2.sets, h.2.clear, ⟨h.2.ties.1.trans (by simpa), h.2.ties.2⟩, fun j => (h.2.load j).trans (hB j), h.2.slot, h.2.deep,
    h.2.plain, h.2.packs, h.2.early, h.2.bundled⟩
theorem St.latest_le (h : St g M c n) (hM : 10000 ≤ M) (hn : n < 2 ^ 31) : latest c.P ≤ 22 * M := h.1.latest_le hM hn
theorem St.latest_cap (h : St g M c n) : latest c.P ≤ Sl.cap := Batch.Build.most_le fun x hx => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact h.2.deep.steps s hs

omit [Sl] in
def Seals : Call → Ring → Prop
  | .loose r .., s => s = r
  | .sourceInAll _, _ | .sourceUp _, _ | .sourceDown _, _ | .sourceSmall _, _ | .keepUnder .., _ => True
  | _, _ => False
omit [Sl] in
theorem sealed_born (x : Call) (c : Program) : ∀ y ∈ (x.next c).plan.nodes.val, y.sealed = true →
    (∃ z ∈ c.plan.nodes.val, z.sealed = true ∧ z.ring = y.ring) ∨ Seals x y.ring := by
  intro y hy hs
  have old : y ∈ c.plan.nodes.val → (∃ z ∈ c.plan.nodes.val, z.sealed = true ∧ z.ring = y.ring) ∨ Seals x y.ring := fun h => .inl ⟨y, h, hs, rfl⟩
  cases x
  case sourceInAll | sourceUp | sourceDown | sourceSmall | keepUnder => exact .inr trivial
  case output w =>
    have hy := mem_vec hy
    by_cases hw : w.val < c.plan.nodes.val.length
    · rcases List.mem_or_eq_of_mem_set hy with h | rfl
      · exact old h
      · exact .inl ⟨_, List.getElem_mem hw, by simpa [Batch.Build.wire, node, hw] using hs⟩
    · rw [List.set_eq_of_length_le (not_lt.1 hw)] at hy; exact old hy
  case paired k =>
    simp only [Call.next, Batch.Build.paired] at hy
    split at hy
    · rcases mem_snoc hy with h | rfl
      exacts [old h, by simp at hs]
    · rcases mem_snoc hy with h | rfl
      · rcases mem_snoc h with h | rfl
        exacts [old h, by simp at hs]
      · simp at hs
  case input | keep =>
    rcases mem_snoc hy with h | rfl
    · rcases mem_snoc h with h | rfl
      exacts [old h, by simp at hs]
    · simp at hs
  case loose =>
    rcases mem_snoc hy with h | rfl
    exacts [old h, .inr rfl]
  case source | given | ofSet | xor | not | and | flip | concat | sumOf | zeros | low =>
    rcases mem_snoc hy with h | rfl
    exacts [old h, by simp at hs]
  all_goals exact old hy
theorem Fine.clear_next (f : Fine g c) {x : Call} (m : May c.program x) (ok : (x.next c.program).refused = false) (q : OnPlain x) :
    ∀ y ∈ (x.next c.program).plan.nodes.val, y.sealed = true → y.ring = .K ∨ y.ring = .F := fun y hy hs => by
  rcases sealed_born x _ y hy hs with ⟨z, hz, a, b⟩ | h
  · exact b ▸ f.clear z hz a
  · cases x <;> try exact h.elim
    · obtain ⟨_, -, -, -, e⟩ := Batch.Build.loose_effect m
      exact (show y.ring = _ from h) ▸ (e.1 ok).2.1
    all_goals exact q.elim
omit [Sl] in
theorem zero_born (x : Call) (c : Program) (q : OnPlain x) (nz : ∀ k, x ≠ .zeros k) (h : ∀ y ∈ c.plan.nodes.val, y.op ≠ .Zero) :
    ∀ y ∈ (x.next c).plan.nodes.val, y.op ≠ .Zero := by
  intro y hy hs
  have old : y ∉ c.plan.nodes.val := fun a => h y a hs
  cases x
  case sourceInAll | sourceUp | sourceDown | sourceSmall | keepUnder => exact q
  case zeros => exact nz _ rfl
  case output w =>
    have hy := mem_vec hy
    by_cases hw : w.val < c.plan.nodes.val.length
    · rcases List.mem_or_eq_of_mem_set hy with a | rfl
      · exact old a
      · exact h _ (List.getElem_mem hw) (by simpa [Batch.Build.wire, node, hw] using hs)
    · rw [List.set_eq_of_length_le (not_lt.1 hw)] at hy; exact old hy
  case paired k =>
    simp only [Call.next, Batch.Build.paired] at hy
    split at hy
    · rcases mem_snoc hy with a | rfl
      exacts [old a, by cases hs]
    · rcases mem_snoc hy with a | rfl
      · rcases mem_snoc a with a | rfl
        exacts [old a, by cases hs]
      · cases hs
  case input | keep =>
    rcases mem_snoc hy with a | rfl
    · rcases mem_snoc a with a | rfl
      exacts [old a, by cases hs]
    · cases hs
  case source | given | ofSet | xor | not | and | flip | concat | sumOf | loose | low =>
    rcases mem_snoc hy with a | rfl
    exacts [old a, by cases hs]
  all_goals exact old hy
theorem Fine.early_next (f : Fine g c) {x : Call} (m : May c.program x) (ok : (x.next c.program).refused = false) (q : OnPlain x)
    (nz : ∀ k, x ≠ .zeros k) : Batch.Build.Code.Early (x.next c.program).plan := by
  refine ⟨zero_born x _ q nz f.early.1, fun t ht w hw => ?_⟩
  obtain ⟨k, s, -⟩ := m.sound
  have old (a : t ∈ c.P.ties.val) : (node (x.next c.program).plan w.val).slot.val = 0 := by
    obtain ⟨v, e, lt⟩ := s.ties t a
    have z := f.early.2 t a w hw
    rw [e, List.mem_singleton] at hw
    rw [hw] at z ⊢
    rw [(m.extends.node lt).2.2.2.2.2.1]; exact z
  have l := m.linked
  cases x
  case tie v =>
    rcases mem_snoc ht with a | rfl
    · exact old a
    · rw [List.mem_singleton.1 (mem_vec hw)]
      exact ((Batch.Build.tie_effect m).2.2.2.2.2.2.2.1 ok).2.2
  case factors | numbers => exact old ht
  all_goals exact old (l.1 ▸ ht)
/-- After a call with these ties and numbers. -/
theorem Fine.after (f : Fine g c) {x : Call} (m : May c.program x) (ok : (x.next c.program).refused = false) (q : OnPlain x) {k B}
    (sl : (x.next c.program).slot = c.program.slot) (tm : Timed Sl.cap c.program x)
    (ht : (x.next c.program).plan.ties.val.length ≤ (x.next c.program).plan.numbers.val.length + k ∧
      ((x.next c.program).plan.ties.val = [] → (x.next c.program).plan.numbers.val = []))
    (hl : ∀ j, Pass.load (x.next c.program).plan j ≤ B j) (nz : ∀ k, x ≠ .zeros k := by nofun) : Fine ⟨g.p, g.r, k, B⟩ { c with program := x.next c.program } :=
  ⟨f.row, ok, by have := m.extends.fixed.1; simpa only [circuit.Builder.P, this] using f.terms,
    by have := m.extends.fixed.2; simpa only [circuit.Builder.P, this] using f.sets, f.clear_next m ok q, ht, hl, sl ▸ f.slot, f.deep.next m tm,
    plain_next m f.plain q, (x.next_packs _).trans f.packs, f.early_next m ok q nz, f.bundled.next f.packs m q⟩
omit [Sl] in
def Calm : Call → Prop
  | .tie .. | .numbers .. | .turnTo _ | .zeros _ => False
  | x => OnPlain x
theorem Fine.next (f : Fine g c) {x : Call} (m : May c.program x) (ok : (x.next c.program).refused = false) (q : Calm x := by trivial)
    (tm : Timed Sl.cap c.program x := by trivial) :
    Fine g { c with program := x.next c.program } := by
  have e : (x.next c.program).plan.ties = c.P.ties ∧ (x.next c.program).plan.numbers = c.P.numbers := by
    have := m.linked
    cases x <;> first | exact q.elim | exact ⟨this.1, this.2.1⟩ | exact ⟨rfl, rfl⟩
  exact f.after m ok (by cases x <;> first | exact q | trivial) (by have := m.slot; cases x <;> first | exact q.elim | exact this) tm (by rw [e.1, e.2]; exact f.ties) (fun j => by have := f.load j; unfold Pass.load at *; rwa [e.2])
    fun _ z => (z ▸ q : Calm (.zeros _))

/-! ## The rules of the calls -/
theorem St.sound (h : St g M c n) : ∃ k, Batch.Build.Sound c.program k := let ⟨k, _, b⟩ := h.1.1.1; ⟨k, b.sound⟩
theorem St.here (h : St g M c n) {w : ℕ} (hw : (node c.P w).slot.val = Sl.s) : (node c.P w).slot = c.program.slot :=
  UScalar.eq_of_val_eq (hw.trans h.2.slot.symm)
theorem St.isBits (h : St g M c n) {w : Wire} {t k} {count : Usize} (hw : BitsAt t k c w) (e : count.val = k) : IsBits c.program w count :=
  ⟨hw.2.1.2.1, UScalar.eq_of_val_eq (hw.2.1.2.2.trans e.symm), .inr (h.here hw.slot)⟩
theorem St.shaped (h : St g M c n) {f : Form} {ring k} (hr : ring = .Bit ∨ ring = .Residue) (h0 : formWires f ≠ [])
    (hf : ∀ w ∈ formWires f, IsWire c.P w ring k ∧ (node c.P w).slot.val = Sl.s) :
    Shaped c.program f ∧ IsWire c.P (formWires f)[0]! ring k ∧ (node c.P (formWires f)[0]!).slot.val = Sl.s := by
  have l0 : (formWires f)[0]! ∈ formWires f := by
    rw [getElem!_pos (formWires f) 0 (List.length_pos_iff.2 h0)]; exact List.getElem_mem _
  refine ⟨fun w hw => ?_, hf _ l0⟩
  obtain ⟨⟨a, b, d⟩, z⟩ := hf w hw
  obtain ⟨⟨a', b', d'⟩, z'⟩ := hf _ l0
  obtain ⟨k, s⟩ := h.sound
  have v : (word w).val = w := word_val (by have := s.small; have := s.lengths.1; simp only [circuit.Builder.P] at a; omega)
  refine ⟨b.trans b'.symm, UScalar.eq_of_val_eq (d.trans d'.symm), .inr (by simp only [Batch.Build.wire, v]; exact h.here z),
    (h.here z).trans (h.here z').symm, ?_⟩
  by_contra x
  have := h.2.clear (node c.P w) (by simp [node, a]) (by simpa using x)
  rw [b] at this; rcases hr with rfl | rfl <;> simp at this
theorem Fine.many (f : Fine g c) : 2 * g.p.f.val < card g.r.preparers := f.row.2.1.count
omit [Sl]
theorem within_of {U V : U32} (h : members U.val ⊆ members V.val) : Inside U V := Nat.eq_of_testBit_eq fun j => by
  rw [Nat.testBit_and]
  cases e : U.val.testBit j
  · rfl
  · have : j < 32 := by
      by_contra x
      rw [Nat.testBit_lt_two_pow (U.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) (by simpa using x)))] at e; cases e
    simpa using (SeedEngine.Proof.mem_members.1 (h (SeedEngine.Proof.mem_members.2 ⟨this, e⟩))).2
theorem ne_zero_of {U : U32} (h : 0 < card U) : U.val ≠ 0 := fun e => by simp [card, e, members_zero] at h
theorem members_setOf {s : Finset ℕ} (h : ∀ j ∈ s, j < 32) : members (setOf' s) = s := by
  ext j
  rw [SeedEngine.Proof.mem_members, setOf']
  constructor
  · rintro ⟨-, b⟩
    have : j ∈ (∑ i ∈ s, 2 ^ i).bitIndices.toFinset := List.mem_toFinset.2 (Nat.mem_bitIndices.2 b)
    rwa [Finset.toFinset_bitIndices_sum_two_pow] at this
  · intro a
    have : j ∈ (∑ i ∈ s, 2 ^ i).bitIndices.toFinset := by rwa [Finset.toFinset_bitIndices_sum_two_pow]
    exact ⟨h j a, Nat.mem_bitIndices.1 (List.mem_toFinset.1 this)⟩
/-- A panel of preparers with more than m members. -/
def Seated (g : Ghost) (U m : ℕ) : Prop := U < 2 ^ 32 ∧ members U ⊆ members g.r.preparers.val ∧ m < (members U).card
variable [Sl] in
theorem Fine.seated (f : Fine g c) {U m} (h : Seated g U m) : m < card (word32 U) ∧ (word32 U).val ≠ 0 ∧ Inside (word32 U) c.P.parties.preparers := by
  have v : (word32 U).val = U := set_val h.1
  have : m < card (word32 U) := by rw [card, v]; exact h.2.2
  exact ⟨this, ne_zero_of (by omega), f.sets.1 ▸ within_of (by rw [v]; exact h.2.1)⟩
/-- j prepares. -/
def Prep (g : Ghost) (j : ℕ) : Prop := j ∈ members g.r.preparers.val
variable [Sl] in
theorem Fine.own (f : Fine g c) {j} (h : Prep g j) : Admits c.program (own j) := by
  obtain ⟨a, b⟩ := SeedEngine.Proof.mem_members.1 h
  have v : (word j).val = j := word_val (by omega)
  refine ⟨by rwa [v], by rw [v]; exact (show c.P.parties.preparers = _ from f.sets.1) ▸ b, by simp [Batch.Build.Within], ?_, by simp⟩
  simp [card, members_zero]
variable [Sl] in
theorem Fine.signer (f : Fine g c) {j} (h : j ∈ listed g.r.signers.val) : Prep g j := f.row.2.1.signers.2 (mem_listed.1 h)
/-- Party j knows the values of w. -/
def Owned (j : ℕ) (c : circuit.Builder) (w : Wire) : Prop := w.val < c.P.nodes.val.length ∧ (node c.P w.val).known.val.testBit j
theorem ExtJ.owned {J j c c' w} (e : ExtJ J c c') (h : Owned j c w) : Owned j c' w := by
  obtain ⟨a, -, -, -, b, -⟩ := e.grows.node _ h.1; exact ⟨a, b ▸ h.2⟩
theorem owned_of {w r k t j} (h : Wired c.P w r k t (2 ^ j)) : Owned j c w := ⟨h.1.1, by rw [h.2.2]; simp⟩
theorem owned_source {w r k j} (hj : j < 32) (h : Source c.P w r k (own j)) : Owned j c w :=
  owned_of (by have := h.1; rwa [own, knowers, word_val (by omega)] at this)
/-- The factors serve k numbers. -/
def Serve (c : circuit.Builder) (k : ℕ) : Factors → Prop
  | .Direct i a => a.val < q ∧ i.val < c.P.ties.val.length ∧ ∃ w, sides c.P i.val = [w] ∧ IsWire c.P w .Residue k
  | .Given s => c.P.ties.val ≠ [] ∧ (nats c.P.factors.val)[s.val]? = some k
theorem ExtJ.serve {J c c' k f} (e : ExtJ J c c') (h : Serve c k f) : Serve c' k f := by
  cases f with
  | Direct i a => obtain ⟨x, y, w, z, u⟩ := h; exact ⟨x, (e.grows.tie _ y).1, w, (e.grows.tie _ y).2.trans z, e.grows.isWire u⟩
  | Given s => exact ⟨fun x => h.1 (List.eq_nil_of_prefix_nil (x ▸ e.1.lists.2.2.2.1)), e.grows.factor h.2⟩
theorem ExtJ.lined {J c c'} (e : ExtJ J c c') (h : c.P.lines.val ≠ []) : c'.P.lines.val ≠ [] :=
  fun x => h (List.eq_nil_of_prefix_nil (x ▸ e.1.lists.2.2.1))

/-! ## The wires of a slot -/
variable [Sl] [Dp] {p : Profile} {r : Roles}
structure Alive (c : circuit.Builder) (l : Slot) : Prop where
  kept : ∀ x ∈ l.nonces.toList ++ l.blocks.toList, ∀ w ∈ x.kept.val, Live c w
  carried : ∀ a ∈ l.carried.val, ∀ w ∈ a.val, Live c w
  dithers : ∀ w ∈ l.dithers.val, Live c w
  pieces : ∀ m ∈ l.masks, ∀ x ∈ m.pieces.val, ∀ w ∈ pieceWires x.1 ++ pieceWires x.2, Live c w
theorem ExtJ.alive {J c c' l} (e : ExtJ J c c') (h : Alive c l) : Alive c' l :=
  ⟨fun x a w b => e.live (h.kept x a w b), fun x a w b => e.live (h.carried x a w b), fun w b => e.live (h.dithers w b),
    fun m a x b w d => e.live (h.pieces m a x b w d)⟩
theorem Ext.alive {c c' l} (e : Ext c c') (h : Alive c l) : Alive c' l := ExtJ.alive e h
def Dithered (c : circuit.Builder) (p : Profile) (r : Roles) (b : ℕ) (u : List Wire) : Prop :=
  u.length = 4 * T p ∧ ∀ i (h : i < u.length), Live c u[i] ∧ Source c.P u[i] .Bit b (own (signer r (i / 4)))
def Masked (c : circuit.Builder) (p : Profile) (r : Roles) (a b : ℕ) (m : Masks) : Prop :=
  m.pieces.val.length = T p ∧ (∀ j (h : j < m.pieces.val.length), Pieced c.P (signer r j) (width p 0) a m.pieces.val[j].1 ∧
    Pieced c.P (signer r j) (width p 2) b m.pieces.val[j].2) ∧ (∀ y ∈ m.pieces.val, ∀ w ∈ pieceWires y.1 ++ pieceWires y.2, Live c w) ∧
    Jointed c p a b m.joint
def Dithers (p : Profile) (r : Roles) (k t : ℕ) (c : circuit.Builder) (u : List (List (List Wire))) : Prop :=
  u.length = T p ∧ ∀ j (h : j < u.length), u[j].length = lines p ∧
    ∀ y ∈ u[j], y.length = t ∧ ∀ w ∈ y, Live c w ∧ Source c.P w .Bit k (own (signer r j))
theorem Dithers.ext {p r k t c c' u} (h : Dithers p r k t c u) (e : Ext c c') : Dithers p r k t c' u :=
  ⟨h.1, fun j hj => ⟨(h.2 j hj).1, fun y hy => ⟨((h.2 j hj).2 y hy).1, fun w hw =>
    let x := ((h.2 j hj).2 y hy).2 w hw; ⟨e.live x.1, e.grows.source x.2⟩⟩⟩⟩

end Refine.NunatakCores.Proof.Pass
