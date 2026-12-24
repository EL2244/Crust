import Refine.NunatakCores.Statement.KeyProgram
import Refine.NunatakCores.Proof.Profile
import Refine.SeedEngine.Proof.Plan
import Refine.SeedEngine.Proof.Program.Effects
import Refine.NunatakCores.Proof.Fields
import Refine.NunatakCores.Proof.Begun
/-! # Single calls of the program of a key generation -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family Program Parties)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Build hiding slotOf

theorem bind_run {α β : Type} (x : Makes α) (f : α → Makes β) (c : Program) : (x >>= f) c = f (x c).1 (x c).2 := rfl
theorem mapM_snoc {α β : Type} (f : α → Makes β) (l : List α) (x : α) (c : Program) :
    (l ++ [x]).mapM f c = ((l.mapM f c).1 ++ [(f x (l.mapM f c).2).1], (f x (l.mapM f c).2).2) := by
  induction l generalizing c with
  | nil => rfl
  | cons y l ih => rw [List.cons_append, List.mapM_cons, List.mapM_cons, bind_run, bind_run, bind_run, bind_run, ih]; rfl

theorem card_low {n : ℕ} (h : n ≤ 31) : card (set (2 ^ n - 1)) = n := by
  have : 2 ^ n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) h
  rw [card, set_val (by omega), show members (2 ^ n - 1) = Finset.range n from Finset.ext fun j => by
    simp only [members, Finset.mem_filter, Finset.mem_range, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega, Finset.card_range]
theorem low_val {n : ℕ} (h : n ≤ 31) : (set (2 ^ n - 1)).val = 2 ^ n - 1 := by
  have : 2 ^ n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) h
  exact set_val (by omega)
theorem zero_val : (set 0).val = 0 := set_val (by norm_num)

def parties (p : Profile) : Parties := ⟨all p, set 0, all p, few p, decide (p.slots.val = 1)⟩
/-- The fields of a wire. -/
structure Is (c : Program) (w : Wire) (ring : Ring) (count ready known slot : ℕ) : Prop where
  has : Has c w.val
  ring : (node c.plan w.val).ring = ring
  count : (node c.plan w.val).count.val = count
  ready : (node c.plan w.val).ready.val = ready
  known : (node c.plan w.val).known.val = known
  slot : (node c.plan w.val).slot.val = slot
  sealed : (node c.plan w.val).sealed = false
/-- All wires of f have this ring and count, lie in slot 0 and stand after round r. -/
structure Flat (c : Program) (f : Form) (ring : Ring) (n r : ℕ) : Prop where
  star : f.star = none
  products : f.products.val.length ≤ 1
  wires : formWires f ≠ []
  each : ∀ w ∈ formWires f, ∃ a b, Is c (word w) ring n a b 0 ∧ w < 2 ^ 32
  ready : readyOf c f = r
def Lined (c : Program) (L : seed_engine.program.Line) : Prop :=
  (∃ s, L.slot = some s ∧ s.val = 0) ∧ ∃ ring n r, Flat c L.form ring n r ∧ r ≤ 3
/-- The program after k calls. -/
structure St (p : Profile) (t : Terms) (c : Program) (k : ℕ) : Prop where
  built : Built c (k * 2 ^ 15)
  ok : c.refused = false
  fixed : c.plan.terms = t ∧ c.plan.parties = parties p
  untied : c.plan.ties.val = [] ∧ c.plan.numbers.val = []
  steps : ∀ s ∈ c.plan.steps.val, s.round.val ≤ 4 ∧ (s.mask.isSome → s.out.isSome)
  lines : ∀ L ∈ c.plan.lines.val, Lined c L
  plain : ∀ y ∈ c.plan.nodes.val, PlainRing y.ring
  kind : kindOf c.plan = kindOf (begun p.sealed t (parties p) (all p)).plan
def OpIs (c : Program) (w : Wire) (op : seed_engine.program.Op) : Prop := w.val < c.plan.nodes.val.length ∧ (node c.plan w.val).op = op
def Sourced (c : Program) (w : Wire) (family : Family) : Prop := w.val < c.plan.nodes.val.length ∧ Reads c.plan w.val .Source family
def Opens (c : Program) (u : Public) (ring : Ring) (count r : ℕ) : Prop := IsShown c.plan u.val ring count ∧
  ∃ s ∈ c.plan.steps.val, s.kind = .Open ∧ s.mask = none ∧ s.public = some u ∧ s.round.val = r

theorem Flat.reads {c f ring n r} (h : Flat c f ring n r) : reads f = formWires f := by simp [Batch.reads, starWires, h.star]
theorem Flat.stars {c f ring n r} (h : Flat c f ring n r) : starWires f = [] := by simp [starWires, h.star]

section
variable {c c' : Program} (e : Extends c c')
include e
theorem Is.mono {w ring count ready known slot} (h : Is c w ring count ready known slot) : Is c' w ring count ready known slot := by
  obtain ⟨-, a, b, d, f, g, i, -⟩ := e.node h.has.1
  exact ⟨e.has _ h.has, a.trans h.ring, b ▸ h.count, d ▸ h.ready, f ▸ h.known, g ▸ h.slot, i.trans h.sealed⟩
theorem Flat.mono {f ring n r} (h : Flat c f ring n r) : Flat c' f ring n r := by
  refine ⟨h.star, h.products, h.wires, fun w hw => ?_, ?_⟩
  · obtain ⟨a, b, x, y⟩ := h.each w hw
    exact ⟨a, b, x.mono e, y⟩
  · rw [← h.ready, readyOf, readyOf, h.reads]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨a, b, x, y⟩ := h.each w hw
    have := x.has.1
    rw [word_val y] at this
    rw [(e.node this).2.2.2.1]
theorem Lined.mono {L} (h : Lined c L) : Lined c' L := let ⟨a, ring, n, r, b, d⟩ := h; ⟨a, ring, n, r, b.mono e, d⟩
theorem OpIs.mono {w op} (h : OpIs c w op) : OpIs c' w op := by
  obtain ⟨a, -, -, -, -, -, -, b, -⟩ := e.node h.1
  exact ⟨a, b.trans h.2⟩
theorem Sourced.mono {w family} (h : Sourced c w family) : Sourced c' w family := by
  obtain ⟨a, -, -, -, -, -, -, b, -⟩ := e.node h.1
  obtain ⟨G, i, x, y, z, u⟩ := h.2
  exact ⟨a, G, i, b.trans x, y.trans_le e.regions.1, (e.regions.2 _ y).1.trans z, (e.regions.2 _ y).2.trans u⟩
theorem Opens.mono {u ring count r} (h : Opens c u ring count r) : Opens c' u ring count r := by
  obtain ⟨⟨a, b, d⟩, s, hs, x⟩ := h
  obtain ⟨f, g⟩ := e.shown a
  exact ⟨⟨f, g ▸ b, g ▸ d⟩, s, e.lists.1.subset hs, x⟩
end

section
variable {p : Profile} {t : Terms} {c : Program} {k : ℕ}
theorem St.may (h : St p t c k) (hk : k < 2 ^ 15) {x : Call} (ok : x.Ok c) (cost : x.cost c ≤ 2 ^ 15) : May c x :=
  ⟨_, h.built, ok, by omega⟩
/-- The parts of St that any call keeps. -/
theorem St.next (h : St p t c k) (hk : k < 2 ^ 15) {x : Call} (ok : x.Ok c) (cost : x.cost c ≤ 2 ^ 15) (r : (x.next c).refused = false)
    (u : (x.next c).plan.ties = c.plan.ties ∧ (x.next c).plan.numbers = c.plan.numbers)
    (s : ∀ s ∈ (x.next c).plan.steps.val, s ∈ c.plan.steps.val ∨ s.round.val ≤ 4 ∧ (s.mask.isSome → s.out.isSome))
    (l : ∀ L ∈ (x.next c).plan.lines.val, L ∈ c.plan.lines.val ∨ Lined c L) (q : OnPlain x := by trivial)
    (g : ∀ U b, x ≠ .guard U b := by nofun) : St p t (x.next c) (k + 1) := by
  have e := (h.may hk ok cost).extends
  exact ⟨h.built.call x ok (by omega) (by omega), r, ⟨e.fixed.1.trans h.fixed.1, e.fixed.2.trans h.fixed.2⟩,
    ⟨u.1 ▸ h.untied.1, u.2 ▸ h.untied.2⟩, fun y hy => (s y hy).elim (h.steps y) id,
    fun L hL => ((l L hL).elim (h.lines L) id).mono e, plain_next (h.may hk ok cost) h.plain q, (kind_next c x g).trans h.kind⟩

theorem St.turn (h : St p t c k) (hk : k < 2 ^ 15) {s : ℕ} (hs : s < t.slots.val) (h16 : s ≤ 16) :
    May c (.turnTo (word s)) ∧ St p t (turnTo (word s) c) (k + 1) ∧ Extends c (turnTo (word s) c) ∧ (turnTo (word s) c).slot.val = s := by
  have v : (word s).val = s := word_val (by omega)
  have ok : (Call.turnTo (word s)).Ok c := by show _ < _; rw [v, h.fixed.1]; exact hs
  have m := h.may hk ok (by show 1 ≤ _; norm_num)
  exact ⟨m, h.next hk ok (by show 1 ≤ _; norm_num) h.ok ⟨rfl, rfl⟩ (fun s hs => .inl hs) (fun s hs => .inl hs), m.extends, v⟩

/-- The slot of a new wire. -/
def slotAt (c : Program) (ring : Ring) : ℕ :=
  if ring = .Residue ∨ ring = .F ∨ ring = .P ∨ ring = .Six ∨ ring = .Large ∨ ring = .Large6 then 0 else c.slot.val
theorem slotOf_val (c : Program) (ring : Ring) : (Build.slotOf c ring).val = slotAt c ring := by
  unfold Build.slotOf slotAt; split_ifs <;> rfl

theorem St.source (h : St p t c k) (hk : k < 2 ^ 15) {family : Family} {ring : Ring} {n : ℕ} (hr : PlainRing ring) (h0 : 0 < n)
    (hn : n + room ring n + 2 ≤ 2 ^ 15) (ha : Admits c family) : let r := source family ring (word n) c
    May c (.source family ring (word n)) ∧ St p t r.2 (k + 1) ∧ Extends c r.2 ∧ r.2.slot = c.slot ∧
      Is r.2 r.1 ring n 0 (knows c family).val (slotAt c ring) ∧ Sourced r.2 r.1 family := by
  have v : (word n).val = n := word_val (by omega)
  have ok : (Call.source family ring (word n)).Ok c := .inl hr
  have cost : (Call.source family ring (word n)).cost c ≤ 2 ^ 15 := by show _ + room ring _ + 2 ≤ _; rw [v]; exact hn
  have m := h.may hk ok cost
  obtain ⟨op, a, b, d⟩ := source_effect m hr
  refine ⟨m, h.next hk ok cost (d.2 ⟨h.ok, ha, by omega⟩) ⟨m.linked.1, m.linked.2.1⟩ (fun s hs => .inl (m.steps ▸ hs))
    (fun s hs => .inl hs) hr, m.extends, m.slot,
    ⟨a.has, ?_, ?_, ?_, ?_, ?_, ?_⟩, a.has.1, b⟩ <;> rw [a.node]
  exacts [v, rfl, slotOf_val ..]

theorem St.given (h : St p t c k) (hk : k < 2 ^ 15) {ring : Ring} {n r : ℕ} (hr : PlainRing ring) (h0 : 0 < n) (hn : n + r + 1 ≤ 2 ^ 15) :
    let a := given ring (word n) (word r) (set 0) c
    May c (.given ring (word n) (word r) (set 0)) ∧ St p t a.2 (k + 1) ∧ Extends c a.2 ∧ a.2.slot = c.slot ∧
      Is a.2 a.1 ring n r 0 (slotAt c ring) ∧ OpIs a.2 a.1 .Given := by
  have v : (word n).val = n := word_val (by omega)
  have v' : (word r).val = r := word_val (by omega)
  have ok : (Call.given ring (word n) (word r) (set 0)).Ok c := .inl hr
  have cost : (Call.given ring (word n) (word r) (set 0)).cost c ≤ 2 ^ 15 := by show _ + _ + 1 ≤ _; rw [v, v']; exact hn
  have m := h.may hk ok cost
  obtain ⟨a, d⟩ := given_effect m hr
  refine ⟨m, h.next hk ok cost (d.2 ⟨h.ok, .inl zero_val, by omega⟩) ⟨m.linked.1, m.linked.2.1⟩ (fun s hs => .inl (m.steps ▸ hs))
    (fun s hs => .inl hs) hr, m.extends,
    m.slot, ⟨a.has, ?_, ?_, ?_, ?_, ?_, ?_⟩, a.has.1, ?_⟩ <;> rw [a.node]
  exacts [v, v', zero_val, slotOf_val ..]

theorem Flat.facts {f ring n r} (h : Flat c f ring n r) (h0 : slotAt c ring = 0) :
    Named c f ∧ (head c f).ring = ring ∧ (head c f).count.val = n ∧ (head c f).slot.val = 0 ∧ Shaped c f := by
  have each : ∀ w ∈ formWires f, Has c w ∧ (node c.plan w).ring = ring ∧ (node c.plan w).count.val = n ∧ (node c.plan w).slot.val = 0 ∧
      (node c.plan w).sealed = false := fun w hw => by
    obtain ⟨a, b, x, y⟩ := h.each w hw
    have := x.has; have := x.ring; have := x.count; have := x.slot; have := x.sealed
    rw [word_val y] at *
    exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
  have first := each (formWires f)[0]! (by
    rw [getElem!_pos _ 0 (List.length_pos_iff.2 h.wires)]; exact List.getElem_mem _)
  refine ⟨⟨h.wires, fun w hw => (each w (h.reads ▸ hw)).1⟩, first.2.1, first.2.2.1, first.2.2.2.1, fun w hw => ?_⟩
  obtain ⟨-, a, b, d, e⟩ := each w hw
  obtain ⟨-, -, -, y⟩ := h.each w hw
  refine ⟨a.trans first.2.1.symm, UScalar.eq_of_val_eq (b.trans first.2.2.1.symm), .inl (UScalar.eq_of_val_eq ?_),
    UScalar.eq_of_val_eq (d.trans first.2.2.2.1.symm), e⟩
  rw [slotOf_val, wire, word_val y, a, d, h0]
theorem flat_product {a b : Wire} {ring n x y u v} (ha : Is c a ring n x u 0) (hb : Is c b ring n y v 0) (s : Sound c (k * 2 ^ 15)) :
    Flat c (product a b) ring n (max x y) := by
  have e : formWires (product a b) = [a.val, b.val] := by simp [formWires, product, vec_val]
  have l := s.lengths.1; have m := s.small; have := ha.has.1; have := hb.has.1
  refine ⟨rfl, by simp [product, vec_val], by simp [e], fun w hw => ?_, by simp [readyOf, Batch.reads, starWires, show (product a b).star = none from rfl, e, most, ha.ready, hb.ready]⟩
  rw [e] at hw
  rcases List.mem_pair.1 hw with rfl | rfl
  exacts [⟨_, _, by rw [word_of_val]; exact ha, by omega⟩, ⟨_, _, by rw [word_of_val]; exact hb, by omega⟩]
theorem flat_linear {a : Wire} {ring n x u} (ha : Is c a ring n x u 0) (s : Sound c (k * 2 ^ 15)) : Flat c (linear a) ring n x := by
  have e : formWires (linear a) = [a.val] := by simp [formWires, linear]
  have l := s.lengths.1; have m := s.small; have := ha.has.1
  refine ⟨rfl, by simp [linear], by simp [e], fun w hw => ?_, by simp [readyOf, Batch.reads, starWires, show (linear a).star = none from rfl, e, most, ha.ready]⟩
  rw [e] at hw
  obtain rfl := List.mem_singleton.1 hw
  exact ⟨_, _, by rw [word_of_val]; exact ha, by omega⟩

theorem St.lined (h : St p t c k) (hk : k < 2 ^ 15) {f ring n r} (hf : Flat c f ring n r) (hr : r ≤ 3) {s : Usize} (hs : s.val = 0)
    {a b w u x y z v} : ∀ L ∈ (snoc c.plan.lines ⟨a, b, f, w, u, some s, x, y, z, v⟩).val, L ∈ c.plan.lines.val ∨ Lined c L := by
  have l := h.built.sound.lines_le
  intro L hL
  rw [snoc_val _ (by omega)] at hL
  rcases List.mem_append.1 hL with y | y
  · exact .inl y
  · obtain rfl := List.mem_singleton.1 y
    exact .inr ⟨⟨s, rfl, hs⟩, _, _, _, hf, hr⟩
theorem St.keep (h : St p t c k) (hk : k < 2 ^ 15) {f ring n r} (hf : Flat c f ring n r) (h0 : slotAt c ring = 0) (hn : 0 < n)
    (hc : 3 * (n + 1) + room ring n + 5 ≤ 2 ^ 15) (hr : r ≤ 3) {U : U32} (hU : Panel c U (f.products.val ≠ []) ∧ U.val ≠ 0 ∧
      Build.Within U c.plan.parties.preparers) (hp : ¬ Build.Inner ring := by simp [Build.Inner]) : let a := keep f U (word 0) c
    May c (.keep f U (word 0)) ∧ St p t a.2 (k + 1) ∧ Extends c a.2 ∧ a.2.slot = c.slot ∧ Is a.2 a.1 ring n (r + 1) 0 0 ∧
      OpIs a.2 a.1 .Shown := by
  obtain ⟨ok, e1, e2, e3, e4⟩ := hf.facts h0
  have z : (word 0).val = 0 := word_val (by norm_num)
  have cost : (Call.keep f U (word 0)).cost c ≤ 2 ^ 15 := by
    show _ * _ + room _ _ + List.sum _ + _ + 5 ≤ _
    rw [e1, e2, z, hf.stars, List.map_nil, List.sum_nil]; have := hf.products; nlinarith
  have m := h.may hk (x := .keep f U (word 0)) ok cost
  obtain ⟨a, ⟨μ, u, b⟩, d⟩ := keep_effect m
  have rd := sends_round (kind := .Kept) (.inl m)
  rw [hf.ready, z, Nat.max_zero] at rd
  have g1 : (sends c .Kept f U (word 0)).ring = ring := e1
  have g2 : (sends c .Kept f U (word 0)).count.val = n := e2
  have g3 : (Build.slotOf c (sends c .Kept f U (word 0)).ring).val = 0 := by rw [slotOf_val, g1, h0]
  refine ⟨m, h.next hk (x := .keep f U (word 0)) ok cost (d.2 ⟨h.ok, ⟨e4, by simpa only [hf.star, Option.isSome_none, Bool.false_eq_true, or_false] using hU.1, .inr e3, e1 ▸ hp, by simp [hf.star]⟩, UScalar.eq_of_val_eq (g3.trans e3.symm), by omega, hU.2⟩)
    ⟨m.linked.1, m.linked.2.1⟩ (fun s hs => ?_) (h.lined hk hf hr e3), m.extends, m.slot, ⟨a.has, ?_, ?_, ?_, ?_, ?_, ?_⟩, a.has.1, ?_⟩
  · rcases List.mem_append.1 (b.2 ▸ hs) with y | y
    · exact .inl y
    · obtain rfl := List.mem_singleton.1 y
      exact .inr ⟨rd.le.trans (by omega), fun _ => rfl⟩
  all_goals rw [a.node]
  exacts [g1, g2, rd, rfl, g3]

theorem St.open (h : St p t c k) (hk : k < 2 ^ 15) {f ring n r} (hf : Flat c f ring n r) (h0 : slotAt c ring = 0) (hn : 0 < n)
    (hc : 3 * (n + 1) + room ring n + 8 ≤ 2 ^ 15) {after : ℕ} (hr : r ≤ 3) (ha : after ≤ 3) {U : U32}
    (hU : Panel c U (f.products.val ≠ []) ∧ U.val ≠ 0 ∧ Build.Within U c.plan.parties.preparers)
    (hp : ¬ Build.Inner ring := by simp [Build.Inner]) : let a := Build.open f U (word after) c
    May c (.open f U (word after)) ∧ St p t a.2 (k + 1) ∧ Extends c a.2 ∧ a.2.slot = c.slot ∧ Opens a.2 a.1 ring n (max r after + 1) ∧
      a.2.plan.lines.val ≠ [] := by
  obtain ⟨ok, e1, e2, e3, e4⟩ := hf.facts h0
  have z : (word after).val = after := word_val (by omega)
  have cost : (Call.open f U (word after)).cost c ≤ 2 ^ 15 := by
    show _ * _ + room _ _ + List.sum _ + _ + 5 ≤ _
    rw [e1, e2, z, hf.stars, List.map_nil, List.sum_nil]; have := hf.products; nlinarith
  have m := h.may hk (x := .open f U (word after)) ok cost
  obtain ⟨a, b, d⟩ := open_effect m
  have rd := sends_round (kind := .Open) (.inr m)
  rw [hf.ready, z] at rd
  have g1 : (sends c .Open f U (word after)).ring = ring := e1
  have g2 : (sends c .Open f U (word after)).count.val = n := e2
  have st := h.next hk (x := .open f U (word after)) ok cost (d.2 ⟨h.ok, ⟨e4, by simpa only [hf.star, Option.isSome_none, Bool.false_eq_true, or_false] using hU.1, .inr e3, e1 ▸ hp, by simp [hf.star]⟩, by omega, hU.2⟩)
    ⟨m.linked.1, m.linked.2.1⟩ (fun s hs => by
      rcases List.mem_append.1 (b.2 ▸ hs) with y | y
      · exact .inl y
      · obtain rfl := List.mem_singleton.1 y
        exact .inr ⟨rd.le.trans (by omega), fun x => nomatch x⟩) (h.lined hk hf hr e3)
  refine ⟨m, st, m.extends, m.slot, ⟨⟨a.2.1, by rw [a.2.2]; exact g1, by rw [a.2.2]; exact ⟨g2, fun c => nomatch c.1⟩⟩,
    { sends c .Open f U (word after) with «public» := some (Build.open f U (word after) c).1 },
    b.2 ▸ List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl, rd⟩, ?_⟩
  have l := h.built.sound.lines_le
  show (snoc _ _).val ≠ []
  rw [snoc_val _ (by show c.plan.lines.val.length + 1 < _; nlinarith)]
  simp
end

end Refine.NunatakCores.Keygen
