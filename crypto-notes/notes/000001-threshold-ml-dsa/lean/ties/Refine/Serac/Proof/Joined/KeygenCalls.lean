import Refine.Serac.Statement.Keygen
import Refine.NunatakCores.Proof.Layout.Grows
import Refine.SeedEngine.Proof.Program.Closed.Passes
import Refine.NunatakCores.Proof.Begun
/-! # The calls of the program of key generation -/
noncomputable section
namespace Refine.Serac.Proof.Joined.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Form Family)
open Refine.SeedEngine.Batch (Ring node region IsWire formWires StandsBy)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has Keeps May Call Made calls_holds word_val set_val)
open Refine.NunatakCores (Given Disclosed Source Wired knowers)
open Refine.NunatakCores.Proof (spec_of_eq grows_of_extends grows_of_keeps)

/-- The guards of the program. -/
class Kd where
  kind : Option seed_engine.program.firm.Firm × Option (U32 × Bool)
/-- The program is not refused, all holders prepare, and it has what finish asks of a program with no tie. -/
structure Fine [Kd] (x : Program) : Prop where
  ok : x.refused = false
  slot : x.slot = 0#usize ∧ x.wide = none
  all : x.plan.parties.preparers.val = 2 ^ x.plan.terms.n.val - 1
  untied : x.plan.ties.val = [] ∧ x.plan.numbers.val = []
  steps : ∀ s ∈ x.plan.steps.val, s.round.val ≤ 100 ∧ ∀ v, s.kind ≠ .Loose v
  nodes : ∀ y ∈ x.plan.nodes.val, y.ready.val ≤ 100 ∧ y.op ≠ .Zero ∧ ∀ a, y.op ≠ .Low a
  kind : Batch.Build.kindOf x.plan = Kd.kind
/-- It is built with a size of n at most. -/
def Sized [Kd] (x : Program) (n : ℕ) : Prop := (∃ k ≤ n, Built x k) ∧ Fine x
/-- A bound on the cost of a call. -/
@[irreducible] def unit : ℕ := 100000
theorem unit_eq : unit = 100000 := by unfold unit; rfl
/-- Later calls may name w: it is no mask or blind. -/
def Named (x : Program) (w : ℕ) : Prop := Has x w ∧ ∀ G i, (node x.plan w).op = .Drawn G i ∨ (node x.plan w).op = .Second G i →
  G.val < x.plan.regions.val.length ∧ (region x.plan G.val).stream = .Source
theorem Named.later {x x' w} (h : Named x w) (e : Extends x x') : Named x' w :=
  have g := grows_of_extends e
  ⟨e.has _ h.1, fun G i o => let a := h.2 G i (g.op h.1.1 ▸ o); ⟨(g.region _ a.1).1, (g.region _ a.1).2.1.trans a.2⟩⟩
theorem Named.stands {x P w} (h : Named x w) (k : Keeps x P) (F : Batch.FlowOk P) : StandsBy P w (node P w).ready.val := by
  have g := grows_of_keeps k
  refine ⟨(g.node _ h.1.1).1, le_rfl, fun s hs => ⟨fun ho => ?_, fun b hb e => ?_⟩, fun G i op => .inl ⟨G, i, op, ?_⟩⟩
  · obtain ⟨t, ht⟩ := k.lists.2.1
    rcases List.mem_append.1 (ht ▸ hs) with hs | hs
    · exact h.1.2 s hs ho
    · intro m
      obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 m
      have := (k.later s (by rw [← ht]; simpa using hs)).1 y (by simp [hy])
      have := h.1.1
      omega
  · obtain ⟨G, i, op, u⟩ := F.also.2 s hs b hb
    have a := h.2 G i (g.op h.1.1 ▸ e ▸ op)
    rw [(g.region _ a.1).2.1.trans a.2] at u; cases u
  · have a := h.2 G i (g.op h.1.1 ▸ op)
    exact (g.region _ a.1).2.1.trans a.2
def Rings (ring : Ring) : Prop := ring = .Bit ∨ ring = .Residue ∨ ring = .K ∨ ring = .F ∨ ring = .P
/-- Later calls may read w, which stands after round t. -/
def Ready (x : Program) (w : Wire) (ring : Ring) (k t : ℕ) : Prop := Named x w.val ∧ IsWire x.plan w.val ring k ∧ (node x.plan w.val).ready.val ≤ t ∧
  (Rings ring → (node x.plan w.val).slot = 0#usize ∧ (node x.plan w.val).sealed = false)
def Told (x : Program) (u : Public) (ring : Ring) (k t : ℕ) : Prop := Disclosed x.plan u ring k ∧ (Batch.shown x.plan u.val).ready.val ≤ t
/-- A form on k values of a ring, whose wires stand after round t. -/
structure Formed (x : Program) (f : Form) (ring : Ring) (k t : ℕ) : Prop where
  head : formWires f ≠ [] ∧ f.products.val.length ≤ 1 ∧ Rings ring ∧ 0 < k ∧ k ≤ 4096 ∧ t ≤ 16
  wires : ∀ w ∈ formWires f, ∃ a : Wire, w = a.val ∧ Ready x a ring k t
  star : ∀ s ∈ f.star, ring = .P ∧ k ≤ 256 ∧ ∃ m ≤ 16, Ready x s.1 .P (256 * m) t ∧ Ready x s.2 .P (256 * m) t
/-- The panel U has enough holders for the form. -/
def Seats (x : Program) (f : Form) (U : U32) : Prop :=
  (if f.products.val = [] ∧ f.star = none then 1 else 2) * x.plan.terms.f.val < (members U.val).card ∧ U.val < 2 ^ x.plan.terms.n.val

variable {x : Program} {n k t : ℕ} {ring : Ring}
theorem Sized.may [Kd] (h : Sized x n) (hn : n + unit < 2 ^ 31) {y : Call} (ok : y.Ok x) (c : y.cost x ≤ 100000) :
    May x y ∧ ∃ k ≤ n + unit, Built (y.next x) k := by
  obtain ⟨k, a, b⟩ := h.1
  have := unit_eq
  exact ⟨⟨k, b, ok, by omega⟩, _, le_rfl, .call y b ok (by omega) hn⟩
theorem Fine.next [Kd] (h : Fine x) {y : Call} (m : May x y) (ok : (y.next x).refused = false) (a : (y.next x).slot = x.slot ∧ (y.next x).wide = x.wide)
    (b : (y.next x).plan.ties = x.plan.ties ∧ (y.next x).plan.numbers = x.plan.numbers)
    (s : ∀ s ∈ (y.next x).plan.steps.val, s ∈ x.plan.steps.val ∨ s.round.val ≤ 100 ∧ ∀ v, s.kind ≠ .Loose v)
    (d : ∀ z ∈ (y.next x).plan.nodes.val, z ∈ x.plan.nodes.val ∨ z.ready.val ≤ 100 ∧ z.op ≠ .Zero ∧ ∀ a, z.op ≠ .Low a)
    (g : ∀ U b, y ≠ .guard U b := by nofun) : Fine (y.next x) :=
  ⟨ok, ⟨a.1.trans h.slot.1, a.2.trans h.slot.2⟩, by rw [m.extends.fixed.1, m.extends.fixed.2]; exact h.all, ⟨b.1 ▸ h.untied.1, b.2 ▸ h.untied.2⟩,
    fun z e => (s z e).elim (h.steps z) id, fun z e => (d z e).elim (h.nodes z) id,
    (NunatakCores.Proof.kind_next x y g).trans h.kind⟩
theorem Fine.slotOf [Kd] (h : Fine x) (ring : Ring) : Batch.Build.slotOf x ring = 0#usize := by unfold Batch.Build.slotOf; split; exacts [rfl, h.slot.1]
theorem in_snoc {α : Type} {v : alloc.vec.Vec α} {a b} (h : a ∈ (Batch.Build.snoc v b).val) : a ∈ v.val ∨ a = b := by
  unfold Batch.Build.snoc Batch.Build.vec at h; split at h <;> simp_all
theorem wired_of {x' w y} (h : Made x x' w y) : Wired x'.plan w y.ring y.count.val y.ready.val y.known.val :=
  ⟨⟨h.has.1, by rw [h.node], by rw [h.node]⟩, by rw [h.node], by rw [h.node]⟩
theorem named_of {x' w y} (h : Made x x' w y) (e : ∀ G i, y.op = .Drawn G i ∨ y.op = .Second G i →
    G.val < x'.plan.regions.val.length ∧ (region x'.plan G.val).stream = .Source := by simp) : Named x' w.val := ⟨h.has, h.node ▸ e⟩
theorem placed_at {x' p s} (h : Batch.Build.Placed x x' p s) : p < x'.plan.steps.val.length ∧ Batch.step x'.plan p = s := by
  obtain ⟨rfl, e⟩ := h; simp [Batch.step, e]
theorem Rings.ok (h : Rings ring) : Batch.Build.RingOk ring ∧ (∀ k, Batch.Build.room ring k ≤ 11 * k + 1) ∧ ¬ Batch.Build.Inner ring ∧
    ¬ Batch.Build.Binary ring ∧ Batch.Build.unitOf ring ≠ .Large := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [Batch.Build.RingOk, Batch.PlainRing, Batch.WideRing, Batch.Build.room, Batch.Build.Inner, Batch.Build.Binary, Batch.Build.unitOf] <;> omega
theorem Formed.facts [Kd] {f U kind} (h : Formed x f ring k t) (g : Fine x) (hU : Seats x f U) {after : ℕ} (ha : after ≤ 16) :
    Batch.Build.Named x f ∧ Batch.Build.readyOf x f ≤ t ∧ (Batch.Build.head x f).ring = ring ∧ (Batch.Build.head x f).count.val = k ∧
    (f.products.val.length + 2) * ((Batch.Build.head x f).count.val + 1) + Batch.Build.room (Batch.Build.head x f).ring (Batch.Build.head x f).count.val +
      ((Batch.starWires f).map fun w => (node x.plan w).count.val).sum + (word after).val + 5 ≤ 100000 ∧ (Batch.Build.head x f).slot = 0#usize ∧
    Batch.Build.Sendable x kind f U (word after) ∧ U.val ≠ 0 ∧ Batch.Build.Within U x.plan.parties.preparers := by
  obtain ⟨h0, hl, hr, -, hk, -⟩ := h.head
  obtain ⟨a, ea, ra⟩ := h.wires (formWires f)[0]! (by cases e : formWires f <;> simp_all)
  have hd : Batch.Build.head x f = node x.plan a.val := by rw [← ea]; rfl
  have here : ∀ {w : Wire} {r m}, Ready x w r m t → Rings r → Batch.Build.Here x w ∧ (node x.plan w.val).sealed = false :=
    fun q r => ⟨.inr ((q.2.2.2 r).1.trans g.slot.1.symm), (q.2.2.2 r).2⟩
  have rp : Rings .P := by simp [Rings]
  have all : ∀ w ∈ Batch.reads f, Has x w ∧ (node x.plan w).ready.val ≤ t := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨b, rfl, q⟩ := h.wires w hw; exact ⟨q.1.1, q.2.2.1⟩
    · obtain ⟨s, hs, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨-, -, m, -, u, v⟩ := h.star s (Option.mem_toList.1 hs)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl; exacts [⟨u.1.1, u.2.2.1⟩, ⟨v.1.1, v.2.2.1⟩]
  have st : ((Batch.starWires f).map fun w => (node x.plan w).count.val).sum ≤ 8192 := by
    unfold Batch.starWires
    cases e : f.star with
    | none => simp
    | some s =>
      obtain ⟨-, -, m, hm, u, v⟩ := h.star s e
      simp [u.2.1.2.2, v.2.1.2.2]; omega
  refine ⟨⟨h0, fun w hw => (all w hw).1⟩, Batch.Build.most_le (List.forall_mem_map.2 fun w hw => (all w hw).2), hd ▸ ra.2.1.2.1, hd ▸ ra.2.1.2.2, ?_,
    hd ▸ (ra.2.2.2 hr).1, ⟨fun w hw => ?_, ?_, .inr (by rw [hd, (ra.2.2.2 hr).1]; rfl), by rw [hd, ra.2.1.2.1]; exact hr.ok.2.2.1, fun s hs => ?_⟩,
    fun e => by simpa [e, members] using hU.1, ?_⟩
  · rw [hd, ra.2.1.2.1, ra.2.1.2.2, word_val (by omega)]
    have := hr.ok.2.1 k
    have : (f.products.val.length + 2) * (k + 1) ≤ 3 * 4097 := Nat.mul_le_mul (by omega) (by omega)
    omega
  · obtain ⟨b, rfl, q⟩ := h.wires w hw
    rw [hd, Batch.Build.word_of_val]
    exact ⟨q.2.1.2.1.trans ra.2.1.2.1.symm, UScalar.eq_of_val_eq (q.2.1.2.2.trans ra.2.1.2.2.symm), (here q hr).1,
      (q.2.2.2 hr).1.trans (ra.2.2.2 hr).1.symm, (here q hr).2⟩
  · have := hU.1
    unfold Batch.Build.Panel Batch.Build.card
    split_ifs at this ⊢ <;> simp_all
  · obtain ⟨rfl, k1, m, hm, u, v⟩ := h.star s hs
    rw [hd, ra.2.1.2.1, ra.2.1.2.2]
    exact ⟨⟨m, v.2.1, .inr ⟨.inl rfl, k1, by omega, u.2.1⟩⟩, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl); exacts [here u rp, here v rp]⟩
  · rw [Batch.Build.Within, g.all, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hU.2]

variable [Kd] (W : Words64) (h : Sized x n) (hn : n + unit < 2 ^ 31)
include W h hn
theorem source_call {y : Family} (hr : Rings ring) (hk : 0 < k ∧ k ≤ 4096) (hy : y = .All ∨ ∃ v < x.plan.terms.n.val, v < 32 ∧ y = .Known (word v) 0#u32) :
    Program.source x y ring (word k) ⦃ w x' => Sized x' (n + unit) ∧ Extends x x' ∧ Ready x' w ring k 0 ∧ Source x'.plan w ring k y ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, s⟩ := h.may hn (y := .source y ring (word k)) hr.ok.1 (by have := hr.ok.2.1 k; simp only [Call.cost, v]; omega)
  obtain ⟨op, a, d, ok⟩ := Batch.Build.source_effect' m
  have e := wired_of a
  have kn : Batch.Build.Admits x y ∧ ∀ P, (Batch.Build.knows x y).val = knowers P y := by
    rcases hy with rfl | ⟨j, hj, h32, rfl⟩
    · exact ⟨trivial, fun _ => rfl⟩
    · simp only [Batch.Build.Admits, Batch.Build.knows, Batch.Build.one, knowers, word_val (show j < 2 ^ 32 by omega), Nat.mod_eq_of_lt h32, h.2.all]
      exact ⟨⟨h32, by simpa, by simp [Batch.Build.Within], by simp [Batch.Build.card, members], by simp⟩,
        fun _ => set_val (Nat.pow_lt_pow_right (by norm_num) h32)⟩
  simp only [v] at e
  refine spec_of_eq (((calls_holds W).2 x).2.2.1 _ _ _ m) ⟨⟨s, h.2.next m (ok.2 ⟨h.2.ok, hr.ok.2.2.1, ⟨kn.1, .inr hr.ok.2.2.2⟩, by omega⟩) ⟨rfl, rfl⟩
    ⟨rfl, rfl⟩ (fun _ => .inl) fun z q => (in_snoc q).imp_right fun e => by simp [e, Batch.Build.drawnNodeAs]⟩, m.extends,
    ⟨⟨a.has, fun G i o => ?_⟩, e.1, e.2.1.le, fun _ => ⟨(congrArg (·.slot) a.node).trans (h.2.slotOf _), congrArg (·.sealed) a.node⟩⟩, kn.2 _ ▸ e, d⟩
  obtain ⟨G', i', b, u, z, -⟩ := d
  rcases o with o | o <;> cases b.symm.trans o
  exact ⟨u, z⟩
theorem given_call (hr : Rings ring) (hk : 0 < k ∧ k ≤ 4096) (ht : t ≤ 16) :
    Program.given x ring (word k) (word t) 0#u32 ⦃ w x' => Sized x' (n + unit) ∧ Extends x x' ∧ Ready x' w ring k t ∧ Given x'.plan w ring k t 0 ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, s⟩ := h.may hn (y := .given ring (word k) (word t) 0#u32) hr.ok.1 (by simp only [Call.cost, v, u]; omega)
  obtain ⟨a, ok⟩ := Batch.Build.given_effect' m
  have e := wired_of a
  simp only [v, u] at e
  exact spec_of_eq (((calls_holds W).2 x).2.2.2.2.1 _ _ _ _ m) ⟨⟨s, h.2.next m (ok.2 ⟨h.2.ok, .inl rfl, hr.ok.2.2.1, by omega⟩) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun _ => .inl) fun z q => (in_snoc q).imp_right fun e => by simp [e, u]; omega⟩, m.extends,
    ⟨named_of a, e.1, e.2.1.le, fun _ => ⟨(congrArg (·.slot) a.node).trans (h.2.slotOf _), congrArg (·.sealed) a.node⟩⟩, e, congrArg (·.op) a.node⟩
theorem keep_call {f U after} (hf : Formed x f ring k t) (hU : Seats x f U) (ha : after ≤ 16) : Program.keep x f U (word after) ⦃ w x' =>
    Sized x' (n + unit) ∧ Extends x x' ∧ Ready x' w ring k (max t after + 1) ∧ (node x'.plan w.val).op = .Shown ⦄ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf.facts (kind := .Kept) h.2 hU ha
  obtain ⟨m, s⟩ := h.may hn (y := .keep f U (word after)) f1 f5
  obtain ⟨a, ⟨_, _, -, b⟩, ok⟩ := Batch.Build.keep_effect m
  have r := Batch.Build.sends_round (kind := .Kept) (.inl m)
  have := hf.head
  rw [word_val (by omega)] at r
  have e := wired_of a
  have g := h.2.next m (ok.2 ⟨h.2.ok, f7, (h.2.slotOf _).trans f6.symm, f4.symm ▸ this.2.2.2.1, f8⟩) ⟨m.slot, rfl⟩ ⟨m.linked.1, m.linked.2.1⟩
    (fun z q => (List.mem_append.1 (b ▸ q)).imp_right fun q => by rw [List.mem_singleton.1 q]; exact ⟨r.trans_le (by omega), nofun⟩) fun z q => by
      simp only [Call.next, Batch.Build.keep, Batch.Build.addLine_nodes, Batch.Build.masked_nodes] at q
      rcases in_snoc q with q | rfl
      · exact (in_snoc q).imp_right fun e => by simp [e, Batch.Build.drawnNodeAs]
      · exact .inr ⟨r.trans_le (by omega), by simp, by simp⟩
  refine spec_of_eq (((calls_holds W).2 x).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m) ?_
  have e' := m.extends
  dsimp only [Call.next] at s e' g ⊢
  generalize Batch.Build.keep f U (word after) x = o at *
  exact ⟨⟨s, g⟩, e', ⟨named_of a, f3 ▸ f4 ▸ e.1, e.2.1.trans_le (r.trans_le (by omega)),
    fun _ => ⟨(congrArg (·.slot) a.node).trans (h.2.slotOf _), congrArg (·.sealed) a.node⟩⟩, congrArg (·.op) a.node⟩
theorem open_call {f U after} (hf : Formed x f ring k t) (hU : Seats x f U) (ha : after ≤ 16) : Program.open x f U (word after) ⦃ u x' =>
    Sized x' (n + unit) ∧ Extends x x' ∧ Told x' u ring k (max t after + 1) ∧ x'.plan.lines.val ≠ [] ⦄ := by
  obtain ⟨f1, f2, f3, f4, f5, -, f7, f8⟩ := hf.facts (kind := .Open) h.2 hU ha
  obtain ⟨m, s⟩ := h.may hn (y := .open f U (word after)) f1 f5
  obtain ⟨a, b, ok⟩ := Batch.Build.open_effect m
  obtain ⟨j, hs, -⟩ := m.sound
  have r := Batch.Build.sends_round (kind := .Open) (.inr m)
  have := hf.head
  rw [word_val (by omega)] at r
  have g := h.2.next m (ok.2 ⟨h.2.ok, f7, f4.symm ▸ this.2.2.2.1, f8⟩) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun z q => (List.mem_append.1 (b.2 ▸ q)).imp_right fun q => by rw [List.mem_singleton.1 q]; exact ⟨r.trans_le (by omega), nofun⟩) fun _ => .inl
  have l : (Batch.Build.open f U (word after) x).2.plan.lines.val ≠ [] := fun e => by simpa using (hs.snoc_lines _).symm.trans e
  refine spec_of_eq (((calls_holds W).2 x).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m) ?_
  have e := m.extends
  dsimp only [Call.next] at s e g ⊢
  generalize Batch.Build.open f U (word after) x = o at *
  obtain ⟨q, p⟩ := placed_at b
  refine ⟨⟨s, g⟩, e, ⟨⟨x.plan.steps.val.length, ⟨⟨a.2.1, by rw [a.2.2]; exact f3, by rw [a.2.2]; exact ⟨f4, fun c => nomatch c.1⟩⟩,
    by rw [a.2.2], q, by rw [a.2.2, p]⟩,
    by rw [p]; rfl, by rw [p]⟩, ?_⟩, l⟩
  rw [a.2.2]; exact r.trans_le (by omega)
theorem small_call : Program.source_small x 1280#usize ⦃ r x' => Sized x' (n + unit) ∧ Extends x x' ∧
    (Ready x' r.1 .P 1280 0 ∧ ∃ G a, (node x'.plan r.1.val).op = .Second G a) ∧
    (Ready x' r.2.1 .Residue 1280 0 ∧ ∃ G a, (node x'.plan r.2.1.val).op = .Second G a) ∧ r.2.2.val.length = x.plan.terms.slots.val ∧
    ∀ w ∈ r.2.2.val, Ready x' w (.Z 17#usize) 1280 0 ∧ ∃ G a, (node x'.plan w.val).op = .Drawn G a ⦄ := by
  obtain ⟨m, s⟩ := h.may hn (y := .sourceSmall 1280#usize) trivial (by simp [Call.cost])
  obtain ⟨a, b, l, d, g, ok⟩ := Batch.Build.sourceSmall_effect m
  obtain ⟨j, hs, hc⟩ := m.sound
  obtain ⟨N, R, y, fr⟩ := Batch.Build.twofold_frame x 1280#usize (.inr (.inr rfl))
  have fine := h.2.next m (ok.2 ⟨h.2.ok, by simp⟩) (by simp only [Call.next]; rw [fr]; exact ⟨rfl, rfl⟩) ⟨m.linked.1, m.linked.2.1⟩
    (fun _ q => .inl (m.steps ▸ q)) fun z q => by
      simp only [Call.next, (Batch.Build.small_lists hs 1280#usize (by simp only [Call.cost] at hc; omega)).2.2.2.1, List.mem_append, List.mem_map] at q
      rcases q with (q | ⟨_, -, rfl⟩) | q
      · exact .inl q
      · simp [Batch.Build.slotNodeAs]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at q
        rcases q with rfl | rfl <;> simp
  clear fr
  have big := hs.regions_le
  have := hs.small
  have sl := hs.slots_le
  have e := m.extends
  refine spec_of_eq (((calls_holds W).2 x).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ m) ?_
  dsimp only [Call.next] at s e fine ⊢
  generalize Batch.Build.sourceSmall 1280#usize x = o at *
  have src : ∀ i (hi : i < o.1.2.2.val.length), x.plan.regions.val.length + i < o.2.plan.regions.val.length ∧
      (region o.2.plan (x.plan.regions.val.length + i)).stream = .Source := fun i hi => by
    have e := (d i hi).2
    refine ⟨by_contra fun c => ?_, by rw [e]; rfl⟩
    rw [region, getElem!_neg o.2.plan.regions.val _ c] at e
    cases congrArg (·.unit) e
  have z := src 0 (by rw [l]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hs.slot)
  have second : ∀ {w y}, Made x o.2 w y → y.op = .Second (word x.plan.regions.val.length) 0#usize → Named o.2 w.val :=
    fun q o => named_of q fun G i e => by
      rw [o] at e
      rcases e with e | e <;> cases e
      rw [g]; exact z
  refine ⟨⟨s, fine⟩, e, ⟨⟨second a rfl, (wired_of a).1, (wired_of a).2.1.le, fun _ => by simp [a.node]⟩, _, _, congrArg (·.op) a.node⟩,
    ⟨⟨second b rfl, (wired_of b).1, (wired_of b).2.1.le, fun _ => by simp [b.node]⟩, _, _, congrArg (·.op) b.node⟩, l, fun w hw => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have q := (d i hi).1
  have e17 : Batch.zRing 17 = .Z 17#usize := congrArg _ (UScalar.eq_of_val_eq (word_val (n := 17) (by norm_num)))
  refine ⟨⟨named_of q fun G _ e => ?_, e17 ▸ (wired_of q).1, (wired_of q).2.1.le, by simp [Rings]⟩, _, _, congrArg (·.op) q.node⟩
  rcases e with e | e <;> cases e
  rw [word_val (by omega)]
  exact src i hi
omit W hn in
/-- finish takes the program. -/
theorem finish_call (hl : x.plan.lines.val ≠ []) : (Batch.Build.finish x).isSome := by
  obtain ⟨⟨k, -, b⟩, g⟩ := h
  have m {w} (hw : w < x.plan.nodes.val.length) : node x.plan w ∈ x.plan.nodes.val := by simp [node, hw]
  exact Batch.Build.finish_passes b g.ok g.untied.1 g.untied.2 hl (fun s a => (g.steps s a).1.trans (by norm_num))
    (fun w a => (g.nodes _ (m a)).1.trans (by norm_num)) (fun s a y d w e => ((g.nodes _ (m ((b.sound.steps s a).2.2.2.2 y d))).2.2 w e).elim)
    (.inr ⟨fun y a => (g.nodes y a).2.1, by simp [g.untied.1], .inr (.inl fun s a => (g.steps s a).2)⟩) (by simp [g.slot.2])

end Refine.Serac.Proof.Joined.Key
