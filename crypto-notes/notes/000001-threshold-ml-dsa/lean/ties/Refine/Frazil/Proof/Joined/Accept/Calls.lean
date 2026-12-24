import Refine.Frazil.Proof.Joined.Accept.Base
/-! # The calls of the scripts break no rule -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
set_option maxRecDepth 8000
variable {c c' : Program} {n b k K : ℕ} {f : Form} {ring : Ring}

theorem need_ok {p : Prop} : (Build.need c p).refused = false ↔ c.refused = false ∧ p := by simp [Build.need]
theorem both {α : Type} {x : Result α} {a : α} {P Q : α → Prop} (h : x ⦃ P ⦄) (e : x = ok a) (q : P a → Q a) : x ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨y, e', p⟩ := spec_imp_exists h
  obtain rfl : y = a := by simpa [e] using e'.symm
  exact of_eq e ⟨p, q p⟩
theorem word_self (w : Usize) : word w.val = w := UScalar.eq_of_val_eq (by
  show (BitVec.ofNat _ w.bv.toNat).toNat = w.bv.toNat
  simp)
/-- One new wire, with no place. -/
theorem Clean.node {x : Node} {j : Option Wire} (h : Clean b c) (S : St c n) (hn : n + 4 < 2 ^ 31) (g : Goes c c') (A : Adds c c' [x] [] [])
    (hl : c'.plan.lines = c.plan.lines) (slot : c'.slot = c.slot) (ok : c'.refused = false) (num : c'.plan.numbers = c.plan.numbers)
    (units : Units c.plan c'.plan ∧ Numbers c'.plan x) (hx : x.ready.val ≤ 180 ∧ x.op ≠ .Zero) (low : ∀ w, x.op = .Low w ↔ j = some w)
    (fresh : ∀ w ∈ j, w.val < c.plan.nodes.val.length ∧ lows c.plan w = 0) (near : x.slot = Build.slotOf c x.ring ∧ x.sealed = false) :
    let w := word c.plan.nodes.val.length
    Clean b c' ∧ Calm (j = some ·) c c' ∧ Near c' w.val ∧ (Build.Binary x.ring → x.op ≠ .Given → j = none → Fresh c'.plan w) := by
  obtain ⟨a, d⟩ := h.next (ls := []) (j := j) S g A (by simp [hl]) slot ok num (by simpa using units) le_rfl (by simp) (by simpa using hx)
    (fun w => by by_cases e : j = some w <;> simp [List.filter_cons, low, e]) fresh (by simp) (by simp)
  obtain ⟨u, v⟩ := Adds.last (t := []) S hn A (by simp) (by simp) rfl
  have l := S.lengths
  refine ⟨a, d, ⟨u.1, by erw [v]; rw [slotOf_eq slot]; exact near.1, by erw [v]; exact near.2⟩, fun r o e => ?_⟩
  exact a.fresh ⟨u.1, by erw [v]; exact r, by erw [v]; exact o⟩ h (by rw [wval (by omega)]) (by rw [hl]) A.nodes
    (by simp [low, e])
theorem none_still (h : Calm ((none : Option Wire) = some ·) c c') : Still c c' := h.weaken fun _ _ e => by cases e
theorem Near.here {w : Wire} (h : Near c w.val) : Build.Here c w := .inl h.2.1
theorem Clean.ready (h : Clean b c) {w} (hw : w < c.plan.nodes.val.length) : (SeedEngine.Batch.node c.plan w).ready.val ≤ 180 := (h.rounds.2 _ (bang_mem hw)).1

/-- The panel may send a form of this ring. -/
structure Sends (c : Program) (ring : Ring) (U : U32) (products : Prop) : Prop where
  sets : U.val ≠ 0 ∧ Build.Within U c.plan.parties.preparers ∧ Build.Panel c U products
  packed : (1 < c.plan.terms.slots.val ∧ c.packs = true) ∧ (ring = .Bit ∨ Build.Binary ring) ∧ U = c.plan.parties.preparers ∨ Build.slotOf c ring = 0#usize
/-- The form keeps the rules on rows. -/
structure Fair (b : ℕ) (c : Program) (f : Form) (ring : Ring) (k : ℕ) : Prop where
  names : Names c f ring k
  near : ∀ w ∈ reads f, Near c w
  plain : ¬ Build.Inner ring ∧ (∀ n, ring = .Z n → n.val ≤ b) ∧ 0 < k
  star : ∀ a ∈ f.star, StarOk c.plan ring k a.1.val a.2.val
theorem Fair.sendable (h : Fair b c f ring k) (S : St c n) (hn : n < 2 ^ 31) {U} (s : Sends c ring U (f.products.val ≠ [] ∨ f.star.isSome)) (kind a) :
    Build.Sendable c kind f U a ∧ (Build.head c f).slot = Build.slotOf c ring := by
  have l := S.lengths
  have hd := h.names.head
  have sub {w} (hw : w ∈ formWires f) : w ∈ reads f := List.mem_append_left _ hw
  have sl {w} (hw : w ∈ formWires f) : (node c.plan w).slot = Build.slotOf c ring := by
    rw [(h.near w (sub hw)).2.1, (h.names.wires w hw).2.1]
  have h0 := sl (bang_mem (List.length_pos_iff.2 h.names.some))
  refine ⟨⟨fun w hw => ?_, s.sets.2.2, ?_, by rw [hd.1]; exact h.plain.1, fun a ha => ⟨by rw [hd.1, hd.2]; exact h.star a ha, fun w hw => ?_⟩⟩, h0⟩
  · have i := h.names.wires w hw
    have v : (word w).val = w := wval (by have := i.1; omega)
    exact ⟨i.2.1.trans hd.1.symm, UScalar.eq_of_val_eq (i.2.2.trans hd.2.symm), Near.here (by rw [v]; exact h.near w (sub hw)),
      (sl hw).trans h0.symm, (h.near w (sub hw)).2.2⟩
  · rcases s.packed with ⟨x, y, z⟩ | z
    · exact .inl (Build.sends_packed x.2 x.1 (by rw [hd.1]; exact y.imp_right .inr) z)
    · exact .inr (by erw [h0]; rw [z]; rfl)
  · have : Near c w.val := h.near _ (List.mem_append_right _ (by
      simp only [starWires, show f.star = some a from ha]; simp at hw ⊢; rcases hw with rfl | rfl <;> simp))
    exact ⟨this.here, this.2.2⟩

variable (E : Engine) (W : Words64) (S : St c n) (h : Clean b c)
include E W S h
theorem source_cl (hr : Build.RingOk ring) (hi : ¬ Build.Inner ring) (h0 : 0 < k) (hk : k + Build.room ring k + 4 ≤ K) (hn : n + K < 2 ^ 31) :
    Script.source ring k c ⦃ w c' => (St c' (n + K) ∧ Goes c c' ∧ Live c' w ring k 0 ∧ Sourced c'.plan w) ∧
      Clean b c' ∧ Still c c' ∧ Near c' w.val ∧ (Build.Binary ring → Fresh c'.plan w) ∧ c.plan.nodes.val.length ≤ w.val ⦄ := by
  have v : (word k).val = k := wval (by omega)
  have ck : (Call.source .All ring (word k)).cost c ≤ K := by simp only [Call.cost, v]; omega
  refine both (source_ok E W S hr hk hn) ((made E W c).source _ _ _ (S.may (x := .source .All ring (word k)) hr ck hn)) fun t => ?_
  have A : Adds c (Build.source .All ring (word k) c).2 [_] [] [] := ⟨snoc_val (v := c.plan.nodes) (by have := S.lengths; omega), by simp; rfl, by simp; rfl,
    (drawn_adds S (by omega) .Source ring (word k) false (¬ Build.Inner ring)).2.choose_spec.choose_spec.choose_spec.1.regions, rfl, rfl, rfl⟩
  obtain ⟨a, d, e, g⟩ := h.node (j := none) S (by omega) t.2.1 A rfl rfl
    (need_ok.2 ⟨need_ok.2 ⟨need_ok.2 ⟨h.ok, hi⟩, trivial, .inl rfl⟩, v.symm ▸ h0⟩) rfl
    ((drawn_units S (by omega) .Source ring (word k) false (¬ Build.Inner ring)).imp_right (· _ A.nodes)) (by simp) (by simp) (by simp) ⟨rfl, rfl⟩
  exact ⟨a, none_still d, e, fun r => g r (by simp) rfl, (wval (n := c.plan.nodes.val.length) (by have := S.lengths; omega)).ge⟩
theorem given_cl {r : ℕ} (hr : Build.RingOk ring) (hi : ¬ Build.Inner ring) (h0 : 0 < k) (r' : r ≤ 180) (hk : k + r + 4 ≤ K) (ht : r * 512 ≤ n)
    (hn : n + K < 2 ^ 31) : Script.given ring k r c ⦃ w c' => (St c' (n + K) ∧ Goes c c' ∧ Live c' w ring k r ∧ IsOp c'.plan w .Given) ∧
      Clean b c' ∧ Still c c' ∧ Near c' w.val ⦄ := by
  have v : (word k).val = k := wval (by omega)
  have v' : (word r).val = r := wval (by omega)
  have ck : (Call.given ring (word k) (word r) 0#u32).cost c ≤ K := by simp only [Call.cost, v, v']; omega
  refine both (given_ok E W S hr hk ht hn) ((made E W c).given _ _ _ _ (S.may (x := .given ring (word k) (word r) 0#u32) hr ck hn)) fun t => ?_
  have A : Adds c (Build.given ring (word k) (word r) 0#u32 c).2 [_] [] [] :=
    ⟨snoc_val (v := c.plan.nodes) (by have := S.lengths; omega), by simp; rfl, by simp; rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  obtain ⟨a, d, e, -⟩ := h.node (j := none) S (by omega) t.2.1 A rfl rfl
    (need_ok.2 ⟨need_ok.2 ⟨h.ok, .inl rfl, hi⟩, v.symm ▸ h0⟩) rfl ⟨.same rfl, nofun⟩ ⟨v'.symm ▸ r', by simp⟩ (by simp) (by simp) ⟨rfl, rfl⟩
  exact ⟨a, none_still d, e⟩
theorem low_cl {a : Wire} {m r} (ha : Live c a (.Z m) k r) (na : Near c a.val) (h0 : 0 < k) (fr : lows c.plan a = 0) (hn : n + 4 < 2 ^ 31) :
    Script.low a c ⦃ w c' => (St c' (n + 4) ∧ Goes c c' ∧ Live c' w .Bit k r ∧ IsOp c'.plan w (.Low a)) ∧
      Clean b c' ∧ Calm (a = ·) c c' ∧ Near c' w.val ⦄ := by
  refine both (low_ok E W S ha hn) ((made E W c).low _ (S.may (x := .low a) (K := 4) ha.1 (by simp [Call.cost]) hn)) fun t => ?_
  have A : Adds c (Build.low a c).2 [_] [] [] :=
    ⟨snoc_val (v := c.plan.nodes) (by have := S.lengths; omega), by simp; rfl, by simp; rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  obtain ⟨x, d, e, -⟩ := h.node (j := some a) S (by omega) t.2.1 A rfl rfl
    (need_ok.2 ⟨need_ok.2 ⟨h.ok, ⟨m, ha.2.1.2.1⟩, na.2.2, na.here⟩, ha.2.1.2.2 ▸ h0⟩) rfl ⟨.same rfl, nofun⟩ ⟨h.ready ha.1.1, by simp⟩ (by simp)
    (by simpa using ⟨ha.1.1, fr⟩) ⟨rfl, rfl⟩
  exact ⟨x, d.weaken fun _ _ e => Option.some.inj e, e⟩
theorem sumOf_cl {l : Slice Wire} (one : Bool) (h0 : l.val ≠ []) (hl : ∀ w ∈ l.val, ∃ r, Live c w .Bit k r) (nl : ∀ w ∈ l.val, Near c w.val)
    (k0 : 0 < k) (hk : l.val.length + 4 ≤ K) (hn : n + K < 2 ^ 31) : Program.sum_of c l one ⦃ w c' => (St c' (n + K) ∧ Goes c c' ∧
      Live c' w .Bit k (Build.most (l.val.map fun x => (node c.plan x.val).ready.val)) ∧ ∃ v, IsOp c'.plan w (.Sum v one)) ∧
      Clean b c' ∧ Still c c' ∧ Near c' w.val ⦄ := by
  have ok : (Call.sumOf l.val one).Ok c := ⟨h0, fun x hx => (hl x hx).choose_spec.1⟩
  refine both (sumOf_ok E W S one h0 hl hk hn) ((made E W c).sumOf _ _ (S.may ok (by simp only [Call.cost]; omega) hn)) fun t => ?_
  have A : Adds c (Build.sumOf l.val one c).2 [_] [] [] :=
    ⟨snoc_val (v := c.plan.nodes) (by have := S.lengths; omega), by simp; rfl, by simp; rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  have r : Build.most (l.val.map fun x => (Build.wire c x).ready.val) ≤ 180 := most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact h.ready (hl w hw).choose_spec.1.1
  have f := (hl _ (bang_mem (List.length_pos_iff.2 h0))).choose_spec.2.1.2.2
  obtain ⟨a, d, e, -⟩ := h.node (j := none) S (by omega) t.2.1 A rfl rfl
    (need_ok.2 ⟨need_ok.2 ⟨h.ok, fun x hx => let i := (hl x hx).choose_spec.2.1
      ⟨i.2.1, UScalar.eq_of_val_eq (i.2.2.trans f.symm), (nl x hx).here⟩⟩, f ▸ k0⟩) rfl ⟨.same rfl, nofun⟩
    ⟨by show (word _).val ≤ _; rw [wval (by omega)]; exact r, by simp⟩ (by simp) (by simp) ⟨rfl, rfl⟩
  exact ⟨a, none_still d, e⟩
theorem output_cl {w : Wire} (hw : Has c w.val) (hn : n + 1 < 2 ^ 31) :
    Script.output w c ⦃ _a c' => (St c' (n + 1) ∧ Goes c c' ∧ Marked c'.plan w) ∧ Clean b c' ∧ Still c c' ⦄ := by
  have l := S.lengths
  have e : (Build.output w c).plan.nodes.val = c.plan.nodes.val.set w.val { Build.wire c w with output := true } := vec_val (by simp; omega)
  refine both (a := ((), Build.output w c)) (output_ok E W S hw hn)
    (by unfold Script.output; rw [(made E W c).output _ (S.may (x := .output w) hw le_rfl hn)]; exact map_pure _ _) fun t => ?_
  have g := t.2.1.grows
  have lw (y : Wire) : lows (Build.output w c).plan y = lows c.plan y := by
    simp only [lows, e, ← List.countP_eq_length_filter]
    rw [List.countP_set hw.1]
    have := List.countP_eq_length_filter (l := c.plan.nodes.val) (p := fun x => decide (x.op = .Low y))
    have : (c.plan.nodes.val[w.val]'hw.1).op = .Low y → 0 < c.plan.nodes.val.countP fun x => decide (x.op = .Low y) :=
      fun q => List.countP_pos_iff.2 ⟨_, List.getElem_mem hw.1, by simpa using q⟩
    simp only [Build.wire, node, getElem!_pos c.plan.nodes.val w.val hw.1]
    split
    · rename_i q; have := this (by simpa using q); omega
    · simp_all
  have old {x} (hx : x ∈ (Build.output w c).plan.nodes.val) : ∃ y ∈ c.plan.nodes.val, y.op = x.op ∧ y.ready = x.ready ∧ y.ring = x.ring := by
    rw [e] at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    exacts [⟨x, hx, rfl, rfl, rfl⟩, ⟨_, bang_mem hw.1, rfl, rfl, rfl⟩]
  have len : (Build.output w c).plan.nodes.val.length = c.plan.nodes.val.length := by rw [e]; simp
  refine ⟨⟨h.ok, ⟨h.rounds.1, fun x hx => ?_⟩, fun s m a ha y q => ?_, h.widths, ⟨fun L m y r => len ▸ h.known.1 L m y r, fun x hx y q => ?_⟩, fun x hx r i m p q => ?_, h.sizes⟩,
    t.2.1, rfl, fun _ _ q => q, fun y _ _ => lw y, id⟩
  · obtain ⟨y, m, a, d, -⟩ := old hx; exact a ▸ d ▸ h.rounds.2 y m
  · rw [(g.node _ (S.masks s m a ha)).2.1] at q
    obtain ⟨o, u, v⟩ := h.once s m a ha y q
    exact ⟨g.own o, (lw y).trans u, v⟩
  · obtain ⟨z, m, a, -⟩ := old hx; exact len ▸ h.known.2 z m y (a.trans q)
  · obtain ⟨z, u, a, -, d⟩ := old hx; exact h.numbers z u r i m (a.trans p) (d.trans q)
theorem turn_cl {s : ℕ} (hs : s < c.plan.terms.slots.val) (hn : n + 1 < 2 ^ 31) :
    Script.turnTo s c ⦃ _a c' => (St c' (n + 1) ∧ Goes c c') ∧ Clean b c' ∧ c'.slot = word s ∧ c'.plan = c.plan ⦄ := by
  have ok : (Call.turnTo (word s)).Ok c := by show (word s).val < _; rw [show (word s).val = s from by
    show (BitVec.ofNat _ s).toNat = s; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hs.trans c.plan.terms.slots.bv.isLt)]; exact hs
  exact both (a := ((), Build.turnTo (word s) c)) (turn_ok E W S hs hn)
    (by unfold Script.turnTo; rw [show Script.word s = word s from rfl, (made E W c).turnTo _ (S.may ok le_rfl hn)]; exact map_pure _ _)
    fun _ => ⟨⟨h.ok, h.rounds, h.once, h.widths, h.known, h.numbers, h.sizes⟩, rfl, rfl⟩

/-! ## Places -/
section
variable (hf : Fair b c f ring k) {U : ℕ} (hU : Sends c ring (Build.set U) (f.products.val ≠ [] ∨ f.star.isSome))
  (rows : ∀ w ∈ reads f, Own c.plan w → ∃ x, f.products.val = [(x, x)] ∧ f.linear = some x ∧ f.star = none)
include hf hU
theorem keep_cl (bits : ∀ w ∈ reads f, ¬ Own c.plan w) (d : readyOf c f + 1 ≤ 180) (hk : price c f ring k 0 ≤ K) (hn : n + K < 2 ^ 31) :
    Script.keep f U c ⦃ w c' => (St c' (n + K) ∧ Goes c c' ∧ Live c' w ring k (readyOf c f + 1) ∧ Kept c'.plan w ∧ ∀ w ∈ reads f, Read c'.plan w) ∧
      Clean b c' ∧ Still c c' ∧ Near c' w.val ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, ck, k8⟩ := sends_facts S hf.names .Kept (Build.set U) hk hn
  obtain ⟨sd, sl⟩ := hf.sendable S (by omega) hU .Kept (word 0)
  have l := S.lengths; have l' := h.sizes.1
  have z : (0#usize) = word 0 := by apply UScalar.eq_of_val_eq; rw [wval (by omega)]; rfl
  have ok : (Call.keep f (Build.set U) (word 0)).Ok c := ⟨hf.names.some, hf.names.has⟩
  have q := keep_eq f (Build.set U) (word 0) c
  dsimp only at q
  refine both (a := Build.keep f (Build.set U) (word 0) c) (keep_ok E W S hf.names U hk hn) (by unfold Script.keep; rw [z]; exact (made E W c).keep _ _ _ (S.may ok ck hn)) fun t => ?_
  have se : (Build.sends c .Kept f (Build.set U) (word 0)).senders = Build.set U := rfl
  have ss : (Build.sends c .Kept f (Build.set U) (word 0)).slot = (Build.head c f).slot := rfl
  have sk : (Build.sends c .Kept f (Build.set U) (word 0)).kind = .Kept := rfl
  generalize Build.sends c .Kept f (Build.set U) (word 0) = s at *
  subst s1
  have pp : Build.Sendable c .Kept f (Build.set U) (word 0) ∧ Build.slotOf c s.ring = s.slot := ⟨sd, (ss.trans sl).symm⟩
  obtain ⟨e, r, i, sl, D, -⟩ := drawn_adds S (by omega) .Mask s.ring s.count false _
  obtain ⟨un, nu⟩ := drawn_units S (by omega) .Mask s.ring s.count false (Build.Sendable c .Kept f (Build.set U) (word 0) ∧ Build.slotOf c s.ring = s.slot)
  have dk : (Build.drawn .Mask .All s.ring s.count false (Build.need c (Build.Sendable c .Kept f (Build.set U) (word 0) ∧
      Build.slotOf c s.ring = s.slot))).2.refused = false := need_ok.2 ⟨need_ok.2 ⟨need_ok.2 ⟨h.ok, pp⟩, trivial, .inl rfl⟩, s2 ▸ hf.plain.2.2⟩
  have ds : let d := (Build.drawn .Mask .All s.ring s.count false (Build.need c (Build.Sendable c .Kept f (Build.set U) (word 0) ∧
      Build.slotOf c s.ring = s.slot))).2; d.slot = c.slot ∧ d.plan.lines = c.plan.lines ∧ d.plan.numbers = c.plan.numbers ∧
      d.plan.parties = c.plan.parties := ⟨rfl, rfl, rfl, rfl⟩
  generalize Build.drawn .Mask .All s.ring s.count false _ = d at *
  obtain ⟨-, e2, A⟩ := after_mask (f := f) S (by omega) D s fun u o => { s with mask := some d.1, «public» := some u, out := some o }
  have m : d.1.val = c.plan.nodes.val.length := by rw [e, wval (by omega)]
  rw [q] at t ⊢
  have last := Adds.last S (by omega) A (by simp) (by simp [m]) e2
  obtain ⟨a, g⟩ := h.next (j := none) (ls := [_]) S t.2.1 A ((snoc_val (v := d.2.plan.lines) (by rw [ds.2.1]; omega)).trans (by rw [ds.2.1])) ds.1
    (need_ok.2 ⟨need_ok.2 ⟨dk, s2 ▸ hf.plain.2.2⟩, by show 0 < s.round.val; omega, s2 ▸ hf.plain.2.2, se ▸ hU.sets.1, ds.2.2.2 ▸ se ▸ hU.sets.2.1⟩)
    ds.2.2.1 ⟨un, by simpa using ⟨nu _ D.nodes, nofun⟩⟩ le_rfl (by simp [sk]; omega) (by simp; omega) (by simp) (by simp)
    (fun y hy a ha w e => by
      obtain rfl := List.mem_singleton.1 hy
      cases ha
      rw [node, A.nodes, m] at e; simp at e)
    (by simpa using ⟨hf.plain.2.1, fun w hw => ⟨(hf.names.has w hw).1, fun o => absurd o (bits w hw)⟩⟩)
  exact ⟨a, none_still g, last.1.1, by rw [last.2, slotOf_eq g.slot]; exact slotOf_eq ds.1 _, by rw [last.2]⟩
theorem keepUnder_cl {w : Wire} {m r} (hw : Live c w (.Z m) k r) (nw : Near c w.val) (sw : Sourced c.plan w) (fw : Fresh c.plan w) (bit : ring = .Bit)
    (bits : ∀ w ∈ reads f, ¬ Own c.plan w) (d : readyOf c f + 1 ≤ 180) (hk : price c f ring k 0 ≤ K) (hn : n + K < 2 ^ 31) :
    Script.keepUnder f U w c ⦃ u c' => (St c' (n + K) ∧ Goes c c' ∧ Told c'.plan u ring k (readyOf c f + 1) ∧
      (shown c'.plan u.val).ready.val = readyOf c f + 1) ∧ Clean b c' ∧ Calm (w = ·) c c' ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, ck, k8⟩ := sends_facts S hf.names .Kept (Build.set U) hk hn
  obtain ⟨sd, sl⟩ := hf.sendable S (by omega) hU .Kept (word 0)
  have l := S.lengths; have l' := h.sizes.1
  have z : (0#usize) = word 0 := by apply UScalar.eq_of_val_eq; rw [wval (by omega)]; rfl
  have ok : (Call.keepUnder f (Build.set U) (word 0) w).Ok c := ⟨⟨hf.names.some, hf.names.has⟩, hw.1⟩
  have R := (made E W c).keepUnder _ _ _ _ (S.may ok ck hn)
  refine both (a := ((Build.keepUnder f (Build.set U) (word 0) w c).1.2, (Build.keepUnder f (Build.set U) (word 0) w c).2))
    (keepUnder_ok E W S hf.names U hw.1 hk hn)
    (by unfold Script.keepUnder; rw [z, show Script.set U = Build.set U from rfl, R]; exact map_pure _ _) fun t => ?_
  clear R ok ck
  have se : (Build.sends c .Kept f (Build.set U) (word 0)).senders = Build.set U := rfl
  have ss : (Build.sends c .Kept f (Build.set U) (word 0)).slot = (Build.head c f).slot := rfl
  have sk : (Build.sends c .Kept f (Build.set U) (word 0)).kind = .Kept := rfl
  unfold Build.keepUnder at t ⊢
  generalize Build.sends c .Kept f (Build.set U) (word 0) = s at *
  subst s1
  extract_lets s' d u o p at t ⊢
  have D : Adds c d.2 [⟨.Bit, (node c.plan w.val).count, (node c.plan w.val).ready, 0#u32, false, Build.slotOf c .Bit, false, .Low w⟩] [] [] :=
    ⟨snoc_val (v := c.plan.nodes) (by omega), by simp; rfl, by simp; rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  have e : d.1.val = c.plan.nodes.val.length := wval (n := c.plan.nodes.val.length) (by omega)
  obtain ⟨-, G, i, op, -⟩ := sw
  obtain ⟨-, nb, un⟩ := h.numbers _ (bang_mem hw.1.1) G i m op hw.2.1.2.1
  have dk : d.2.refused = false := need_ok.2 ⟨need_ok.2 ⟨need_ok.2 ⟨h.ok, sd, bit, UScalar.eq_of_val_eq (hw.2.1.2.2.trans s2.symm),
    by rw [show s'.slot = _ from ss.trans sl, show s.ring = _ from bit]; simp [Build.slotOf], G, i, nb, op, un⟩, ⟨m, hw.2.1.2.1⟩, nw.2.2, nw.here⟩, hw.2.1.2.2 ▸ hf.plain.2.2⟩
  have ds : d.2.slot = c.slot ∧ d.2.plan.lines = c.plan.lines ∧ d.2.plan.numbers = c.plan.numbers ∧ d.2.plan.parties = c.plan.parties ∧
    d.2.plan.regions = c.plan.regions := ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear_value d
  obtain ⟨-, -, A⟩ := after_mask (f := f) S (by omega) D s
    fun u o => { s with mask := some d.1, «public» := some u, out := some o, read := true }
  have rw' := h.ready hw.1.1
  obtain ⟨a, g⟩ := h.next (j := some w) (ls := [_]) S t.2.1 A ((snoc_val (v := d.2.plan.lines) (by rw [ds.2.1]; omega)).trans (by rw [ds.2.1])) ds.1
    (need_ok.2 ⟨need_ok.2 ⟨dk, s2 ▸ hf.plain.2.2⟩, by show 0 < s.round.val; omega, s2 ▸ hf.plain.2.2, se ▸ hU.sets.1, ds.2.2.2.1 ▸ se ▸ hU.sets.2.1⟩)
    ds.2.2.1 ⟨.same ds.2.2.2.2, by simp [Numbers]⟩ le_rfl (by simp [sk]; omega) (by simp; omega)
    (fun y => by by_cases q : w = y <;> simp [List.filter_cons, q]) (by simpa using ⟨hw.1.1, fw.2.1⟩)
    (fun y hy a ha v q => by
      obtain rfl := List.mem_singleton.1 hy
      cases ha
      rw [node, A.nodes, e] at q
      obtain rfl : w = v := by simpa using q
      exact ⟨rfl, fw⟩)
    (by simpa using ⟨hf.plain.2.1, fun w hw => ⟨(hf.names.has w hw).1, fun o => absurd o (bits w hw)⟩⟩)
  exact ⟨a, g.weaken fun _ _ e => Option.some.inj e⟩
include rows in
theorem opens_cl {t : ℕ} (d : max (readyOf c f) t + 1 ≤ 180) (hk : price c f ring k t ≤ K) (hn : n + K < 2 ^ 31) :
    Script.opens f U t c ⦃ u c' => (St c' (n + K) ∧ Goes c c') ∧ Clean b c' ∧ Still c c' ∧ c'.plan.lines.val ≠ [] ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, ck, k8⟩ := sends_facts S hf.names .Open (Build.set U) hk hn
  obtain ⟨sd, sl⟩ := hf.sendable S (by omega) hU .Open (word t)
  have l := S.lengths; have l' := h.sizes.1
  have ok : (Call.open f (Build.set U) (word t)).Ok c := ⟨hf.names.some, hf.names.has⟩
  refine both (spec_mono (opens_ok E W S hf.names U t hk hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.1⟩) ((made E W c).opens _ _ _ (S.may ok ck hn)) fun y => ?_
  set s := Build.sends c .Open f (Build.set U) (word t)
  have A : Adds c (Build.open f (Build.set U) (word t) c).2 [] [⟨s.ring, s.count, s.round, false⟩]
      [{ s with «public» := some (word c.plan.publics.val.length) }] :=
    ⟨by simp; rfl, snoc_val (v := c.plan.publics) (by omega), snoc_val (v := c.plan.steps) (by omega), Nat.le_succ _, rfl, rfl, rfl⟩
  have L : (Build.open f (Build.set U) (word t) c).2.plan.lines.val = c.plan.lines.val ++ [_] := snoc_val (v := c.plan.lines) (by omega)
  obtain ⟨a, g⟩ := h.next (j := none) S y.2 A L rfl
    (need_ok.2 ⟨need_ok.2 ⟨h.ok, sd⟩, by show 0 < s.round.val; omega, s2 ▸ hf.plain.2.2, hU.sets.1, hU.sets.2.1⟩)
    rfl ⟨.same rfl, by simp⟩ le_rfl (by simp [show s.kind = .Open from rfl]; omega) (by simp) (by simp) (by simp) (by simp [s6])
    (by simpa [Square] using ⟨s1 ▸ hf.plain.2.1, fun w hw => ⟨(hf.names.has w hw).1, rows w hw⟩⟩)
  exact ⟨a, none_still g, fun e => by simpa using L.symm.trans e⟩
end

end Refine.Frazil.Joined
