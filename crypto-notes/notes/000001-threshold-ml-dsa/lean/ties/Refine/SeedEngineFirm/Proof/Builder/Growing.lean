import Refine.SeedEngineFirm.Proof.Builder.Sizes
/-! # Copies, tallies and grow keep Firm, and so does each call -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.audit (Taken)
open Build (word vec snoc most need wire head bare told one addNode addShown addStep word_val vec_val snoc_val vec_nil most_le le_most)
open Full (Firm FormRing WireRing Held Formed Fine Laid Turned Starts lanesOf room dotCost lateAt word_le mem_get get_left sum_take sum_all
  mapM_keeps lineWires served_bit settle place filed scale)
variable {c : Program} {n m : ℕ} {P : Plan}

/-! ## Copies -/
theorem firm_ring {b : ℕ} {r : Ring} (hb : b ≤ 41) (h : FirmRing b r) : WireRing r := by
  rcases h with h | h | ⟨k, h1, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
  exacts [.inl (.inl (.inl h)), .inl (.inl (.inr h)), .inl (.inr ⟨rfl, k, rfl, h1, by omega⟩), .inr ⟨rfl, k, rfl, h1, by omega⟩]
theorem mem_readBy {L : Line} {w : ℕ} : w ∈ readBy L ↔ w ∈ lineWires L := by
  simp only [readBy, lineWires, formWires, nats, List.map_append, List.mem_append, List.map_flatMap, List.map_cons, List.map_nil]
  tauto
theorem forall₂_right {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {y} (hy : y ∈ b) : ∃ x ∈ a, R x y := by
  induction h with
  | nil => cases hy
  | cons r _ ih => exact (List.mem_cons.1 hy).elim (fun e => ⟨_, List.mem_cons_self, e ▸ r⟩) fun e => let ⟨x, a, b⟩ := ih e; ⟨x, .tail _ a, b⟩
/-- Each wire of the copy of a line is the copy of a wire of the line. -/
theorem Mirrors.wires {t : Taken} {L K : Line} (h : Mirrors t L K) {w : ℕ} (hw : w ∈ lineWires K) : ∃ a b, Img t a b ∧ b.val = w := by
  simp only [lineWires, formWires, nats, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (((⟨p, hp, e⟩ | ⟨b, hb, e⟩) | ⟨b, hb, e⟩) | ⟨b, hb, e⟩) | ⟨d, hd, e⟩
  · obtain ⟨x, -, y⟩ := forall₂_right h.products hp
    exact e.elim (⟨_, _, y.1, ·.symm⟩) (⟨_, _, y.2, ·.symm⟩)
  · obtain ⟨x, -, y⟩ := forall₂_right h.linear hb; exact ⟨_, _, y, e⟩
  · obtain ⟨x, -, y⟩ := forall₂_right h.wire hb; exact ⟨_, _, y, e⟩
  · obtain ⟨x, -, y⟩ := forall₂_right h.parts hb; exact ⟨_, _, y, e⟩
  · obtain ⟨x, -, _, _, rfl, y⟩ := forall₂_right h.dot hd
    exact e.elim (⟨_, _, y.1, ·.symm⟩) (⟨_, _, y.2, ·.symm⟩)
theorem Mirrors.joined {t : Taken} {L K : Line} (h : Mirrors t L K) : Full.joinedOf K = Full.joinedOf L ∧ (K.dot = none ↔ L.dot = none) := by
  have := h.dot
  unfold Full.joinedOf
  cases e : L.dot <;> cases e' : K.dot <;> simp only [e, e', Option.toList] at this <;> cases this
  · simp
  · obtain ⟨_, _, rfl, -⟩ := ‹ImgDot ..›; simp
theorem Mirrors.form {t : Taken} {L K : Line} (h : Mirrors t L K) (e : formWires K.form = []) : formWires L.form = [] := by
  have a := h.products.length_eq; have b := h.linear.length_eq
  simp only [formWires, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, nats] at e ⊢
  rw [e.2] at b
  refine ⟨fun x hx => ?_, List.length_eq_zero_iff.1 b⟩
  obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (a ▸ List.length_pos_of_mem hx)
  exact absurd (e.1 y hy) (by simp)
theorem _root_.Refine.SeedEngineFirm.FirmOk.online (h : FirmOk P) (r : P.run = true) : OnlineOk P := by simpa [r] using h.mode
theorem line_mem {i : ℕ} (hi : i < P.lines.val.length) : line P i ∈ P.lines.val := mem_get hi
/-- A line of a firm run has a form or a dot, and a slot under 32. -/
theorem _root_.Refine.SeedEngineFirm.FirmOk.line (h : FirmOk P) (r : P.run = true) {L : Line} (hL : L ∈ P.lines.val) : L.form.products.val = [] ∧
    (L.dot = none → formWires L.form ≠ []) ∧ ∀ s ∈ L.slot, s.val < 32 := by
  refine ⟨((h.online r).lines L hL).2.1, (h.formed L hL).1, fun s e => ?_⟩
  have := (h.lines L hL).1.2.2.2
  have b := h.terms.2.2
  simp only [show L.slot = some s from e] at this
  omega
theorem Adding.firm {S k} {s : Program × Taken} {t : Taken} (a : Adding P S (c, t) s k) (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (hP : FirmOk P)
    (hm : n + k ≤ m) (hS : ∀ w ∈ S, w < P.nodes.val.length ∧ (node P w).count.val ≤ m) : Firm s.1 m := by
  obtain ⟨N, a1, a2, a3⟩ := a.nodes
  have := h.lengths.1
  have e : s.1 = (Full.addNodes N c).2 := by
    rw [a.same.1]; simp only [Full.addNodes]; congr 2
    exact alloc.vec.Vec.ext _ _ (a1.trans (vec_val (l := c.plan.nodes.val ++ N) (by simp; omega)).symm)
  refine e ▸ h.addNodes hs N (by omega) (by omega) fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := a3 x hx
  have s := hP.terms.2.2
  exact ⟨firm_ring (hP.rings.1.trans (by norm_num)) (hP.rings.2 (node P w) (mem_get (hS w hw).1)), (hS w hw).2, Nat.zero_le _,
    (hP.nodes w (hS w hw).1).2.2.2.1.trans_le (by omega), nofun, nofun⟩
theorem Adding.lt {S k} {s : Program × Taken} {t : Taken} (a : Adding P S (c, t) s k) (ht : ∀ a ∈ t.wires.val, a.2.val < c.plan.nodes.val.length) {x y : Wire}
    (h : Img s.2 x y) : y.val < s.1.plan.nodes.val.length := by
  obtain ⟨N, a1, -⟩ := a.nodes
  obtain ⟨l, a2, -, a3⟩ := a.wires
  unfold Img at h
  rcases List.mem_append.1 (a2 ▸ h) with h | h
  · have : y.val < _ := ht _ h
    simp [a1]; omega
  · exact (a3 _ h).2.2.1
theorem firm_copy (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {i : Usize} {t : Taken} (hx : (Call.copy P i t).Ok c)
    (h1 : (Call.copy P i t).cost c ≤ m) (h2 : n + (Call.copy P i t).adds c ≤ m) : Firm (importLine P i.val (c, t)).2.1 m := by
  obtain ⟨hP, run, -, -, hi, st, cp⟩ := hx
  simp only [Call.cost, Call.adds] at h1 h2
  have := h.lengths
  obtain ⟨s, K, a, M, e⟩ := import_parts (P := P) i.val c t ⟨by simp only; omega, by simp only; omega⟩
  obtain ⟨l1, l2, l3⟩ := hP.line run (line_mem hi)
  have r := firm_ring (hP.rings.1.trans (by norm_num)) (hP.lines _ (line_mem hi)).2.1
  have w := (hP.size.2.2.2.lines _ (line_mem hi)).2.1
  generalize line P i.val = L at *
  have f := a.firm h hs hP (by omega) fun x hx => ⟨w x hx, le_trans (List.single_le_sum (by simp) _
    (List.mem_map_of_mem (f := fun w => (node P w).count.val) hx)) (by omega)⟩
  have lines : s.1.plan.lines = c.plan.lines := by rw [a.same.1]
  have pubs : s.1.plan.publics = c.plan.publics := by rw [a.same.1]
  have j : Full.joinedOf L = L.dot.elim 0 fun d => (max d.rows.val d.cols.val + 1) * d.inner.val * d.outer.val := by
    unfold Full.joinedOf; cases L.dot <;> simp [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
  have row (d : Program) (u) (hd : Firm d m) (e1 : d.plan.lines = c.plan.lines) (e2 : d.plan.nodes = s.1.plan.nodes)
      (hu : ∀ x ∈ u, x.val < d.plan.publics.val.length) : Firm (Full.addRow { K with «public» := u } d) m := by
    refine hd.addRow' ?_ ⟨M.same.1 ▸ r, M.same.2.2.2.trans st, fun x y => l2 (M.joined.2.1 x) (M.form y), fun x hx => ?_, hu, M.same.2.2.1 ▸ l3⟩
    · have := h.sums.2.2.1
      show _ + ((K.count.val + 1) * (K.form.products.val.length + 1) + Full.joinedOf K) ≤ m
      rw [e1, M.same.2.1, ← M.products.length_eq, l1, M.joined.1, j]; simp only [List.length_nil]; omega
    · obtain ⟨_, _, y, rfl⟩ := M.wires hx
      exact e2 ▸ a.lt (fun z hz => (cp.wires z hz).2.1.1) y
  rw [e]
  split
  · exact row _ _ f lines rfl nofun
  · refine row _ _ (f.addShown' (by rw [pubs]; omega) _ _ ⟨by omega, Nat.zero_le _⟩) lines rfl ?_
    rintro _ ⟨⟩
    show _ < (snoc s.1.plan.publics _).val.length
    rw [snoc_val _ (by rw [pubs]; omega)]; simpa using Nat.lt_succ_of_le (word_le _)

/-! ## Tallies and grow -/
theorem uncovered_fits (c : Program) (u : ℕ) : (uncovered c u).Nodup ∧ ∀ i ∈ uncovered c u, i < c.plan.lines.val.length :=
  ⟨(Full.uncovered_fits c).1.filter _, fun i h => (Full.uncovered_fits c).2 i (List.mem_filter.1 h).1⟩
/-- The program on which tally calls tallied. -/
abbrev taking' (c : Program) (upto : Usize) : Program :=
  need { settle c with growth.covered := vec ((settle c).growth.covered.val.mapIdx fun i b => b || decide (i ∈ uncovered (settle c) upto.val)) }
    ((settle c).plan.run ∧ (IsAudit (settle c).plan → tallies (settle c).plan = []))
theorem tally_eq (upto after : Usize) (c : Program) : tally upto after c = tallied (uncovered (settle c) upto.val) after.val (taking' c upto) := rfl
theorem firm_taking (h : Firm c n) (upto : Usize) : Firm (taking' c upto) n := (h.settle.covered (by simp)).need _
/-- The regions after place, under any bound k that the old ones keep. -/
theorem turned_all (h : Firm c n) {k : ℕ} (hl : Full.Laid c.plan.regions.val k) :
    Turned c.plan.regions.val k (place c).plan.regions.val ∧ (place c).plan.regions.val.length = c.plan.regions.val.length := by
  have g := h.grown.2.2.2.1
  have := h.small; have := h.regions_le
  have e : (c.plan.regions.val.take c.growth.regions.val).length = c.growth.regions.val := by simpa using g
  have t := Turned.fold hl h.lens_lt (c.plan.regions.val.length - c.growth.regions.val) _ (by omega) (.take hl g)
  rw [e] at t
  rwa [show (place c).plan.regions.val = _ from vec_val (by rw [t.2]; omega)]
theorem firm_place (h : Firm c n) : Firm (place c) n := h.place
theorem firm_widened (h : Firm c n) : Firm (widened c) n := by
  unfold widened
  dsimp only
  split
  · exact h
  · exact (firm_onSame h ({ · with wide := c.wide.getD 0#usize }) (fun _ => rfl) fun F e => { h.extra F e with }).need _
/-- The program that grow tests. -/
abbrev ripe (c : Program) : Program := tested (widened (place (settle c)))
theorem firm_ripe (h : Firm c n) : Firm (ripe c) n := (firm_widened (firm_place h.settle)).need _
theorem filed_nats (P : Plan) {R : ℕ} (hR : R < 2 ^ 32) (hP : P.steps.val.length < 2 ^ 32) :
    (filed P R).val.length = R ∧ (filed P R).val.map (fun v => nats v.val) = Full.filedTo P P.steps.val.length R := by
  have e : (filed P R).val = _ := vec_val (by simpa using hR)
  refine ⟨by simp [e], ?_⟩
  rw [e, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  have l := List.length_filter_le (fun p => decide ((step P p).round.val = r)) (List.range P.steps.val.length)
  simp only [Function.comp, List.length_range] at l ⊢
  rw [vec_val (by simp only [List.length_map]; omega), nats, List.map_map]
  exact (List.map_congr_left fun p hp => word_val (by have := List.mem_range.1 (List.mem_filter.1 hp).1; omega)).trans (List.map_id _)
/-- The program after grow has given a plan. -/
def grown (d : Program) : Program := { d with
  plan.rounds := filed d.plan (lastRound d.plan), growth.steps := word d.plan.steps.val.length
  growth.nodes := word d.plan.nodes.val.length, growth.regions := word d.plan.regions.val.length }
theorem grow_cases (c : Program) : (ripe c).refused = true ∧ grow c = (none, ripe c) ∨
    (ripe c).refused = false ∧ grow c = (some (grown (ripe c)).plan, grown (ripe c)) := by
  unfold grow ripe grown
  cases h : (tested (widened (place (settle c)))).refused <;> simp [h]
theorem firm_grow (h : Firm c n) : Firm (grow c).2 n := by
  have h1 := firm_ripe h
  rcases grow_cases c with ⟨-, e⟩ | ⟨ok, e⟩ <;> rw [e]
  · exact h1
  unfold grown
  have R : lastRound (ripe c).plan < 256 := ((Build.need_refused ..).1 ok).2.2.2.2.2.2
  generalize ripe c = d at *
  have := h1.small; have := h1.lengths; have := h1.steps_le; have := h1.regions_le; have := h1.grown
  have w : (word d.plan.steps.val.length).val = _ := word_val (by omega)
  have w2 := word_le d.plan.nodes.val.length
  have w3 := word_le d.plan.regions.val.length
  obtain ⟨e1, e2⟩ := filed_nats d.plan (R := lastRound d.plan) (by omega) (by omega)
  exact { h1 with
    grown := by simp only [w]; omega
    rounds := by
      simp only [w, e1, e2]
      exact ⟨le_rfl, fun p hp => ⟨(h1.steps _ (mem_get hp)).2.2.2.1 ok,
        le_max_of_le_left (le_most (List.mem_append_left _ (List.mem_map_of_mem (mem_get hp))))⟩, rfl⟩ }

end Refine.SeedEngineFirm.Builder
