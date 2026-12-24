import Refine.SeedEngineFirm.Proof.Builder.Tally.Defs
import Refine.SeedEngine.Proof.Full.Rules.Later
/-! # The lines and counts of one ring of a check of a firm program -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec most upto cuts Binary le_most most_le)
open Full (Firm Core Rest LineFits FormRing least lineWires mem_get)
variable {c : Program} {n after : ℕ} {P : Plan} {lines : List ℕ} {all : List (Ring × Ring × ℕ)} {R : Ring × Ring × ℕ}

/-! ## Levels end on one entry -/
theorem upto_zero (b : ℕ) : upto 0 b = 0 := by
  unfold upto; cases b <;> simp
theorem upto_mono {a a' : ℕ} (h : a ≤ a') (b : ℕ) : upto a b ≤ upto a' b := Nat.div_le_div_right (by omega)
theorem upto_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < upto a b := Nat.div_pos (by omega) hb
theorem later_one : ∀ {l : List ℕ} {x m : ℕ}, Check.Later x l → 0 < m → m ≤ x → l.foldl upto m = 1
  | [], _, _, h, a, b => le_antisymm (b.trans h) a
  | y :: _, _, m, ⟨h1, h2, h3⟩, a, b => later_one (m := upto m y) h3 (upto_pos a (by omega)) (upto_mono b _)
theorem prod_one : ∀ {l : List ℕ} {m : ℕ}, (∀ b ∈ l, 0 < b) → 0 < m → m ≤ l.prod → l.foldl upto m = 1
  | [], _, _, a, b => le_antisymm b a
  | x :: l, m, h, a, b => by
    have p := h x List.mem_cons_self
    refine prod_one (l := l) (m := upto m x) (fun y hy => h y (List.mem_cons_of_mem _ hy)) (upto_pos a p) ?_
    rw [upto, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul p, Nat.succ_mul, Nat.mul_comm]
    rw [List.prod_cons] at b; omega
/-- One level on the groups and the whole entries. -/
def cutBoth (split : Bool) (pack : ℕ) (n : ℕ × ℕ) (b : ℕ × ℕ) : ℕ × ℕ :=
  if split ∧ b.2 = 0 then (upto n.1 b.1, upto n.2 b.1) else (0, pack * upto n.1 b.1 + upto n.2 b.1)
theorem fold_flat (split : Bool) (pack : ℕ) : ∀ (l : List ℕ) (j m : ℕ), split = false ∨ 0 < j →
    (l.zipIdx j).foldl (cutBoth split pack) (0, m) = (0, l.foldl upto m)
  | [], _, _, _ => rfl
  | b :: l, j, m, h => by
    rw [List.zipIdx_cons, List.foldl_cons, cutBoth, if_neg (by rintro ⟨x, y⟩; simp_all), upto_zero, Nat.mul_zero, Nat.zero_add]
    exact fold_flat split pack l _ _ (.inr (by omega))
theorem eights_nil : eights P lines R = [] ↔ ¬ (P.parties.folds = true ∧ 0 < groups P lines R + singles P lines R) := by
  unfold eights
  dsimp only
  split <;> rename_i e
  · exact iff_of_false (by split <;> simp) (not_not.2 e)
  · exact iff_of_true rfl e
theorem counts_nil : counts P lines after all R = [] ↔ eights P lines R = [] := by
  rw [← fewest_nil, fewest]
  split <;> rename_i s
  · exact iff_of_false (List.length_pos_iff.1 (Full.least_length .. ▸ Full.depth_pos (single_pos s).2 0)) s.2.2
  · rfl
theorem splits_pos (h : Splits P lines R) : 0 < groups P lines R := by
  have := h.2.2
  by_contra e
  rw [show groups P lines R = 0 by omega, upto_zero] at this; omega
/-- With groups of products the first level has eight blocks, and so has the second one if groups stay whole. -/
theorem counts_groups (h : 0 < groups P lines R) (ne : counts P lines after all R ≠ []) : ∃ l, counts P lines after all R = 8 :: l ∧
    (Splits P lines R → ∃ l', l = 8 :: l') := by
  have e := not_not.1 (mt eights_nil.2 (mt counts_nil.2 ne))
  rw [counts, if_neg fun s => h.ne' s.2.1, eights]
  rw [if_pos e, if_neg (fun x : _ ∧ _ => h.ne' x.1)]
  split
  exacts [⟨_, rfl, fun _ => ⟨_, rfl⟩⟩, ⟨_, rfl, fun x => absurd x ‹_›⟩]
theorem counts_end (hR : R.2.2 ≤ 256) (hs : groups P lines R + singles P lines R < 2 ^ 33) (ne : counts P lines after all R ≠ []) {g w : ℕ}
    (hg : g ≤ groups P lines R) (hw : w ≤ singles P lines R) :
    (counts P lines after all R).zipIdx.foldl (cutBoth (decide (Splits P lines R)) R.2.2) (g, w + 1) = (0, 1) := by
  have e := not_not.1 (mt eights_nil.2 (mt counts_nil.2 ne))
  unfold counts
  split <;> rename_i s
  · obtain rfl : g = 0 := by have := s.2.1; omega
    obtain ⟨a, b, -⟩ := Full.least_facts (singles P lines R) (openRound P lines after all - 1 - stands P lines after R)
    rw [fold_flat _ _ _ _ _ (.inl (decide_eq_false fun x => (splits_pos x).ne' s.2.1)),
      prod_one (fun x hx => by have := a x hx; omega) (by omega) (by omega)]
  · unfold eights
    dsimp only
    rw [if_pos e]
    generalize hb : (if groups P lines R = 0 ∧ singles P lines R < 8 then singles P lines R + 1 else 8) = b
    have p : 0 < b := by rw [← hb]; split <;> omega
    obtain ⟨x, y⟩ := entries_lt hR p hs
    have u1 := upto_mono hg b
    have u2 := upto_mono (Nat.succ_le_succ hw) b
    have u3 := upto_pos (Nat.succ_pos w) p
    split <;> rename_i z <;> simp only [List.zipIdx_cons, List.foldl_cons, cutBoth, z, decide_true, decide_false, true_and, if_true,
      Nat.zero_add, one_ne_zero, if_false, Bool.false_eq_true, false_and] <;> rw [fold_flat _ _ _ _ _ (.inr (by omega))]
    · rw [later_one (Full.cuts_later (y.trans (by norm_num))) (Nat.add_pos_right _ (upto_pos u3 (by omega)))
        (Nat.add_le_add (Nat.mul_le_mul_left _ (upto_mono u1 8)) (upto_mono u2 8))]
    · rw [later_one (Full.cuts_later (x.trans (by norm_num))) (Nat.add_pos_right _ u3) (Nat.add_le_add (Nat.mul_le_mul_left _ u1) u2)]

/-! ## Lines -/
theorem on_slot (h : lines.Nodup) {s : ℕ} (hs : s < P.terms.slots.val) (ring : Ring) (f : ℕ → ℕ) :
    (((bySlot P lines ring).filter fun i => (line P i).slot.elim 0 (·.val) = s).map f).sum = ((inSlot P lines s ring).map f).sum :=
  (((List.perm_ext_iff_of_nodup ((bySlot_nodup h ring).filter _) (h.filter _)).2 fun i => by
    simp only [List.mem_filter, mem_bySlot, decide_eq_true_eq, Likes]
    exact ⟨fun x => ⟨x.1.1, x.2, x.1.2.2⟩, fun x => ⟨⟨x.1, x.2.1 ▸ hs, x.2.2⟩, x.2.1⟩⟩).map f).sum_eq
theorem le_groups {i : ℕ} (hi : i ∈ bySlot P lines R.1) :
    upto (line P i).count.val R.2.2 * (line P i).form.products.val.length ≤ groups P lines R ∧
    Check.starLanes P i + Check.joined P i ≤ singles P lines R := by
  obtain ⟨a, b, d⟩ := mem_bySlot.1 hi
  have m : i ∈ inSlot P lines _ R.1 := mem_inSlot.2 ⟨a, rfl, d⟩
  refine ⟨?_, ?_⟩ <;> refine le_trans ?_ (le_most (List.mem_map.2 ⟨_, List.mem_range.2 b, rfl⟩))
  exacts [List.le_sum_of_mem (List.mem_map.2 ⟨i, m, rfl⟩), le_add_right (List.le_sum_of_mem (List.mem_map.2 ⟨i, m, rfl⟩))]
theorem le_singles {i : ℕ} (hi : i ∈ bySlot P lines R.2.1) : (line P i).count.val * (line P i).form.products.val.length ≤ singles P lines R := by
  obtain ⟨a, b, d⟩ := mem_bySlot.1 hi
  have m : i ∈ inSlot P lines _ R.2.1 := mem_inSlot.2 ⟨a, rfl, d⟩
  refine le_trans ?_ (le_most (List.mem_map.2 ⟨_, List.mem_range.2 b, rfl⟩))
  exact le_add_left (List.le_sum_of_mem (List.mem_map.2 ⟨i, m, rfl⟩))
theorem no_lines (h : linesOf P lines R = []) : groups P lines R + singles P lines R = 0 := by
  have e (ring) (y : bySlot P lines ring = []) (s) (hs : s ∈ List.range P.terms.slots.val) : inSlot P lines s ring = [] :=
    List.flatMap_eq_nil_iff.1 y s hs
  obtain ⟨a, b⟩ := List.append_eq_nil_iff.1 h
  refine Nat.le_zero.1 (Nat.add_le_add (most_le fun x hx => ?_) (most_le fun x hx => ?_) : _ ≤ 0 + 0) <;>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx <;> simp [e _ a s hs, e _ b s hs]
theorem ring_facts (hR : R ∈ rings c) : packOf R.2.1 = R.2.2 ∧ (∀ a, Likes a R.1 → Narrow R.2.1 a ∧ a ≠ .K) ∧
    ∀ a, Likes a R.2.1 → a = R.2.1 ∧ ¬ LaneRing a ∧ ¬ Binary a := by
  rcases ring_cases hR with rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_, ?_⟩ <;> rintro a (rfl | ⟨⟨k, rfl⟩, x⟩) <;>
    simp_all [Narrow, Binary, LaneRing]
theorem mem_rowWires {L : Line} {w : ℕ} (h : w ∈ rowWires L) : w ∈ lineWires L ++ starWires L.form := by
  cases e : L.dot <;> simp only [rowWires, lineWires, reads, nats, e, List.map_append, List.mem_append, Option.toList, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil] at h ⊢ <;> tauto
section
variable (h : Firm c n) (g : Core c) {L : Line} (x : LineFits c L)
include h g x
theorem lineOk_of (hL : L ∈ c.plan.lines.val) : Slots.LineOk c.plan L ∧ (L.slot ≠ none → ∃ w < c.plan.nodes.val.length, (node c.plan w).ring = L.ring) := by
  have ne := (h.lines L hL).2.2.1
  obtain ⟨-, x2, x3, x4⟩ := x
  have parts : ∀ a ∈ L.parts.val, IsWire c.plan a.val L.ring L.count.val ∧ (node c.plan a.val).slot.val < c.plan.terms.slots.val ∧
      L.parts.val.length < 32 := fun a ha => ⟨(x3 a ha).2.1, (g.nodes _ (x3 a ha).2.1.1).2.2.2.1, (x3 a ha).2.2⟩
  unfold Slots.LineOk
  generalize L.slot = s at *
  cases s <;> dsimp only at x4 ⊢
  · obtain ⟨y1, y2, y3, y4, y5, a, ha, y6, y7⟩ := x4
    exact ⟨⟨by omega, fun d hd => by have := (x2 d hd).1.1; simp [y1] at this, parts, y2, y3, y7, y4, y5, a, ha, y1 ▸ y6⟩, fun e => absurd rfl e⟩
  obtain ⟨⟨y1, y2, -⟩, -, y3, y4, y5⟩ := x4
  have star : L.form.star ≠ none → ∃ k, L.ring = .Z k := fun e => by
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨_, -, z | z⟩ := y3.1 a ha
    · exact z.1
    · rcases z.1 with z | z <;> simp [z, FormRing, Full.Served, PlainRing] at y2
  have two : 0 < L.count.val ∧ ∃ w < c.plan.nodes.val.length, (node c.plan w).ring = L.ring := by
    cases e : L.dot with
    | none =>
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (ne e)
      obtain ⟨z1, z2, z3⟩ := y3.2.2 w hw
      exact ⟨z3 ▸ (g.nodes w z1).2.1, w, z1, z2⟩
    | some d =>
      obtain ⟨⟨-, ⟨-, -, ⟨z1, z2, z3, -⟩, -⟩, -, -, z4⟩, -, z5, -⟩ := x2 d e
      exact ⟨z5 ▸ Nat.mul_pos (Nat.mul_pos z2.1 z3.1) z1.1, _, z4.1, z4.2.1⟩
  refine ⟨⟨two.1, fun d hd => ?_, parts, y1, y3, star, fun a ha => (y4 a ha).1, fun u hu => (y5 u hu).1⟩, fun _ => two.2⟩
  obtain ⟨z1, z2, z3, z4, z5⟩ := x2 d hd
  refine ⟨z1, z2, z3, z4, by_contra fun e => ?_, z5⟩
  obtain ⟨k, e⟩ := star e
  have := z1.1; simp [e] at this
/-- What a line reads stands by the round reach, and its reply is given or opened. -/
theorem stands_by : (∀ w ∈ lineWires L ++ starWires L.form, (node c.plan w).ready.val ≤ Full.reach c) ∧ ∀ u ∈ L.public,
    (c.plan.run = false → (shown c.plan u.val).ready.val ≤ Full.reach c) ∧
    ((shown c.plan u.val).given = true ∨ ∃ s ∈ c.plan.steps.val, s.kind = .Open ∧ s.public = some u) := by
  obtain ⟨x1, -, -, x4⟩ := x
  generalize L.slot = s at *
  cases s <;> dsimp only at x4
  · obtain ⟨-, -, -, -, y1, _, -, -, y2⟩ := x4
    exact ⟨fun w hw => (x1 w (by simpa [Full.stars_none y2] using hw)).2, by simp [y1]⟩
  obtain ⟨⟨-, -, y1, -⟩, -, -, -, y2⟩ := x4
  refine ⟨fun w hw => (List.mem_append.1 hw).elim (x1 w · |>.2) (y1 w · |>.2), fun u hu => ⟨fun r => ?_,
    (y2 u hu).2.symm.imp (·.2.2.1) (·.2)⟩⟩
  obtain ⟨-, s, hs, z1, z2⟩ := (y2 u hu).told (.inr r)
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
  have e : c.plan.steps.val[p] = step c.plan p := (getElem!_pos c.plan.steps.val p hp).symm
  have := h.small
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, z3, -⟩ := (g.steps p hp).get (by have := (h.steps _ hs).1; rw [← e]; omega)
  have z4 : (shown c.plan u.val).ready = (step c.plan p).round := (z3 u (e ▸ z2)).2
  rw [z4, ← e]
  exact Full.round_le_reach hs (by simp [z1])
end

/-! ## One ring -/
/-- A run of under 2^31 units whose lines have its name, or a batch with no star whose weights come after all that lines read. -/
def Timely (c : Program) (n : ℕ) (lines : List ℕ) (after : ℕ) : Prop :=
  c.plan.run = true ∧ n < 2 ^ 31 ∧ (∀ i ∈ lines, (line c.plan i).«name» = c.«name».1) ∨
  c.plan.run = false ∧ after = c.plan.weighed.val ∧ Full.reach c ≤ after ∧ ∀ L ∈ c.plan.lines.val, L.form.star = none
theorem size_lt (h : Firm c n) (y : Timely c n lines after) {l : List ℕ} (h1 : l.Nodup) (h2 : ∀ i ∈ l, i < c.plan.lines.val.length) :
    (l.map fun i => (line c.plan i).count.val * ((line c.plan i).form.products.val.length + 1) + Check.starLanes c.plan i +
      Check.joined c.plan i).sum < cap := by
  have a := (Full.Code.sum_among c.plan.lines.val Full.Code.weightOf h1 h2).trans h.sums.2.2.1
  have b := Full.Code.sum_among c.plan.lines.val (Full.starOf c.plan) h1 h2
  have d : (c.plan.lines.val.map (Full.starOf c.plan)).sum + n < cap := by
    have := h.small
    have := h.stars
    rcases y with y | y
    · unfold cap; omega
    · rw [List.sum_eq_zero fun x hx => by
        obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
        simp [Full.starOf, Full.stars_none (y.2.2.2 L hL)]]
      unfold cap; omega
  refine lt_of_le_of_lt (le_trans ?_ (Nat.add_le_add b a)) d
  rw [← List.sum_map_add]
  refine List.sum_le_sum fun i _ => ?_
  change _ ≤ Full.starOf c.plan (line c.plan i) + Full.Code.weightOf (line c.plan i)
  have u1 : Check.joined c.plan i ≤ _ := Full.Code.dotted_le (line c.plan i)
  have u2 : Check.starLanes c.plan i ≤ Full.starOf c.plan (line c.plan i) := by
    unfold Check.starLanes Full.starOf starWires; cases (line c.plan i).form.star <;> simp
  have u3 := Nat.mul_le_mul_right ((line c.plan i).form.products.val.length + 1) (Nat.le_add_right (line c.plan i).count.val 1)
  unfold Full.Code.weightOf
  omega
theorem rows_of (h : Firm c n) (hl : lines.Nodup ∧ ∀ i ∈ lines, i < c.plan.lines.val.length) (g : Core c) (r : Rest c)
    (y : Timely c n lines after) (hR : R ∈ taking c.plan lines (rings c)) {t : Test} (e1 : t.ring = R.2.1)
    (e2 : nats t.small.val = bySlot c.plan lines R.1) (e3 : nats t.whole.val = bySlot c.plan lines R.2.1)
    (e4 : t.weighed.val = weighedAt c.plan lines after (rings c) R) (e5 : nats t.blocks.val = counts c.plan lines after (rings c) R)
    (e6 : t.split = decide (Splits c.plan lines R)) (e7 : t.lasts.val.map (·.slot.val) = (List.range c.plan.terms.slots.val).filter fun s =>
      counts c.plan lines after (rings c) R ≠ [] ∧ ∃ i ∈ linesOf c.plan lines R,
        Slots.Multiplies (line c.plan i) ∧ (line c.plan i).slot.elim 0 (·.val) = s)
    (e8 : (∃ s, GapPart c.plan R.2.1 s) → t.gap.val ≠ []) : Rows c.plan c.«name».1 t := by
  have hR' := taking_sub.subset hR
  obtain ⟨f1, f2, f3⟩ := ring_facts hR'
  obtain ⟨p1, p2, -⟩ := rings_ok hR'
  obtain ⟨-, -, t1, t2⟩ := in_time (after := after) hR
  obtain ⟨c1, c2⟩ := Sized.counts_small h hl hR' after (rings c)
  have sz := Sized.sizes_le h hl hR'
  have sm := h.small
  have o : Slots.order t = linesOf c.plan lines R := by rw [Slots.order, e2, e3]; rfl
  have lt {i} (hi : i ∈ linesOf c.plan lines R) := hl.2 i (mem_linesOf.1 hi).1
  have lm {i} (hi : i ∈ linesOf c.plan lines R) : line c.plan i ∈ c.plan.lines.val := mem_get (lt hi)
  have ok {i} (hi : i ∈ linesOf c.plan lines R) := lineOk_of h g (r.lines _ (lm hi)) (lm hi)
  have nil : t.blocks.val = [] ↔ counts c.plan lines after (rings c) R = [] := by rw [← e5]; simp [nats]
  have len : t.blocks.val.length = (counts c.plan lines after (rings c) R).length := by rw [← e5]; simp [nats]
  have whole {i} (hi : i ∈ bySlot c.plan lines R.2.1) : (line c.plan i).ring = R.2.1 ∧ (line c.plan i).dot = none ∧
      (line c.plan i).parts.val = [] ∧ (line c.plan i).form.star = none := by
    obtain ⟨a, b, d⟩ := f3 _ (mem_bySlot.1 hi).2.2
    have m : i ∈ linesOf c.plan lines R := List.mem_append_right _ hi
    obtain ⟨-, z1, z2, -⟩ := r.lines _ (lm m)
    refine ⟨a, Option.eq_none_iff_forall_not_mem.2 fun x hx => b ((z1 x hx).1.1.imp id .inr),
      List.eq_nil_iff_forall_not_mem.2 fun x hx => b (z2 x hx).1, by_contra fun e => ?_⟩
    have := (ok m).1.2.2.2
    split at this
    exacts [d (this.2.2.1 e), e this.2.2.1]
  have grouped {i} (hi : i ∈ bySlot c.plan lines R.1) (e : (line c.plan i).form.products.val ≠ []) : 0 < groups c.plan lines R :=
    (Nat.mul_pos (upto_pos (ok (List.mem_append_left _ hi)).1.1 p1) (List.length_pos_iff.2 e)).trans_le (le_groups hi).1
  have mem {a} (ha : a ∈ t.lasts.val) := List.mem_filter.1 (e7 ▸ List.mem_map_of_mem (f := fun x : Last => x.slot.val) ha)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ⟨lt (o ▸ hi), (ok (o ▸ hi)).1⟩,
    size_lt h y (o ▸ linesOf_nodup hl.1 hR') fun i hi => lt (o ▸ hi), ⟨by omega, e5 ▸ c2, fun a ⟨i, hi, b⟩ => ?_, fun a => ?_⟩,
    ⟨e7 ▸ List.pairwise_lt_range.filter _, fun a => ?_, fun a i hi b => ?_⟩, fun a b i hi x => ?_, fun a ha => ?_,
    ⟨o ▸ linesOf_nodup hl.1 hR', fun a b => a (nil.2 (counts_nil.2 (eights_nil.2 fun x => ?_))), ?_⟩, fun i hi => ?_,
    fun a => UScalar.eq_of_val_eq ?_⟩
  · rw [e2] at hi
    obtain ⟨a, b⟩ := f2 _ (mem_bySlot.1 hi).2.2
    have m : i ∈ linesOf c.plan lines R := List.mem_append_left _ hi
    have s : (line c.plan i).slot ≠ none := fun e => by
      have := (r.lines _ (lm m)).2.2.2
      rw [e] at this
      exact b this.1
    exact ⟨e1 ▸ a, s, (ok m).2 s⟩
  · have := whole (e3 ▸ hi)
    exact ⟨e1 ▸ this.1, this.2.1, this.2.2.1⟩
  · obtain ⟨l, x, -⟩ := counts_groups (grouped (e2 ▸ hi) b) (mt nil.2 a)
    rw [Slots.blocks, e5, x]; rfl
  · have s : Splits c.plan lines R := of_decide_eq_true (e6 ▸ a)
    have := splits_pos s
    obtain ⟨l, x, z⟩ := counts_groups (after := after) (all := rings c) this
      fun z =>
      eights_nil.1 (counts_nil.1 z) ⟨s.1, by omega⟩
    obtain ⟨l, rfl⟩ := z s
    exact ⟨e1 ▸ s.2.1, by simp [len, x], by rw [Slots.blocks, e5, x]; rfl⟩
  · exact List.eq_nil_iff_forall_not_mem.2 fun x hx => (of_decide_eq_true (mem hx).2).1 (nil.1 a)
  · have : (line c.plan i).slot.elim 0 (·.val) ∈ t.lasts.val.map (·.slot.val) := by
      rw [e7, List.mem_filter, decide_eq_true_eq]
      exact ⟨List.mem_range.2 (mem_linesOf.1 (o ▸ hi)).2.1, mt nil.2 a, i, o ▸ hi, b, rfl⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true e⟩)
  · refine eights_nil.1 (counts_nil.1 (nil.1 a)) ⟨b, ?_⟩
    rw [o] at hi
    rcases List.mem_append.1 hi with z | z
    · have := (le_groups z).2
      have k := (ok hi).1
      unfold Check.starLanes Check.joined at this
      rcases x with x | x | x
      · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 x
        obtain ⟨a1, -, -, a2⟩ := (k.2.1 d hd).1.2.1.sizes
        have := Nat.mul_pos a2.1 a1.1
        simp only [hd, Option.elim_some] at *; omega
      · have := grouped z x; omega
      · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 x
        have := (g.nodes _ ((h.lines _ (lm hi)).2.1 d.2.val (by simp [starWires, hd])).2).2.1
        simp only [hd, Option.elim_some] at *; omega
    · obtain ⟨-, a1, -, a2⟩ := whole z
      have := Nat.mul_pos (ok hi).1.1 (List.length_pos_iff.2 ((x.resolve_left (· a1)).resolve_right (· a2)))
      have := le_singles z
      omega
  · have s := List.mem_range.1 (mem ha).1
    unfold EndsAt
    simp only [e1, f1, e2, e3, e5, e6, on_slot hl.1 s]
    exact counts_end p2 (by omega) (of_decide_eq_true (mem ha).2).1 (le_most (List.mem_map_of_mem (mem ha).1))
      (le_most (List.mem_map_of_mem (mem ha).1))
  · have := no_lines (o ▸ b); omega
  · exact (of_decide_eq_true (List.mem_filter.1 hR).2).imp (o ▸ id) fun ⟨i, hi⟩ => e8 ⟨0, i, hi, .inl rfl⟩
  · rw [o] at hi
    obtain ⟨-, s1, -, s2, s3, -⟩ := h.lines _ (lm hi)
    obtain ⟨b1, b2⟩ := stands_by h g (r.lines _ (lm hi))
    have st := le_stands (after := after) hi
    rw [e4]
    refine ⟨fun x => (y.resolve_right fun z => by simp [z.1] at x).2.2 i (mem_linesOf.1 hi).1, fun w hw => have m := mem_rowWires hw
      ⟨(List.mem_append.1 m).elim (s2 w) fun z => (s1 w z).2, ?_⟩, fun u hu => ⟨s3 u hu, ?_, (b2 u hu).2⟩⟩ <;> rcases y with y | y
    · exact (le_most (List.mem_append_left _ (List.mem_map_of_mem m))).trans (st.trans (t1 y.1))
    · exact (b1 w m).trans (y.2.2.1.trans (t2 y.1).ge)
    · exact (le_most (List.mem_append_right _ (List.mem_map.2 ⟨u, by simpa using hu, rfl⟩))).trans (st.trans (t1 y.1))
    · exact ((b2 u hu).1 y.1).trans (y.2.2.1.trans (t2 y.1).ge)
  · rw [e4, t2 a]
    exact (y.resolve_left fun z => by simp [z.1] at a).2.1

end Refine.SeedEngineFirm.Builder
