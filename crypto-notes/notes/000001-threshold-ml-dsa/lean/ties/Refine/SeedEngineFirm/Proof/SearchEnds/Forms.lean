import Refine.SeedEngineFirm.Proof.SearchEnds.Desk
import Refine.SeedEngineFirm.Proof.SearchEnds.Start
import Refine.SeedEngineFirm.Proof.Dispute.Facts
/-! # The parts of a row as curves -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}
variable {P : Plan} {L : Line} {i k : ℕ} {c : List (List R)}

/-- The part of a row in slot s, from values by their number. -/
def partFn (P : Plan) (L : Line) (i : ℕ) (c : ℕ → R) (s : ℕ) : R :=
  (if L.slot.elim 0 (·.val) = s then ∑ k ∈ range (pairs P L i).length, c (2 * k) * c (2 * k + 1) else 0) +
    ∑ k ∈ range (linear P L i).length, (linear P L i)[k]?.elim 0 fun a =>
      if a.2.2 = s then (if a.2.1 then -1 else 1) * c (2 * (pairs P L i).length + k) else 0
theorem partOf_eq (c : List R) (s : ℕ) : partOf P L i c s = partFn P L i (c.getD · 0) s := by rw [partOf, Slots.sum_mapIdx]; rfl
theorem reads_length : (reads P L i).length = 2 * (pairs P L i).length + (linear P L i).length := by
  rw [reads, List.length_append, List.length_map, ← both_length]
theorem partFn_mem (S : Subring R) {c : ℕ → R} (h : ∀ k < (reads P L i).length, c k ∈ S) (s : ℕ) : partFn P L i c s ∈ S := by
  rw [reads_length] at h
  refine add_mem ?_ (sum_mem fun k hk => ?_)
  · split
    exacts [sum_mem fun k hk => have := mem_range.1 hk; mul_mem (h _ (by omega)) (h _ (by omega)), zero_mem _]
  · rw [List.getElem?_eq_getElem (mem_range.1 hk), Option.elim_some]
    split
    · exact mul_mem (by split; exacts [neg_mem (one_mem _), one_mem _]) (h _ (by have := mem_range.1 hk; omega))
    · exact zero_mem _
theorem partFn_congr {e : R} {c c' : ℕ → R} (h : ∀ k < (reads P L i).length, e * c k = e * c' k) (s : ℕ) :
    e * partFn P L i c s = e * partFn P L i c' s := by
  rw [reads_length] at h
  simp only [partFn, mul_add, mul_sum, mul_ite, mul_zero]
  refine congrArg₂ _ (if_congr .rfl (sum_congr rfl fun k hk => ?_) rfl) (sum_congr rfl fun k hk => ?_)
  · have := mem_range.1 hk
    rw [← mul_assoc, h _ (by omega), mul_right_comm, h _ (by omega)]; ring
  · rw [List.getElem?_eq_getElem (mem_range.1 hk), Option.elim_some, Option.elim_some]
    split
    · rw [mul_left_comm, h _ (by have := mem_range.1 hk; omega), mul_left_comm]
    · rfl
theorem partFn_zero {c : ℕ → R} {s : ℕ} (h : L.slot.elim 0 (·.val) ≠ s) (h' : ∀ a ∈ linear P L i, a.2.2 ≠ s) : partFn P L i c s = 0 := by
  rw [partFn, if_neg h, zero_add]
  refine sum_eq_zero fun k hk => ?_
  rw [List.getElem?_eq_getElem (mem_range.1 hk), Option.elim_some, if_neg (h' _ (List.getElem_mem _))]
/-- The degree of a row. -/
def degreeAt (P : Plan) (L : Line) (i : ℕ) : ℕ := (if pairs P L i = [] then 1 else 2) * P.terms.f.val
/-- The slot of lane number k of a row. -/
def slotOf (P : Plan) (L : Line) (i k : ℕ) : ℕ := (node P (reads P L i)[k]!.1).slot.val
theorem linear_at {u} (e : L.slot = some u) {a} (m : a ∈ linear P L i) : a.2.2 = u.val ∧ a.1.1 ∈ rowWires { L with parts := .new _ } ∨
    ∃ w ∈ L.parts.val, a.1.1 = w.val ∧ a.2.2 = (node P w.val).slot.val := by
  simp only [linear, e, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList, reduceCtorEq, if_false, List.range_one, List.mem_singleton] at m
  rcases m with (⟨w, ew, _, rfl, rfl⟩ | ⟨w, ew, rfl⟩) | ⟨w, ew, rfl⟩
  · exact .inl ⟨rfl, by simp [rowWires, Batch.reads, formWires, Option.mem_def.1 ew]⟩
  · exact .inr ⟨w, ew, rfl, rfl⟩
  · exact .inl ⟨rfl, by simp [rowWires, nats, Option.mem_def.1 ew]⟩
theorem pairs_at {a} (m : a ∈ (pairs P L i).flatMap both2) : a.1 ∈ rowWires { L with parts := .new _ } := by
  simp only [pairs_eq, List.mem_flatMap, List.mem_append, List.mem_map, Option.mem_toList, List.mem_filterMap] at m
  obtain ⟨p, ⟨w, ew, rfl⟩ | ⟨d, ed, b, -, e⟩, m⟩ := m
  · have := Check.Proof.formWires_mem ew
    rcases List.mem_pair.1 m with rfl | rfl <;> simp [rowWires, Batch.reads, this]
  · simp only [dotPair, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, rfl⟩ := e
    rcases List.mem_pair.1 m with rfl | rfl <;> simp [rowWires, nats, Option.mem_def.1 ed]
theorem partFn_on (sl : Honest.Slotted P) (m : L ∈ P.lines.val) {u} (e : L.slot = some u) {g : ℕ → ℕ → R} {γ : ℕ → R}
    (h : ∀ k < (reads P L i).length, On C P (slotOf P L i k) P.terms.f.val (g k) (γ k)) (s : ℕ) :
    On C P s (degreeAt P L i) (fun j => partFn P L i (g · j) s) (partFn P L i γ s) := by
  have own := sl.lines L m
  rw [e] at own
  have len := both_length (pairs P L i)
  have first (k) (hk : k < 2 * (pairs P L i).length) : On C P u.val P.terms.f.val (g k) (γ k) := by
    have := h k (by rw [reads_length]; omega)
    rwa [slotOf, show (reads P L i)[k]! = ((pairs P L i).flatMap both2)[k] by
      rw [getElem!_pos (reads P L i) k (by rw [reads_length]; omega)]; exact List.getElem_append_left (len ▸ hk),
      (own _ (pairs_at (List.getElem_mem _))).1] at this
  refine .add ?_ (.sum _ fun k hk => ?_)
  · split
    swap; · exact .zero ..
    next c =>
    refine .sum _ fun k hk => ?_
    have := mem_range.1 hk
    rw [degreeAt, if_neg (List.ne_nil_of_length_pos (by omega)), two_mul, ← c, e]
    exact (first _ (by omega)).mul (first _ (by omega))
  · have hk := mem_range.1 hk
    simp only [List.getElem?_eq_getElem hk, Option.elim_some]
    split
    swap; · exact .zero ..
    next c =>
    have := h (2 * (pairs P L i).length + k) (by rw [reads_length]; omega)
    rw [slotOf, show (reads P L i)[2 * (pairs P L i).length + k]! = (linear P L i)[k].1 by
      simp [-List.length_flatMap, reads, hk, show ((pairs P L i).flatMap fun p => [p.1, p.2]).length = _ from len]] at this
    refine .mul_left (.mono (d := P.terms.f.val) ?_ (by rw [degreeAt]; split <;> omega)) _
    rcases linear_at e (List.getElem_mem hk) with ⟨a, b⟩ | ⟨w, -, a, b⟩
    · rwa [(own _ b).1, ← a, c] at this
    · rwa [a, ← b, c] at this

/-- The values that are numbers, times the shift. -/
def numbers (E : Tame C P) {r : Ring} (hr : C.narrow r) : Subring R where
  carrier := {y | ∃ a : ℕ, C.shift r * y = C.shift r * a}
  mul_mem' := fun {x y} ⟨a, ea⟩ ⟨b, eb⟩ => ⟨a * b, by rw [← mul_assoc, ea, mul_right_comm, eb]; push_cast; ring⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨a, ea⟩ ⟨b, eb⟩ => ⟨a + b, by rw [mul_add, ea, eb]; push_cast; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨a, ea⟩ => ⟨(E.top r - 1) * a, by
    have := (E.span r hr 0 (zero_mem _)).1 0
    rw [mul_neg, ea, Nat.cast_mul, Nat.cast_sub (by omega), sub_mul, mul_sub, ← mul_assoc, E.kill r hr]; simp⟩
variable (h : Setting C I v len log A)
include h
/-- Claims that fit on a lane lie on a curve, times the shift of the ring. -/
theorem lane_under {w y} (hw : w < v.P.nodes.val.length) (cls : classOf (node v.P w).ring = C.cls) (hy : ByRank v.P y) (fit : FitsAt C v (.lane w i) y)
    {j} (hj : j ∈ members (preparers v.P)) : C.shift (node v.P w).ring * fn v.P y j = C.shift (node v.P w).ring * curve C v y j := by
  obtain ⟨E⟩ := h.tame
  rw [E.shift _ (h.ring (h.facts.wires.2.2.2 _ (node_mem hw)) cls).symm]
  simp only [FitsAt] at fit
  split at fit
  · next b e =>
    have := fits_under h.alg h.staffed hy fit hj
    rw [h.alg.bits (cls.symm.trans (by rw [e]; rfl))] at this
    simp only [e]
    rw [show 22 - b.val = 22 - b.val - (22 - held v.P b.val) + (22 - held v.P b.val) by unfold held; split <;> omega, pow_add, mul_assoc, this, mul_assoc]
  · next ne =>
    split
    · exact (ne _ ‹_›).elim
    · exact congrArg _ (through_fit h.alg h.staffed fit hj).symm
theorem factor_shift (hk : k < (Slots.order v.t).length) (hi : i < (line v.P (Slots.order v.t)[k]!).count.val) :
    C.shift (line v.P (Slots.order v.t)[k]!).ring ∣ (lines C v)[k]?.elim 0 (factor C · i) := by
  obtain ⟨E⟩ := h.tame
  obtain ⟨⟨j, e⟩, -⟩ := h.test.drawn
  rw [lines_at hk, Option.elim_some]
  by_cases c : k < v.t.small.val.length
  · have s := h.ht.small _ (Slots.small_mem c)
    cases d : (line v.P (Slots.order v.t)[k]!).dot with
    | none =>
      rw [Slots.ringAt, if_pos c, factor_small d, Check.Proof.getD_drop]
      refine (((Slots.weights_facts h.laws.toLaws h.ht e).2.2 k hk).2 _ ?_).mul_right _
      rw [Slots.takes_small c, d]
      exact div_lt_upto hi h.laws.pack.2.1
    | some d' =>
      rw [E.shift _ (.inl s.2.1)]
      rcases ((h.ht.lines _ (Slots.order_mem hk)).2.1 d' d).1.1 with r | r <;> rw [r] <;> exact one_dvd _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    rw [(h.ht.whole _ (Slots.whole_mem (by rw [Slots.order_length] at hk; omega))).2.1, h.laws.unshifted.2]
    exact one_dvd _
/-- A line with no owner has a place. -/
theorem place_there (hk : k < v.P.lines.val.length) (free : (v.P.firm.elim [] (·.owners.val)).find? (·.1.val = k) = none) : ∃ p, placeOf v.P k = some p := by
  obtain ⟨-, -, l, el, rule⟩ := h.ordered.built
  obtain ⟨o, eo, claims, -⟩ := h.batch.owners
  have no : k ∉ (owned v.P).map (·.1) := fun m => by
    obtain ⟨F, eF⟩ := Option.isSome_iff_exists.1 h.firm.kind.1
    simp only [owned, eF, Option.elim_some, List.map_map, List.mem_map, Function.comp, List.find?_eq_none] at m free
    obtain ⟨a, m, e⟩ := m
    exact free a m (by simpa using e)
  rw [eo, List.map_append, List.mem_append, not_or, claims] at no
  have len : v.P.lines.val.length = l.length + 2 * (dealers v.P).length := by
    rw [el, List.length_append, flat_len _ _ (size := fun _ => 2) fun _ => rfl]; simp [mul_comm]
  have lt : k < l.length := by
    by_contra c
    have d : (k - l.length) / 2 < (dealers v.P).length := by omega
    refine no.2 (List.mem_map.2 ⟨(k, (dealers v.P)[(k - l.length) / 2].owner.val), List.mem_flatMap.2
      ⟨(_, _), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem d), ?_⟩, rfl⟩)
    simp only [List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false]
    omega
  have m : line v.P k ∈ l := by rw [← line_eq hk]; simp only [el, List.getElem_append_left lt, List.getElem_mem]
  obtain ⟨s, ms, -, -, -, -, -, -, -, row⟩ := (rule _ m).resolve_left fun c => no.1 (List.mem_filter.2 ⟨List.mem_range.2 hk, decide_eq_true c⟩)
  obtain ⟨p, hp, rfl⟩ := step_of_mem ms
  have st := (h.framed.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine Option.isSome_iff_exists.1 (List.getLast?_isSome.2 (List.ne_nil_of_mem (a := p) (List.mem_filter.2 ⟨List.mem_range.2 hp, ?_⟩)))
  rcases row with ⟨a, b, -⟩ | ⟨a, b, c⟩ <;> simp only [a] at st
  · obtain ⟨⟨x, y, z, e1, e2, e3, -⟩, -⟩ := st
    simp [b, e2, masked, e1, e3]
  · obtain ⟨⟨e1, -, e3⟩, -⟩ := st
    simp [b, c, masked, e1, Option.isSome_iff_ne_none.1 e3]
/-- The reply that a row reads is that of its place. -/
theorem row_reply (hk : k < v.P.lines.val.length) {p} (hp : placeOf v.P k = some p) : let L := line v.P k
    let x := L.public.elim 0 fun u => C.lane L.ring (v.x.publics u.val) i
    let y := (L.wire.bind fun a => shownOf v.P a.val).elim 0 fun a => C.lane L.ring (v.x.publics a.2) i
    let r := C.lane (step v.P p).ring (Check.shownAt v.P v.x p) i
    x = 0 ∧ y = r ∨ x = r ∧ y = 0 := by
  obtain ⟨-, -, -, ⟨r, -, -, row⟩, -⟩ := h.ordered.built.2.1.same k hk p hp
  have lt := placeOf_lt hp
  have st := (h.framed.steps p lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases row with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp only [a] at st
  · obtain ⟨⟨x, y, z, e1, e2, e3, -⟩, -⟩ := st
    have m : (x.val, y.val, z.val) ∈ given v.P := List.mem_flatMap.2 ⟨_, step_mem lt, by simp [masked, e1, e2, e3]⟩
    cases e : shownOf v.P y.val with
    | none => exact ((by simpa [shownOf] using e : ∀ a w b, (a, w, b) ∈ given v.P → w ≠ y.val) _ _ _ m rfl).elim
    | some u =>
      have eu : u.2 = z.val := congrArg (·.2.2) (List.inj_on_of_nodup_map h.ordered.built.1 (shownOf_mem e) m rfl)
      simp [b, c, e2, e, Check.shownAt, e3, r, eu]
  · obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 st.1.2.2
    simp [b, c, Check.shownAt, r, eu]

end Refine.SeedEngineFirm.Dispute.Ends
