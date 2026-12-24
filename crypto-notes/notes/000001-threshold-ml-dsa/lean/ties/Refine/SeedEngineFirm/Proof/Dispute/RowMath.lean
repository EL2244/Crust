import Refine.SeedEngineFirm.Proof.Dispute.RowPoints
import Refine.SeedEngine.Proof.Dots
/-! # Rows as sums -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {P : Plan} {s : store.Store} {x : Mem} {L : Line}
theorem sum_pairs' (g : ℕ × ℕ → R) : ∀ (l : List ((ℕ × ℕ) × ℕ × ℕ)) (t : List R), ∑ k ∈ range l.length,
    ((l.flatMap both2).map g ++ t).getD (2 * k) 0 * ((l.flatMap both2).map g ++ t).getD (2 * k + 1) 0 = (l.map fun p => g p.1 * g p.2).sum
  | [], _ => by simp
  | p :: l, t => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_pairs' g l t, add_comm]
    rfl
theorem partOf_reads (g : ℕ × ℕ → R) (i s : ℕ) : partOf P L i ((reads P L i).map g) s =
    (if L.slot.elim 0 (·.val) = s then ((pairs P L i).map fun p => g p.1 * g p.2).sum else 0) +
      ((linear P L i).map fun a => if a.2.2 = s then (if a.2.1 then -1 else 1) * g a.1 else 0).sum := by
  unfold partOf
  rw [reads, List.map_append]
  dsimp only
  rw [sum_pairs']
  congr 2
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have : 2 * (pairs P L i).length = (((pairs P L i).flatMap both2).map g).length := by rw [List.length_map, both_length]
  simp only [List.getElem_mapIdx, List.getElem_map]
  rw [List.getD_append_right _ _ _ _ (this ▸ Nat.le_add_right ..), ← this, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using h2)]
  simp
/-- The part of row i in slot s, less the reply. -/
def rowAt (C : Dead R T) (P : Plan) (x : Mem) (L : Line) (i s : ℕ) : R :=
  partOf P L i ((reads P L i).map fun b => C.lane L.ring (x.points b.1) b.2) s -
    if L.slot.elim 0 (·.val) = s then L.public.elim 0 fun u => C.lane L.ring (x.publics u.val) i else 0
theorem sum_filterMap {α : Type} (f : ℕ → Option α) (g : α → R) (n : ℕ) :
    (((List.range n).filterMap f).map g).sum = ∑ b ∈ range n, (f b).elim 0 g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih, sum_range_succ]
    cases e : f n <;> simp [e]
theorem dot_pairs (g : ℕ → List R) (d : Dot) {i} (hi : i < d.rows.val * d.cols.val * d.outer.val)
    (hl : (g d.left.wire.val).length = (node P d.left.wire.val).count.val) (hr : (g d.right.wire.val).length = (node P d.right.wire.val).count.val) :
    (((List.range d.inner.val).filterMap (dotPair P d i)).map fun p => (g p.1.1).getD p.1.2 0 * (g p.2.1).getD p.2.2 0).sum =
      (dotLanes d (g d.left.wire.val) (g d.right.wire.val)).getD i 0 := by
  rw [sum_filterMap, dotLanes, getD_range_map, if_pos hi, dotLane]
  refine sum_congr rfl fun b _ => ?_
  simp only [dotPair, sideLane, hl, hr]
  cases Batch.entryOf d.left _ _ b <;> cases Batch.entryOf d.right _ _ b <;> simp
theorem rowAt_small (A : Laws C P I) (hs : Stands P s x) (h : RowThere P x L) (r : C.narrow L.ring) {i} (hi : i < L.count.val) (t : ℕ) :
    rowAt C P x L i t = (L.parts.val.map fun a => if (node P a.val).slot.val = t then (C.lanes (x.points a.val)).getD i 0 else 0).sum +
      if L.slot.elim 0 (·.val) = t then ownBy C.lanes x L i else 0 := by
  have nw := (A.narrow _ r).1
  have pairs : ((pairs P L i).map fun p => (C.lanes (x.points p.1.1)).getD p.1.2 0 * (C.lanes (x.points p.2.1)).getD p.2.2 0).sum =
      (L.form.products.val.map fun p => (C.lanes (x.points p.1.val)).getD i 0 * (C.lanes (x.points p.2.val)).getD i 0).sum +
      L.dot.elim 0 fun d => (dotLanes d (C.lanes (x.points d.left.wire.val)) (C.lanes (x.points d.right.wire.val))).getD i 0 := by
    rw [pairs_eq, List.map_append, List.sum_append, List.map_map]
    refine congrArg₂ _ rfl ?_
    cases e : L.dot with
    | none => rfl
    | some d =>
      obtain ⟨⟨-, -, -, -, l⟩, l', c, -⟩ := h.ok.2.1 d e
      have len {a : program.View} (k : SideOk P L.ring d a) (t : (x.points a.wire.val).There) :=
        lanes_length A.known h.plan.degree (k.2.1 ▸ r) (hs.point k.1) t
      simpa using dot_pairs (fun w => C.lanes (x.points w)) d (c ▸ hi) (len l (h.dot d e).1) (len l' (h.dot d e).2)
  rw [rowAt, partOf_reads]
  simp only [Dead.lane, if_neg nw, pairs, linear, if_neg h.slot, List.map_append, List.sum_append, List.map_map, Function.comp_def, ownBy]
  cases L.form.linear <;> cases L.wire <;> cases L.public <;> by_cases c : L.slot.elim 0 (·.val) = t <;> simp [c] <;> ring

theorem sum_mul_range (a n : ℕ) (f : ℕ → R) : ∑ i ∈ range (a * n), f i = ∑ p ∈ range a, ∑ q ∈ range n, f (p * n + q) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
theorem over_eq (K : Checks R) {d} (e : L.dot = some d) (ok : DotOk d) (w : List R) (p : ℕ → R) :
    overLanes C.basis d C.pack w p = ∑ i ∈ range (d.rows.val * d.cols.val * d.outer.val), factor C (K, L, w) i * p i := by
  obtain ⟨⟨o1, -⟩, -, ⟨c1, -⟩, -⟩ := ok.sizes
  have dv {a n q : ℕ} (h : q < n) : (a * n + q) / n = a := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero]
  have md {a n q : ℕ} (h : q < n) : (a * n + q) % n = q := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  rw [sum_mul_range, sum_mul_range, overLanes]
  simp only [factor, e, Option.elim_some, asRead, laneOf, mul_sum]
  by_cases c : Swaps d C.pack
  · simp only [if_pos c, swapped]
    rw [sum_comm (s := range d.rows.val)]
    refine sum_congr rfl fun a ha => (sum_comm ..).trans (sum_congr rfl fun q _ => sum_congr rfl fun o ho => ?_)
    rw [dv (mem_range.1 ho), md (mem_range.1 ho), dv (mem_range.1 ha), md (mem_range.1 ha), mul_assoc]
  · simp only [if_neg c]
    refine sum_congr rfl fun a _ => (sum_comm ..).trans (sum_congr rfl fun q hq => sum_congr rfl fun o ho => ?_)
    rw [dv (mem_range.1 ho), md (mem_range.1 ho), dv (mem_range.1 hq), md (mem_range.1 hq), mul_assoc]
theorem row_own (d : L.dot = none) (st : L.form.star = none) (i : ℕ) : row (C.on L) x L i = ownBy C.lanes x L i := by
  simp only [row, plain, entry, Field.on, if_true, ownBy, d, st, Option.elim_none]; ring
theorem dot_own {d} (e : L.dot = some d) (p : L.form.products.val = []) (i : ℕ) : plain (C.on L) x L i +
    (dotLanes d (C.lanes (x.points d.left.wire.val)) (C.lanes (x.points d.right.wire.val))).getD i 0 = ownBy C.lanes x L i := by
  simp only [plain, entry, Field.on, if_true, ownBy, e, p, Option.elim_some, List.map_nil, List.sum_nil]; ring
theorem RowThere.narrow (h : RowThere P x L) (r : C.narrow L.ring) : Slots.Narrow C.toField P x L := by
  obtain ⟨s1, -, -, -, s5, s6, -⟩ := line_sizes h.plan h.ok
  exact ⟨r, ⟨h.ok.1, h.count, s1⟩, ⟨h.formOk, fun k => absurd h.star k, by simpa [Batch.reads, starWires, h.star] using h.form⟩,
    fun a m => ⟨s5 a m, h.wire a m⟩, fun a m => ⟨s6 a m, h.shown a m, h.values a m⟩, fun _ _ a m => by simp [h.star] at m⟩

end Refine.SeedEngineFirm.Dispute
