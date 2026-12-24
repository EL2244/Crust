import Refine.SeedEngineFirm.Proof.Slots.Lam.Big
import Refine.SeedEngine.Proof.Ring.Line
import Refine.SeedEngine.Proof.Ring.Sums
/-! # The weighted rows of a line in the ring over 2^n -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
open Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)
variable {n : ℕ} {P : Plan} {s : store.Store} {x : Mem}

/-- The plan with this line alone, and a check of it. -/
def lone (P : Plan) (L : Line) : Plan := { P with lines := ⟨(Array.make 1#usize [L]).to_slice⟩ }
def solo : Folds := { (default : Folds) with small := ⟨(Array.make 1#usize [0#usize]).to_slice⟩, alone := true, last := none }
theorem line_only (L : Line) : line (lone P L) 0 = L := by simp [line, lone]
theorem entry_on (m : ℕ) (L : Line) (v : Vec) (i : ℕ) : entry ((fieldL m n).on L) L v i = (lifted m n v).getD i 0 :=
  congrArg (List.getD · i 0) (if_pos rfl)

variable (h1 : 1 ≤ n) (hP : Base P) (hs : Stands P s x) {L : Line} (hL : Narrow (fieldL (deg P) n) P x L)
include hP hL
theorem only_fit : LineFit n (lone P L) solo 0 := by
  obtain ⟨k, ring, k1, kn⟩ := hL.ring
  exact ⟨by simp [lone], ⟨k, ring, k1, kn⟩, hL.count.1, .inl rfl, hL.form.1.2.2, fun a ha => (hL.wire a ha).1, fun u hu => (hL.shown (by simp [ring]) u hu).1,
    fun a ha => star_shape hP ring hL.form.1 ha⟩
include hs
theorem only_there : Wide.RowsThere (lone P L) solo s := by
  obtain ⟨k, ring, k1, kn⟩ := hL.ring
  refine ⟨fun i hi => ?_, by simp [solo]⟩
  obtain rfl : i = 0 := by simpa [solo, nats] using hi
  have hs' : Stands (lone P L) s x := ⟨hs.points, hs.values, hs.publics, hs.handed, hs.stars, hs.held⟩
  have t := hL.form.2.2
  refine ⟨fun w hw => has_points hs (ring ▸ hL.form.1.2.2 w hw) (t w (List.mem_append_left _ hw)),
    fun a ha => has_points hs (ring ▸ (hL.wire a ha).1) (hL.wire a ha).2, fun u hu => has_values hs (ring ▸ (hL.shown (by simp [ring]) u hu).1) (hL.shown (by simp [ring]) u hu).2,
    fun a ha => ?_, kept hs' (only_fit hP hL) t hL.fresh⟩
  have es : L.form.star = some a := ha
  obtain ⟨G, p, -, -, ca, cb⟩ := star_shape hP ring hL.form.1 es
  exact ⟨has_points hs (ring ▸ ca) (t _ (by simp [reads, starWires, es])), has_points hs (ring ▸ cb) (t _ (by simp [reads, starWires, es]))⟩
include h1
theorem row_eq (all : Bool) {i : ℕ} (hi : i < L.count.val) : Wide.plain (Wide.seen n P s) L i +
    (if all then Polys.Ring.productsAt (Wide.seen n P s).points L i + starRow (Wide.seen n P s).points L i else 0) =
      if all then row ((fieldL (deg P) n).on L) x L i else plain ((fieldL (deg P) n).on L) x L i := by
  obtain ⟨k, ring, k1, kn⟩ := hL.ring
  have at' {w c} (h : IsWire P w L.ring c) : (Wide.seen n P s).points w = lifted (deg P) n (x.points w) := seen_points h1 hs h.1 (h.2.1.trans ring)
  have e1 : Wide.plain (Wide.seen n P s) L i = plain ((fieldL (deg P) n).on L) x L i := by
    simp only [Wide.plain, plain, entry_on]
    congr 1; congr 1
    · cases e : L.form.linear with
      | none => rfl
      | some a => simp only [Option.elim]; rw [at' (hL.form.1.2.2 _ (by simp [formWires, e]))]
    · cases e : L.wire with
      | none => rfl
      | some a => simp only [Option.elim]; rw [at' (hL.wire a e).1]
    · cases e : L.public with
      | none => rfl
      | some a => simp only [Option.elim]; rw [seen_publics h1 hs (ring ▸ (hL.shown (by simp [ring]) a e).1) k1 (hL.shown (by simp [ring]) a e).2]
  rw [e1]
  cases all with
  | false => simp
  | true =>
    simp only [if_true, row, entry_on, Polys.Ring.productsAt, starRow, ← add_assoc]
    rw [add_comm (plain _ _ _ _)]
    congr 1; congr 2
    · exact List.map_congr_left fun p hp => by rw [at' (hL.form.1.2.2 _ (mem_wires hp).1), at' (hL.form.1.2.2 _ (mem_wires hp).2)]
    · cases e : L.form.star with
      | none => rfl
      | some a =>
        obtain ⟨G, p, -, -, ca, cb⟩ := star_shape hP ring hL.form.1 e
        simp only [Option.elim]
        rw [starOf_getD _ _ hi, at' ca, at' cb]; rfl
theorem rows_law (W : Words64) (h : n ≤ 32) (w : Slice lam.Lam) (all : Bool) (hw : upto L.count.val 256 ≤ w.val.length)
    (low : Lowered (fieldL (deg P) n) L (w.val.map (elL n))) : lam.Lam.Insts.Seed_engineCheckBig.rows P s L w all ⦃ r => elL n r =
      ∑ i ∈ range L.count.val, rowWeight ((fieldL (deg P) n).on L) (L, w.val.map (elL n)) i *
        if all then row ((fieldL (deg P) n).on L) x L i else plain ((fieldL (deg P) n).on L) x L i ⦄ := by
  have c := hL.count
  obtain ⟨k, ring, k1, kn⟩ := hL.ring
  have low : ∀ g, ∃ c, g < upto L.count.val 256 → rd (elL n) w.val g = c * 2 ^ (n - Wide.low L.ring) := fun g => by
    by_cases c : g < upto L.count.val 256
    · obtain ⟨y, e⟩ := low g c
      exact ⟨y, fun _ => by rw [← rd_getD, e, ring, mul_comm]; rfl⟩
    · exact ⟨0, fun c' => absurd c' c⟩
  choose ω hω using low
  unfold cap at c
  unfold lam.Lam.Insts.Seed_engineCheckBig.rows check.ring.firm.rows_of
  refine spec_bind (ceil_ok _ _ (by simp)) fun i ei => ?_
  have ei : i.val = upto L.count.val 256 := ei
  refine spec_bind (slice_to w i (by omega)) fun t et => spec_bind (narrow_spec h t) fun v hv => spec_bind (small_ok hP.terms) fun e he => ?_
  simp only [bind_assoc]
  have L32 := laws32 h
  refine spec_bind (new_spec (x := genL n) L32 (zetaL (deg P) n) e.m) fun sums hsum => ?_
  rw [he.2.1] at hsum
  refine spec_bind (Polys.Ring.rows_spec (P := lone P L) (f := solo) (i := 0) W h1 (by omega) (only_fit hP hL) (only_there hP hs hL) (by simp [solo, nats])
    L32 (by rw [line_only]; omega) (by rw [line_only]; omega) e he v.deref ((List.range (upto L.count.val 256)).map ω)
    (by simp [Wide.takes, line_only, hv.1, et]; omega) (fun g hg => ?_) all sums hsum.1) fun sums1 hs1 => ?_
  · have hg : g < upto L.count.val 256 := hg
    rw [deref_val, show rd (inL n _) v.val g = _ from hv.2 g, et, rd_take, if_pos (by omega), hω g hg, getD_range_map, if_pos hg]; rfl
  refine spec_bind (room_new L32) fun room hr => spec_bind (powers_spec W h1 h he) fun z hz => ?_
  refine spec_bind (total_spec' W L32 (root_L n) sums1 hs1.1 room hr z.deref (by rw [deref_val]; exact hz)) ?_
  rintro ⟨a, _, _⟩ ⟨-, ha⟩
  simp only [uncurry_apply_pair, bind_tc_ok]
  refine spec_mono (of_spec h a) fun r er => er.trans (ha.trans (hs1.2.trans ?_))
  rw [show summed (w32 n) (genL n) (zetaL (deg (lone P L)) n) (deg (lone P L)) sums = 0 from hsum.2, zero_add, line_only]
  unfold Polys.Ring.rowSum
  refine sum_congr rfl fun j hj => ?_
  have hj : j < L.count.val := mem_range.1 hj
  have := le_mul_upto L.count.val (b := 256) (by norm_num)
  rw [← row_eq h1 hP hs hL all hj, weight_on, hω _ (by omega), Wide.rowWeight, getD_range_map, if_pos (by omega)]
  rfl

end Refine.SeedEngineFirm.Slots
