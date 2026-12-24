import Refine.SeedEngineFirm.Proof.Vectors.Loads
import Refine.SeedEngine.Proof.Plan.Vecs
import Refine.SeedEngine.Proof.Keys
/-! # Small calls on vectors -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)

/-- Places with their slots and first lanes, as numbers. -/
def triples (l : List (Usize × Usize × Usize)) : List (ℕ × ℕ × ℕ) := l.map fun a => (a.1.val, a.2.1.val, a.2.2.val)
@[simp] theorem triples_length (l) : (triples l).length = l.length := List.length_map _
theorem triples_get (l) {i : ℕ} (h : i < l.length) :
    (triples l)[i]'(by simpa using h) = (l[i].1.val, l[i].2.1.val, l[i].2.2.val) := List.getElem_map _
theorem class_eq (a b : firm.pads.Class) : firm.pads.Class.Insts.CoreCmpPartialEqClass.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [firm.pads.Class.Insts.CoreCmpPartialEqClass.eq, read_discriminant, firm.pads.Class.read_discriminant]
/-- The class of a vector is that of its ring. -/
theorem class_at {c : firm.pads.Class} {ring : Batch.Ring} (h : classNo c = classOf ring) : c = classAt ring := by
  rw [classAt, ← h]; cases c <;> rfl

theorem in_slot_spec (steps : Slice (Usize × Usize × Usize)) (s : Usize) :
    bundle.firm.in_slot steps s ⦃ r => (r = true ↔ ∃ e ∈ triples steps.val, e.2.1 = s.val) ⦄ := by
  unfold bundle.firm.in_slot bundle.firm.in_slot_loop
  refine index_loop _ (fun k (o : Bool) => o = true ↔ ∃ e ∈ triples (steps.val.take k), e.2.1 = s.val) _ _ _ _ (by simp) (by simp [triples]) ?_ ?_
  · intro i it it' o hi e g
    have hi : i.val < steps.val.length := by simpa using hi
    simp only [bundle.firm.in_slot_loop.body, e, bind_tc_ok]
    step as ⟨a, b, c, h⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, ← h, Bool.or_eq_true, g, decide_eq_true_eq, UScalar.eq_equiv]
    simp only [triples, List.map_append, List.mem_append, or_and_right, exists_or, List.map_singleton, List.mem_singleton, exists_eq_left]
  · intro it it' o e g
    simp only [bundle.firm.in_slot_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

theorem bits_eq {a : program.firm.Load} {n : Usize} (h : a.ring = .Z n) : bundle.firm.bits a = ok n := by
  rw [bundle.firm.bits, h]

/-- nought gives zeros of bits or residues. -/
theorem nought_spec (W : Words64) {t : keys.Terms} (h : Valid t) (a : program.firm.Load) {ring} (hr : LaneRing ring)
    (hc : a.ask.class = classAt ring) (hn : a.ask.count.val < 2 ^ 40) :
    bundle.firm.nought t a ⦃ d => IsPoints (degreeOf t) ring a.ask.count.val d (.zero ring a.ask.count.val) ⦄ := by
  have M := umax W
  have h8 := (degree_of h).1.bounds.2.1
  unfold bundle.firm.nought
  rw [class_eq, hc]
  rcases hr with rfl | rfl | rfl
  · rw [decide_eq_true (show classAt .Bit = .Bits from rfl), bind_tc_ok, if_pos rfl]
    step as ⟨e, he⟩
    step as ⟨w, hw⟩
    have hw : w.val = (a.ask.count.val + 63) / 64 := hw
    have : degreeOf t * w.val ≤ 8 * w.val := Nat.mul_le_mul_right _ h8
    refine spec_bind (Usize.mul_spec (x := e.m) (y := w) (by rw [he.2.1]; omega)) fun i hi => ?_
    refine spec_bind (fromElem_spec _ _ rfl i) fun v hv => (spec_ok _).2 ⟨⟨rfl, ?_⟩, nofun⟩
    rw [hv, hi, he.2.1, hw]
    exact Planes.zero ..
  all_goals
    rw [decide_eq_false (by simp [classAt, classOf]), bind_tc_ok, if_neg Bool.false_ne_true]
    refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ⟨⟨rfl, by simp [hv], fun x hx => ?_,
      by rw [hv, List.map_replicate]; rfl⟩, nofun⟩
    rw [hv] at hx
    rw [List.eq_of_mem_replicate hx]
    decide

end Refine.SeedEngineFirm.Proof.Vectors
