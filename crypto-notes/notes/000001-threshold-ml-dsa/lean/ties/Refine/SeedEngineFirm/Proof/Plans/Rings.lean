import Refine.SeedEngineFirm.Proof.Plans.Reads
import Refine.SeedEngineFirm.Proof.Vectors.Loads
import Refine.SeedEngine.Proof.Plan.Sizes
import Refine.SeedEngine.Proof.Draw.Order
/-! # Words of a ring, and the rings of bundles -/
noncomputable section
namespace Refine.SeedEngineFirm.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word vec most card word_val word_eq vec_eq vec_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx)
open Refine.SeedEngine.Batch.Check (upto)
open Proof.Vectors (Spaced)
variable {P : Plan} {r : ℕ}

theorem word_zero : word 0 = 0#usize := (word_eq (by simp)).symm
theorem word_one : word 1 = 1#usize := (word_eq (by simp)).symm
theorem class_eq (ring : Ring) : firm.class ring = ok (askFor ring 0 (0, 1)).«class» := by cases ring <;> rfl
theorem classNo_ask (ring : Ring) (c : ℕ) (s : ℕ × ℕ) : classNo (askFor ring c s).«class» = classOf ring := by cases ring <;> rfl
theorem classNo_inj {a b : firm.pads.Class} : classNo a = classNo b ↔ a = b := by cases a <;> cases b <;> simp [classNo]
theorem classEq_eq (a b : firm.pads.Class) : firm.pads.Class.Insts.CoreCmpPartialEqClass.eq a b = ok (decide (classNo a = classNo b)) := by
  cases a <;> cases b <;> simp [firm.pads.Class.Insts.CoreCmpPartialEqClass.eq, read_discriminant, firm.pads.Class.read_discriminant, classNo]
theorem deg_bounds {t : keys.Terms} (h : Valid t) : 2 ≤ degreeOf t ∧ degreeOf t ≤ 8 :=
  ⟨(degree_of h).1.bounds.1, (degree_of h).1.bounds.2.1⟩
theorem slots_le {t : keys.Terms} (h : Valid t) : 1 ≤ t.slots.val ∧ t.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := h; omega
theorem upto_le {c m : ℕ} (h : 1 ≤ m) : upto c m ≤ c := by
  unfold upto
  rcases c with _ | c
  · rw [Nat.div_eq_of_lt (by omega)]
  · exact Nat.div_le_of_le_mul (by nlinarith [Nat.sub_le (c + 1 + m) 1, Nat.sub_add_cancel (show 1 ≤ c + 1 + m by omega)])
theorem wordCount_le {m : ℕ} (h : 2 ≤ m) (ring : Ring) (c : ℕ) : wordCount m ring c ≤ 128 * c := by
  have := upto_le (c := c) (show 1 ≤ m by omega)
  have : c * 256 / m ≤ c * 256 / 2 := Nat.div_le_div_left h (by norm_num)
  cases ring <;> simp only [wordCount] <;> omega
theorem ask_eq (W : Words64) {t : keys.Terms} (h : Valid t) (ring : Ring) (c : Usize) (hc : c.val < 2 ^ 40) :
    firm.ask t ring c = ok (askFor ring (wordCount (degreeOf t) ring c.val) (0, 1)) := by
  have := umax W
  have := deg_bounds h
  unfold firm.ask
  refine eq_ok (spec_bind (small_spec t h) fun e he => ?_)
  have he : e.m.val = degreeOf t := he.2.1
  refine spec_bind (Pₘ := fun x : Usize => x.val = wordCount (degreeOf t) ring c.val) ?_ fun x hx => ?_
  · cases ring <;> simp only [wordCount, upto, ← he] <;> first
      | exact (spec_ok _).2 rfl
      | exact core.num.Usize.div_ceil_spec _ _ (by omega)
      | (step; simp [*]; done)
      | (step as ⟨a, ha⟩; step as ⟨b, hb⟩; rw [hb, ha])
  · rw [class_eq, bind_tc_ok, spec_ok, word_eq hx, ← word_zero, ← word_one]; rfl
theorem units_spec (n : Usize) : firm.pads.units n ⦃ x => x.val = units n.val ⦄ := core.num.Usize.div_ceil_spec _ _ (by decide)

/-- The set bits, from the lowest on. -/
theorem bits_cons {x n : ℕ} (h : x ≠ 0) (hx : x < 2 ^ n) : (List.range n).findIdx x.testBit < n ∧ (List.range n).filter x.testBit =
    (List.range n).findIdx x.testBit :: (List.range n).filter (x &&& (x - 1)).testBit := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
  have jn : j < n := by
    by_contra c
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hj
    cases hj
  have hz : (List.range n).findIdx x.testBit < (List.range n).length := List.findIdx_lt_length_of_exists ⟨j, List.mem_range.2 jn, hj⟩
  have t : x.testBit ((List.range n).findIdx x.testBit) = true := by simpa using List.findIdx_getElem (w := hz)
  have low : ∀ i < (List.range n).findIdx x.testBit, x.testBit i = false := fun i hi => by simpa using List.not_of_lt_findIdx hi
  rw [List.length_range] at hz
  generalize (List.range n).findIdx x.testBit = z at *
  refine ⟨hz, List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _)
    (.cons (fun i hi => ?_) (List.pairwise_lt_range.filter _)) fun i => ?_⟩
  · have := (List.mem_filter.1 hi).2
    rw [Draw.clear_low t low, Bool.and_eq_true, decide_eq_true_eq] at this
    by_contra c
    rw [low i (by omega)] at this
    cases this.1
  · by_cases c : i = z <;> simp [Draw.clear_low t low, c, hz, t]
theorem widths_spec (w : U64) (out : alloc.vec.Vec Ring) (h : out.val.length ≤ 3) :
    firm.Plan.bundle_rings_loop1 w out ⦃ x => x.val = out.val ++ ((List.range 64).filter w.val.testBit).map zRing ⦄ := by
  have := @usize_big
  unfold firm.Plan.bundle_rings_loop1
  refine loop.spec_decr_nat (fun x => x.1.val) (fun x => x.2.val ++ ((List.range 64).filter x.1.val.testBit).map zRing =
    out.val ++ ((List.range 64).filter w.val.testBit).map zRing) _ _ _ ?_ rfl
  rintro ⟨u, v⟩ hv
  dsimp only at hv
  simp only [firm.Plan.bundle_rings_loop1.body]
  refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ?_
  · have c : u.val ≠ 0 := by simpa [UScalar.eq_equiv] using c
    obtain ⟨a, b⟩ := bits_cons c (show u.val < 2 ^ 64 from u.hBounds)
    have l := congrArg List.length hv
    have : ((List.range 64).filter w.val.testBit).length ≤ 64 := (List.length_filter_le ..).trans (by simp)
    simp only [List.length_append, List.length_map] at l
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨o, ho⟩
    step as ⟨k, hk⟩
    step as ⟨y, hy⟩
    have e : y.val = u.val &&& (u.val - 1) := by rw [hy, UScalar.val_and, hk]
    have ej : Ring.Z j = zRing ((List.range 64).findIdx u.val.testBit) := (zRing_val (by omega)).2 (by rw [hj, U32.cast_Usize_val_eq, hi])
    exact ⟨by rw [← hv, b, ho, e, ej]; simp, by have := Nat.and_le_right (n := u.val) (m := u.val - 1); omega⟩
  · have c : u.val = 0 := by simpa [UScalar.eq_equiv] using c
    rw [c, List.filter_eq_nil_iff.2 fun _ _ => by simp] at hv
    simpa using hv
/-- The rings that bundles may have. -/
def laneRings : List Ring := [Ring.Bit, .Residue, .Short] ++ (List.range 64).map zRing
theorem bit_or {a b c : U64} {n : ℕ} (hn : n < 64) (hb : b.val = 1 <<< n % U64.size) (hc : c.val = (a ||| b).val) (k : ℕ) :
    c.val.testBit k ↔ a.val.testBit k ∨ n = k := by
  rw [hc, UScalar.val_or, hb, Nat.one_shiftLeft, U64.size, U64.numBits, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by exact hn))]
  simp [Nat.testBit_two_pow]
theorem bundle_rings_spec (l : Slice Usize) (h : ∀ p ∈ nats l.val, p < P.steps.val.length ∧ RingOk (step P p).ring) :
    firm.Plan.bundle_rings P l ⦃ x => ∃ q : Ring → Bool, x.val = laneRings.filter q ∧
      ∀ p ∈ nats l.val, (step P p).packed.isSome → q (step P p).ring ⦄ := by
  unfold firm.Plan.bundle_rings firm.Plan.bundle_rings_loop0
  refine spec_bind (each_loop l.val _ (fun k (x : Bool × U64) => (x.1 = false → x.2.val = 0) ∧ ∀ p ∈ nats k, (step P p).packed.isSome →
      x.1 = true ∧ ∀ n, (step P p).ring = .Z n → x.2.val.testBit n.val)
    (fun x : Bool × U64 => (x.1 = false → x.2.val = 0) ∧ ∀ p ∈ nats l.val, (step P p).packed.isSome →
      x.1 = true ∧ ∀ n, (step P p).ring = .Z n → x.2.val.testBit n.val) _ _ (by simp) (by simp [nats])
    ?_ fun it it' s e hs => ?_) ?_
  · rintro i it it' ⟨a, w⟩ k p hi hp - sub e ⟨h1, h2⟩
    obtain ⟨lt, ok⟩ := h _ (List.mem_map_of_mem (last_mem sub))
    simp only [firm.Plan.bundle_rings_loop0.body, e, bind_tc_ok, unc, sidx _ _ hi, hp, idx _ _ lt, ← step.eq_1, core.option.Option.is_some]
    have fin (w' : U64) (e0 : (step P p.val).packed.isSome = false → w' = w) (e1 : ∀ n, w.val.testBit n → w'.val.testBit n)
        (e2 : (step P p.val).packed.isSome → ∀ n, (step P p.val).ring = .Z n → w'.val.testBit n.val) :
        ((a || (step P p.val).packed.isSome) = false → w'.val = 0) ∧ ∀ q ∈ nats (k ++ [p]), (step P q).packed.isSome →
          (a || (step P p.val).packed.isSome) = true ∧ ∀ n, (step P q).ring = .Z n → w'.val.testBit n.val := by
      refine ⟨fun c => by rw [Bool.or_eq_false_iff] at c; rw [e0 c.2]; exact h1 c.1, fun q hq c => ?_⟩
      rcases List.mem_append.1 (nats_append .. ▸ hq) with d | d
      · exact ⟨Bool.or_eq_true_iff.2 (.inl (h2 q d c).1), fun n e => e1 _ ((h2 q d c).2 n e)⟩
      · obtain rfl : q = p.val := by simpa [nats] using d
        exact ⟨Bool.or_eq_true_iff.2 (.inr c), e2 c⟩
    cases c : (step P p.val).ring <;> rw [c] at fin ok <;> try exact (spec_ok _).2 ⟨_, rfl, fin w (fun _ => rfl) (fun _ => id) fun _ => nofun⟩
    rename_i n
    have := (RingOk.bits (.inl ok)).2
    refine ite_spec (fun d => ?_) fun d => (spec_ok _).2 ⟨_, rfl, fin w (fun _ => rfl) (fun _ => id) fun e => absurd e d⟩
    step as ⟨b, hb⟩
    step as ⟨y, hy⟩
    have g := bit_or (by omega) hb hy
    exact ⟨_, rfl, fin y (fun e => by simp [e] at d) (fun j e => (g j).2 (.inl e)) fun _ j e => (g _).2 (.inr (by cases e; rfl))⟩
  · simp only [firm.Plan.bundle_rings_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  rintro ⟨a, w⟩ ⟨h1, h2⟩
  simp only [unc]
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec Ring => x.val = if a then [.Bit, .Residue, .Short] else []) ?_ fun o ho => ?_
  · cases a <;> simp [lift, alloc.slice.Slice.into_vec]
  refine spec_mono (widths_spec w o (by rw [ho]; split <;> simp)) fun x hx => ⟨fun ring => match ring with
    | .Z n => w.val.testBit n.val | _ => a, ?_, fun p hp c => ?_⟩
  · rw [hx, ho, laneRings, List.filter_append, List.filter_map]
    congr 1
    · cases a <;> rfl
    · exact congrArg _ (List.filter_congr fun n hn => by
        simp only [Function.comp, Build.zRing_eq, word_val (show n < 2 ^ 32 by have := List.mem_range.1 hn; omega)])
  · dsimp only
    split
    · exact (h2 p hp c).2 _ ‹_›
    · exact (h2 p hp c).1

end Refine.SeedEngineFirm.Plans
