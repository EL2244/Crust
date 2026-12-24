import Refine.SeedEngine.Proof.Dots.Base
import Refine.SeedEngine.Proof.Roots.Base
import Refine.SeedEngine.Proof.Wire.Copy
/-! # Runs of places, and the words of a row on them -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold

theorem least_spec (a b : Usize) : check.dots.least a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold check.dots.least
  split <;> rename_i c <;> refine (spec_ok _).2 ?_ <;> scalar_tac

/-- Field k of a run. -/
def field (r : Array Usize 4#usize) (k : ℕ) : ℕ := (r.val[k]!).val
/-- The runs cover the places from first on up to first + done, each inside a term. -/
def Cuts (outer first len done : ℕ) (l : List (Array Usize 4#usize)) : Prop :=
  ∃ start : ℕ → ℕ, start 0 = 0 ∧ start l.length = done ∧ ∀ k (h : k < l.length), field l[k] 3 = start k ∧
    start (k + 1) = start k + field l[k] 2 ∧ 1 ≤ field l[k] 2 ∧ field l[k] 1 + field l[k] 2 ≤ outer ∧
    first + start k = field l[k] 0 * outer + field l[k] 1 ∧ start (k + 1) ≤ len

theorem cut_spec (W : Words64) (outer first len : Usize) (runs : alloc.vec.Vec (Array Usize 4#usize)) (ho : 1 ≤ outer.val)
    (hl : len.val ≤ 64) (hf : first.val < 2 ^ 62) :
    check.dots.cut outer first len runs ⦃ r => Cuts outer.val first.val len.val len.val r.val ⦄ := by
  have := umax W
  unfold check.dots.cut
  step as ⟨b, eb⟩
  step as ⟨o, eo⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  unfold check.dots.cut_loop
  have hb : b.val ≤ first.val := eb ▸ Nat.div_le_self _ _
  refine loop.spec_decr_nat (fun s => len.val - s.2.2.2.val) (fun s => s.2.2.2.val ≤ len.val ∧ s.1.val.length ≤ s.2.2.2.val ∧
    s.2.1.val ≤ first.val + s.2.2.2.val ∧ Cuts outer.val first.val len.val s.2.2.2.val s.1.val ∧
    (s.2.2.2.val < len.val → s.2.2.1.val < outer.val ∧ first.val + s.2.2.2.val = s.2.1.val * outer.val + s.2.2.1.val)) _ _ _ ?_
    ⟨by simp, by simp, by simpa using hb, ⟨fun _ => 0, rfl, rfl, by simp⟩, fun _ => ⟨eo ▸ Nat.mod_lt _ ho, by
      rw [eb, eo, Nat.mul_comm, Nat.div_add_mod]; rfl⟩⟩
  clear eb eo hb b o
  rintro ⟨r, b, o, d⟩ ⟨h1, h2, h3, ⟨start, s0, s1, s2⟩, h5⟩
  dsimp only at h1 h2 h3 s1 s2 h5
  simp only [check.dots.cut_loop.body]
  split <;> rename_i c
  · have c : d.val < len.val := by scalar_tac
    obtain ⟨h5, h6⟩ := h5 c
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    refine spec_bind (least_spec i i1) fun here eh => spec_bind (alloc.vec.Vec.push_spec r _ (by omega)) fun r1 er => ?_
    step as ⟨b1, eb⟩
    step as ⟨d1, ed⟩
    refine ⟨by omega, by rw [er]; simp; omega, by omega, ⟨Function.update start (r.val.length + 1) d1.val, ?_, ?_, fun k hk => ?_⟩,
      fun c' => ⟨ho, ?_⟩, by omega⟩
    · rw [Function.update_of_ne (by omega), s0]
    · rw [er, List.length_append, List.length_singleton, Function.update_self]
    · by_cases c1 : k < r.val.length
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        simp only [er, List.getElem_append_left c1]
        exact s2 k c1
      · obtain rfl : k = r.val.length := by rw [er] at hk; simp at hk; omega
        rw [Function.update_of_ne (by omega), Function.update_self, s1]
        simp only [er, List.getElem_concat_length, field]
        simp [Array.make]
        omega
    · rw [eb, Nat.succ_mul]; simp; omega
  · have c : len.val = d.val := by scalar_tac
    exact (spec_ok _).2 ⟨start, s0, c ▸ s1, s2⟩

theorem add_run_spec (W : Words64) (planes : Slice U64) (m first len a : Usize) (out : Slice U64) (h1 : 1 ≤ m.val)
    (hp : m.val ∣ planes.val.length ∧ planes.val.length < 2 ^ 48) (hl : 1 ≤ len.val) (ha : a.val + len.val ≤ 64)
    (hf : first.val + len.val ≤ 64 * (planes.val.length / m.val)) (ho : out.val.length = m.val) :
    check.dots.add_run planes m first len a out ⦃ r => r.val.length = m.val ∧ ∀ c < m.val, ∀ j < 64, (r.val[c]!).val.testBit j =
      ((out.val[c]!).val.testBit j || (decide (a.val ≤ j ∧ j < a.val + len.val) &&
        bit planes.val (64 * (c * (planes.val.length / m.val)) + (first.val + (j - a.val))))) ⦄ := by
  have := umax W
  unfold check.dots.add_run check.dots.add_run_loop
  step as ⟨w, ew⟩
  have ew : w.val = planes.val.length / m.val := by simpa using ew
  have em : m.val * w.val = planes.val.length := ew ▸ Nat.mul_div_cancel' hp.1
  obtain rfl : m = out.len := by rw [UScalar.eq_equiv]; simpa using ho.symm
  rw [← ew] at hf ⊢
  refine spec_mono (Gaps.slice_loop _ (fun c v => ∀ j < 64, v.val.testBit j = ((out.val[c]!).val.testBit j ||
    (decide (a.val ≤ j ∧ j < a.val + len.val) && bit planes.val (64 * (c * w.val) + (first.val + (j - a.val)))))) out ?_ ?_)
    fun r hr => ⟨hr.1.trans ho, fun c hc => hr.2 c (ho ▸ hc)⟩
  · intro c it it' x hc e lx ex
    have : (c.val + 1) * w.val ≤ out.len.val * w.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    simp only [check.dots.add_run_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (take_is W planes i2 len hl (by omega) (by omega)) fun t ht => ?_
    step as ⟨u, eu⟩
    rw [Roots.sget x c (by omega), bind_tc_ok, ex]
    simp only [lift, bind_tc_ok]
    refine spec_bind (Slice.update_spec x c _ (by show _ < x.val.length; omega)) fun y ey =>
      (spec_ok _).2 ⟨out.val[c.val]! ||| u, fun j hj => ?_, by rw [ey]⟩
    rw [UScalar.val_or, Nat.testBit_or, Copy.shl_bit eu j hj, ht, e2, e1, ei, Nat.add_assoc]
    congr 1
    by_cases c1 : a.val ≤ j
    · rw [decide_eq_true c1, Bool.true_and, decide_eq_decide.2 (show j - a.val < len.val ↔ a.val ≤ j ∧ j < a.val + len.val by omega)]
    · rw [decide_eq_false c1, decide_eq_false (show ¬ (a.val ≤ j ∧ j < a.val + len.val) by omega), Bool.false_and, Bool.false_and]
  · intro it it' x e
    simp [check.dots.add_run_loop.body, e]

theorem entry_lt {v : View} {count i b e : ℕ} (h : entryOf v count i b = some e) : e < count := by
  unfold entryOf at h
  dsimp only at h
  split at h
  · obtain rfl := Option.some.inj h; omega
  · cases h

theorem read_spec (W : Words64) (s : check.dots.Side) (planes : Slice U64) (i entries : Usize) (runs : Slice (Array Usize 4#usize))
    (out : Slice U64) {count first len : ℕ} (h : Reads planes.val s count) (hi : i.val ≤ 2 ^ 20)
    (he : entries.val = 64 * (planes.val.length / s.m.val) / s.outer.val) (hr : Cuts s.outer.val first len len runs.val) (hl : len ≤ 64)
    (hf : first + len ≤ count) (ho : out.val.length = s.m.val) :
    check.dots.Side.read s planes i entries runs out ⦃ r => r.val.length = s.m.val ∧ ∀ c < s.m.val, ∀ j < 64,
      (r.val[c]!).val.testBit j = (decide (j < len) && sideBit planes.val s i.val (first + j) c) ⦄ := by
  have := umax W
  obtain ⟨start, s0, s1, s2⟩ := hr
  have m1 := h.degree.bounds.1
  have o1 := h.outer.1
  have wl : planes.val.length / s.m.val ≤ planes.val.length := Nat.div_le_self _ _
  have p2 := h.planes.2
  have el : entries.val * s.outer.val ≤ 64 * (planes.val.length / s.m.val) := he ▸ Nat.div_mul_le_self _ _
  have el' : entries.val ≤ 64 * (planes.val.length / s.m.val) := he ▸ Nat.div_le_self _ _
  unfold check.dots.Side.read check.dots.Side.read_loop
  refine spec_bind (core.slice.Slice.fill.spec core.clone.CloneU64 out 0#u64 ((spec_ok _).2 rfl)) fun z ⟨lz, ez⟩ => ?_
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = s.m.val ∧ ∀ c < s.m.val, ∀ j < 64,
    (r.val[c]!).val.testBit j = (decide (j < start k) && sideBit planes.val s i.val (first + j) c)) _ _ _ _ (by simp)
    ⟨lz.trans ho, fun c hc j _ => ?_⟩ ?_ ?_
  · rw [ez, Residue.replicate_zero rfl]; simp [s0]
  · rintro k it it' x hk e ⟨lx, hx⟩
    have hk : k.val < runs.val.length := by simpa using hk
    obtain ⟨t3, t, t2, t1, t0, tl⟩ := s2 _ hk
    simp only [check.dots.Side.read_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec runs k hk) fun r er => ?_
    rw [← er] at t3 t t2 t1 t0
    have place : ∀ j, start k.val ≤ j → j < start (k.val + 1) →
        (first + j) / s.outer.val = field r 0 ∧ (first + j) % s.outer.val = field r 1 + (j - start k.val) := fun j a b => by
      rw [show first + j = field r 0 * s.outer.val + (field r 1 + (j - start k.val)) by omega]
      exact split_div (by omega)
    have b20 : field r 0 ≤ 2 ^ 20 := by
      have := h.count
      exact Nat.le_of_mul_le_mul_right (c := s.outer.val) (by omega) o1
    refine spec_bind (Residue.at_spec r 0#usize (by simp)) fun b eb => ?_
    have eb : b.val = field r 0 := congrArg _ eb
    refine spec_bind (entry_is W s.view i b entries h.view hi (eb ▸ b20) (by omega)) fun o ho => ?_
    rw [eb, he] at ho
    cases o with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, lx, fun c hc j hj => ?_⟩
      rw [hx c hc j hj]
      by_cases c1 : j < start k.val
      · rw [decide_eq_true c1, decide_eq_true (by omega)]
      · by_cases c2 : j < start (k.val + 1)
        · rw [sideBit, (place j (by omega) c2).1, ← ho]; simp
        · rw [decide_eq_false c1, decide_eq_false c2]
    | some en =>
      have lt := entry_lt ho.symm
      rw [← he] at lt
      have : (en.val + 1) * s.outer.val ≤ entries.val * s.outer.val := Nat.mul_le_mul_right _ lt
      rw [Nat.succ_mul] at this
      dsimp only
      step as ⟨i2, e2⟩
      refine spec_bind (Residue.at_spec r 1#usize (by simp)) fun i3 e3 => ?_
      have e3 : i3.val = field r 1 := congrArg _ e3
      step as ⟨i4, e4⟩
      refine spec_bind (Residue.at_spec r 2#usize (by simp)) fun i5 e5 => spec_bind (Residue.at_spec r 3#usize (by simp)) fun i6 e6 => ?_
      have e5 : i5.val = field r 2 := congrArg _ e5
      have e6 : i6.val = field r 3 := congrArg _ e6
      refine spec_bind (add_run_spec W planes s.m i4 i5 i6 x (by omega) h.planes (by omega) (by omega) (by omega) lx) fun y ⟨ly, hy⟩ =>
        (spec_ok _).2 ⟨_, rfl, ly, fun c hc j hj => ?_⟩
      rw [hy c hc j hj, hx c hc j hj]
      by_cases c1 : j < start k.val
      · rw [decide_eq_true c1, decide_eq_true (show j < start (k.val + 1) by omega), decide_eq_false (by omega)]; simp
      · by_cases c2 : j < start (k.val + 1)
        · rw [decide_eq_false c1, decide_eq_true c2, decide_eq_true (by omega), sideBit, (place j (by omega) c2).1, (place j (by omega) c2).2,
            ← ho, e4, e2, e3, e6, t3, Nat.add_assoc]
          simp
        · rw [decide_eq_false c1, decide_eq_false c2, decide_eq_false (by omega)]; simp
  · rintro it it' x e hx
    simp only [check.dots.Side.read_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show runs.len.val = runs.val.length by simp, s1] at hx

theorem entries_spec (W : Words64) (s : check.dots.Side) (planes : Slice U64) {count : ℕ} (h : Reads planes.val s count) :
    check.dots.Side.entries s planes ⦃ r => r.val = 64 * (planes.val.length / s.m.val) / s.outer.val ⦄ := by
  have := umax W
  have m1 := h.degree.bounds.1
  have o1 := h.outer.1
  have wl : planes.val.length / s.m.val ≤ planes.val.length := Nat.div_le_self _ _
  have p2 := h.planes.2
  unfold check.dots.Side.entries
  step as ⟨i, ei⟩
  have ei : i.val = planes.val.length / s.m.val := by simpa using ei
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [e2, e1, ei]

end Refine.SeedEngine.Batch.Check.Proof.Dots
