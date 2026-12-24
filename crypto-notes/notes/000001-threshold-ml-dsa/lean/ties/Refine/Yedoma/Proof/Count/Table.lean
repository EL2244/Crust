import Refine.Yedoma.Statement.Count
import Rust.Std.Spec
/-! # The table of Mark -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust yedoma Classical
open _root_.ExactSeeds (Fp Table)
open _root_.ExactSeeds.Shares.Engine (tableRow mixed)

/-- The set bits of x are those with p. -/
def HasBits (x : ℕ) (p : ℕ → Prop) : Prop := ∀ l, x.testBit l ↔ p l
theorem max32 : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]

theorem below_spec (n : U32) : count.below n ⦃ r => HasBits r.val fun l => l < n.val ∧ l < 32 ⦄ := by
  unfold count.below
  split
  · rename_i h
    have h : n.val < 32 := by scalar_tac
    have p : 2 ^ n.val < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) h
    have p1 : 0 < 2 ^ n.val := by positivity
    step as ⟨i, hi⟩
    have e : i.val = 2 ^ n.val := by
      rw [hi, Nat.shiftLeft_eq, show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]; simpa using Nat.mod_eq_of_lt p
    step as ⟨r, hr⟩
    intro l
    rw [hr, e, Nat.testBit_two_pow_sub_one]
    simp; omega
  · rename_i h
    have h : 32 ≤ n.val := by scalar_tac
    simp only [spec_ok]
    intro l
    rw [max32, Nat.testBit_two_pow_sub_one]
    simp; omega

theorem mem_tableRow (v h l : ℕ) : l ∈ tableRow (v : Fp) h ↔ l < 32 ∧ (32 * h + l + v + 196) % 1021 < 393 := by
  have e : (((32 * h + l : ℕ) : Fp) + (v : Fp) + 196) = ((32 * h + l + v + 196 : ℕ) : Fp) := by push_cast; ring
  unfold tableRow
  rw [Finset.mem_filter, Finset.mem_range, Table, e, ZMod.val_natCast]

theorem not_bits (x : U32) (l : ℕ) : (~~~x).val.testBit l ↔ l < 32 ∧ ¬ x.val.testBit l := by
  have : (~~~x).val.testBit l = (~~~x.bv).getLsbD l := rfl
  rw [this, BitVec.getLsbD_not]
  have : x.val.testBit l = x.bv.getLsbD l := rfl
  rw [this]; simp

theorem row_spec (v : U32) (h : Usize) (hv : v.val < 2 ^ 31) (hh : h.val < 34) :
    count.row v h ⦃ r => HasBits r.val (· ∈ tableRow (v.val : Fp) h.val) ⦄ := by
  unfold count.row
  have a : profile.LOW_ENTRIES.val = 32 := by simp [profile.LOW_ENTRIES]
  have b : profile.BETA.val = 196 := by simp [profile.BETA]
  have c : seed_engine.fp.MOD.val = 1021 := by simp [seed_engine.fp.MOD]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have e1 : i1.val = 32 * h.val := by rw [hi1]; scalar_tac
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨first, hf⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have e6 : (core.num.U32.saturating_sub i5 first).val = 393 - first.val := by
    simp only [core.num.U32.saturating_sub, UScalar.saturating_sub]
    rw [Nat.zero_max, show i5.val = 393 by omega]; exact u32_mk_val _ (by omega)
  simp only [lift, bind_tc_ok]
  step with below_spec as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step with below_spec as ⟨i9, hi9⟩
  intro l
  have f : first.val = (32 * h.val + v.val + 196) % 1021 := by rw [hf, hi3, hi2, e1, b, c]
  rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, not_bits, hi7 l, hi9 l]
  simp only [mem_tableRow, e6, hi8, c]
  omega

/-- A row that is not constant starts near one of the two ends of the table. -/
def nearEnd (v h : ℕ) : Bool := let a := (32 * h + v + 196) % 1021; (361 < a && a < 393) || 989 < a
theorem few_ends : ∀ v < 1021, ((List.range 34).filter (nearEnd v)).length ≤ 3 := by decide +kernel
theorem mixed_short (v : ℕ) : (mixed (v : Fp)).length ≤ 3 := by
  refine le_trans (List.Sublist.length_le (List.monotone_filter_right _ fun h hh => ?_)) (few_ends (v % 1021) (Nat.mod_lt _ (by omega)))
  simp only [decide_eq_true_eq] at hh
  by_contra c
  simp only [nearEnd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c
  by_cases d : (32 * h + v % 1021 + 196) % 1021 ≤ 361
  · exact hh.2 (Finset.ext fun l => by rw [mem_tableRow, Finset.mem_range]; omega)
  · exact hh.1 (Finset.ext fun l => by rw [mem_tableRow]; simp only [Finset.notMem_empty, iff_false]; omega)

theorem row_full {r : U32} {s : Finset ℕ} (h : HasBits r.val (· ∈ s)) : r = core.num.U32.MAX ↔ s = Finset.range 32 := by
  constructor
  · rintro rfl
    ext l; refine (h l).symm.trans ?_; rw [max32, Nat.testBit_two_pow_sub_one]; simp
  · rintro rfl
    apply UScalar.eq_of_val_eq
    rw [max32]
    refine Nat.eq_of_testBit_eq fun l => ?_
    rw [Bool.eq_iff_iff, h l, Nat.testBit_two_pow_sub_one]; simp
theorem row_empty {r : U32} {s : Finset ℕ} (h : HasBits r.val (· ∈ s)) : r = 0#u32 ↔ s = ∅ := by
  constructor
  · rintro rfl
    ext l; refine (h l).symm.trans ?_; simp
  · rintro rfl
    apply UScalar.eq_of_val_eq
    refine Nat.eq_of_testBit_eq fun l => ?_
    rw [Bool.eq_iff_iff, h l]; simp

/-- What table has made after k rows. -/
def TableUpTo (v k : ℕ) (full : U64) (rows : alloc.vec.Vec (Usize × U32)) : Prop :=
  HasBits full.val (fun h => h < k ∧ tableRow (v : Fp) h = Finset.range 32) ∧
  rows.val.map (·.1.val) = ((List.range k).filter fun h => tableRow (v : Fp) h ≠ ∅ ∧ tableRow (v : Fp) h ≠ Finset.range 32) ∧
  ∀ x ∈ rows.val, HasBits x.2.val (· ∈ tableRow (v : Fp) x.1.val)

theorem table_loop_spec (v : U32) (hv : v.val < 2 ^ 31) (rows : alloc.vec.Vec (Usize × U32)) (h0 : rows.val = []) :
    count.table_loop ⟨0#usize, profile.HIGH_ENTRIES⟩ v 0#u64 rows ⦃ r => TableUpTo v.val 34 r.1 r.2 ⦄ := by
  have a : profile.HIGH_ENTRIES.val = 34 := by simp [profile.HIGH_ENTRIES]
  unfold count.table_loop
  refine index_loop (σ := U64 × alloc.vec.Vec (Usize × U32)) _ (fun k s => TableUpTo v.val k s.1 s.2) _ _ _ _ (by simp)
    ⟨fun l => by simp, by simp [h0], by simp [h0]⟩ ?_ ?_
  · rintro h it it' ⟨full, rows⟩ hh e ⟨h1, h2, h3⟩
    rw [a] at hh
    simp only [count.table_loop.body, e, bind_tc_ok]
    step with row_spec as ⟨row, hr⟩
    have len : rows.val.length ≤ h.val := by
      rw [← List.length_map (f := (·.1.val)), h2]; exact (List.length_filter_le _ _).trans (by simp)
    split
    · rename_i c
      have c := (row_full hr).1 c
      step as ⟨i1, hi1⟩
      have p : 2 ^ h.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      have e1 : i1.val = 2 ^ h.val := by
        rw [hi1, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]; simpa using Nat.mod_eq_of_lt p
      simp only [lift, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, fun l => ?_, ?_, h3⟩
      · rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, h1 l, e1, Nat.testBit_two_pow]
        simp only [decide_eq_true_eq]
        constructor
        · rintro (⟨x, y⟩ | rfl)
          exacts [⟨by omega, y⟩, ⟨by omega, c⟩]
        · rintro ⟨x, y⟩
          by_cases z : h.val = l
          exacts [.inr z, .inl ⟨by omega, y⟩]
      · rw [List.range_succ, List.filter_append, ← h2]; simp [c]
    · rename_i c
      have c : ¬ _ := fun x => c ((row_full hr).2 x)
      have keep : HasBits full.val fun l => l < h.val + 1 ∧ tableRow (v.val : Fp) l = Finset.range 32 := fun l => by
        rw [h1 l]
        constructor
        · rintro ⟨x, y⟩; exact ⟨by omega, y⟩
        · rintro ⟨x, y⟩
          exact ⟨by by_contra z; exact c ((show l = h.val by omega) ▸ y), y⟩
      split
      · rename_i d
        have d : tableRow (v.val : Fp) h.val ≠ ∅ := fun x => by simp [(row_empty hr).2 x] at d
        have := usize_big
        step as ⟨rows', hrows⟩
        refine ⟨_, rfl, keep, ?_, ?_⟩
        · rw [List.range_succ, List.filter_append, ← h2, hrows]; simp [c, d]
        · intro x hx
          rw [hrows, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          exacts [h3 x hx, hr]
      · rename_i d
        have d := (row_empty hr).1 (UScalar.eq_of_val_eq (by simpa using d))
        simp only [spec_ok]
        refine ⟨_, rfl, keep, ?_, h3⟩
        rw [List.range_succ, List.filter_append, ← h2]; simp [d]
  · rintro it it' ⟨full, rows⟩ e h
    rw [a] at h
    simp only [count.table_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

/-- What table gives. -/
def IsTable (v : ℕ) (t : count.Table) : Prop :=
  (∀ h, t.full.val.testBit h ↔ h < 34 ∧ tableRow (v : Fp) h = Finset.range 32) ∧
  t.rows.val.map (·.1.val) = mixed (v : Fp) ∧ t.rows.val.length ≤ 3 ∧
  ∀ x ∈ t.rows.val, ∀ l, x.2.val.testBit l ↔ l ∈ tableRow (v : Fp) x.1.val

@[step] theorem table_spec (v : U32) (hv : v.val < 2 ^ 31) : count.table v ⦃ t => IsTable v.val t ⦄ := by
  unfold count.table
  obtain ⟨⟨full, rows⟩, e, h1, h2, h3⟩ := spec_imp_exists (table_loop_spec v hv (alloc.vec.Vec.with_capacity _ 3#usize) rfl)
  simp only [e, bind_tc_ok]
  refine ⟨h1, h2, ?_, h3⟩
  rw [← List.length_map (f := (·.1.val)), h2]; exact mixed_short _

end Refine.Yedoma.Proof
