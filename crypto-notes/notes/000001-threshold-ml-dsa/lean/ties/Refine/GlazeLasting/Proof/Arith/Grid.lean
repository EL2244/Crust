import Refine.GlazeLasting.Proof.Arith.Casts
/-! # Rows of four lanes -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)

abbrev Grid (ty : UScalarTy) (n : Usize) := Array (Array (UScalar ty) 4#usize) n
/-- The word in row i and lane l. -/
def cell {ty n} (x : Grid ty n) (i l : ℕ) : ℕ := (x.val[i]!.val[l]!).val
theorem cell_set {ty n} (x : Grid ty n) (i k : Usize) (hi : i.val < n.val) (hk : k.val < (4#usize).val) (v : UScalar ty) (j l : ℕ) :
    cell (x.set i (Std.Array.set x.val[i.val]! k v)) j l = if j = i.val ∧ l = k.val then v.val else cell x j l := by
  unfold cell
  rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hi)]
  by_cases c : j = i.val
  · subst c; rw [if_pos rfl, Array.set_val_eq, get_set _ _ _ _ (by simpa using hk)]; by_cases d : l = k.val <;> simp [d]
  · simp [c]
theorem idx {α n} [Inhabited α] (x : Array α n) (i : Usize) (h : i.val < n.val) : x.index_usize i = ok x.val[i.val]! := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (Array.index_usize_spec x i (by simpa using h)); rw [e, getElem!_pos]
theorem imut {α n} [Inhabited α] (x : Array α n) (i : Usize) (h : i.val < n.val) : x.index_mut_usize i = ok (x.val[i.val]!, x.set i) := by
  simp only [Array.index_mut_usize, idx x i h, bind_tc_ok]
theorem upd {α n} (x : Array α n) (i : Usize) (v : α) (h : i.val < n.val) : x.update i v = ok (x.set i v) := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (Array.update_spec x i v (by simpa using h)); exact e
def low27 : U64 := ⟨BitVec.ofNat 64 (2 ^ 27 - 1)⟩
def low44 : U64 := ⟨BitVec.ofNat 64 (2 ^ 44 - 1)⟩
def over17 : U64 := 81912#u64
theorem low27_eq : zq.four.LOW = ok low27 := by
  have : zq.four.LOW ⦃ r => r.val = 2 ^ 27 - 1 ⦄ := by
    unfold zq.four.LOW; have : zq.four.BITS.val = 27 := by simp [zq.four.BITS]
    step*; simp_all [U64.size, U64.numBits]
  obtain ⟨r, e, h⟩ := spec_imp_exists this; rw [e, UScalar.eq_of_val_eq (j := low27) h]
theorem low44_eq : zq.LOW = ok low44 := by obtain ⟨r, e, h⟩ := spec_imp_exists low_spec; rw [e, UScalar.eq_of_val_eq (j := low44) h]
theorem over_eq : zq.four.OVER = ok over17 := by unfold zq.four.OVER zq.FOLD; rfl
theorem and27 (x : U64) : (x &&& low27).val = x.val % 2 ^ 27 := Scalar.and_low rfl
theorem and44 (x : U64) : (x &&& low44).val = x.val % 2 ^ 44 := Scalar.and_low rfl
theorem over_val : over17.val = 81912 := rfl
def srl (x : U64) (k : ℕ) : U64 := ⟨x.bv >>> k⟩
def sll (x : U64) (k : ℕ) : U64 := ⟨x.bv <<< k⟩
theorem srl_val (x : U64) (k) : (srl x k).val = x.val / 2 ^ k := by
  show (x.bv >>> k).toNat = _; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
theorem sll_val (x : U64) (k) : (sll x k).val = x.val * 2 ^ k % 2 ^ 64 := by
  show (x.bv <<< k).toNat = _; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl
theorem srl27 (x : U64) : x >>> zq.four.BITS = ok (srl x 27) := by unfold zq.four.BITS; rfl
theorem srl_7 (x : U64) : x >>> 7#i32 = ok (srl x 7) := rfl
theorem srl_10 (x : U64) : x >>> 10#i32 = ok (srl x 10) := rfl
theorem srl_17 (x : U64) : x >>> 17#i32 = ok (srl x 17) := rfl
theorem srl_20 (x : U64) : x >>> 20#i32 = ok (srl x 20) := rfl
theorem srl_24 (x : U64) : x >>> 24#i32 = ok (srl x 24) := rfl
theorem srl_27 (x : U64) : x >>> 27#i32 = ok (srl x 27) := rfl
theorem srl_37 (x : U64) : x >>> 37#i32 = ok (srl x 37) := rfl
theorem srl_44 (x : U64) : x >>> 44#i32 = ok (srl x 44) := rfl
theorem sll_3 (x : U64) : x <<< 3#i32 = ok (sll x 3) := rfl
theorem sll_7 (x : U64) : x <<< 7#i32 = ok (sll x 7) := rfl
theorem sll_10 (x : U64) : x <<< 10#i32 = ok (sll x 10) := rfl
theorem sll_17 (x : U64) : x <<< 17#i32 = ok (sll x 17) := rfl
theorem sll_20 (x : U64) : x <<< 20#i32 = ok (sll x 20) := rfl
theorem sll_27 (x : U64) : x <<< 27#i32 = ok (sll x 27) := rfl
theorem sll_37 (x : U64) : x <<< 37#i32 = ok (sll x 37) := rfl
theorem up64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by simp
theorem lanes_eq : zq.four.LANES = 4#usize := by simp [zq.four.LANES]
theorem isFour_iff {b x v} : IsFour b x v ↔ ∀ l < 4, (∀ i < 5, cell x i l < b) ∧
    ((cell x 0 l + 2 ^ 27 * cell x 1 l + 2 ^ 54 * cell x 2 l + 2 ^ 81 * cell x 3 l + 2 ^ 108 * cell x 4 l : ℕ) : ZQ) = v l := by
  simp only [IsFour, cell, sum_range_succ, range_zero, sum_empty, zero_add, Nat.mul_zero, pow_zero, one_mul]
theorem isSums_iff {b x v} : IsSums b x v ↔ ∀ l < 4, (∀ i < 9, cell x i l ≤ b) ∧ ((∑ i ∈ range 9, 2 ^ (27 * i) * cell x i l : ℕ) : ZQ) = v l := Iff.rfl
theorem cell_lt32 {n} (x : Grid .U32 n) (i l) : cell x i l < 2 ^ 32 := by unfold cell; scalar_tac
theorem cell_repeat {ty n} (z : UScalar ty) (hz : z.val = 0) {i l} (hi : i < n.val) (hl : l < 4) : cell (Array.repeat n (Array.repeat 4#usize z)) i l = 0 := by
  unfold cell
  rw [Array.repeat_val, getElem!_pos _ i (by simpa using hi), List.getElem_replicate, Array.repeat_val, getElem!_pos _ l (by simpa using hl), List.getElem_replicate, hz]
theorem four_val : (4#usize).val = 4 := by simp
/-- A loop over the lanes, whose turn k writes lane k alone. -/
theorem lanes_loop {ty n} (body : Span × Grid ty n → Result (ControlFlow (Span × Grid ty n) (Grid ty n))) (G : ℕ → ℕ → ℕ) (P : ℕ → Prop) (s : Grid ty n)
    (hs : ∀ (k : Usize) it it' x, k.val < 4 → nextOf it = ok (some k, it') → (∀ i < n.val, cell x i k.val = cell s i k.val) →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ ∀ i < n.val, ∀ l < 4, cell x' i l = if l = k.val ∧ P i then G i l else cell x i l ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (.done x)) :
    loop body (⟨0#usize, zq.four.LANES⟩, s) ⦃ r => ∀ i < n.val, ∀ l < 4, cell r i l = if P i then G i l else cell s i l ⦄ := by
  rw [lanes_eq]
  refine index_loop _ (fun m x => ∀ i < n.val, ∀ l < 4, cell x i l = if l < m ∧ P i then G i l else cell s i l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' x hk e h
    rw [four_val] at hk
    refine spec_mono (hs k it it' x hk e fun i hi => by rw [h i hi _ hk, if_neg (by omega)]) ?_
    rintro _ ⟨x', rfl, h'⟩
    refine ⟨_, rfl, fun i hi l hl => ?_⟩
    rw [h' i hi l hl, h i hi l hl]
    by_cases p : P i <;> by_cases c : l = k.val <;> simp [p, c, show l ≠ k.val → (l < k.val + 1 ↔ l < k.val) by omega]
  · intro it it' x e h
    rw [hd it it' x e]
    refine (spec_ok _).2 ⟨_, rfl, fun i hi l hl => ?_⟩
    rw [h i hi l hl, four_val]; simp [hl]
end Refine.GlazeLasting.Arith.Own
